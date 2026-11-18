module TLS13.Impl.Server.Driver.BufferedWorkflow

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module List = FStar.List.Tot
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module SigTrace = TLS13.Impl.Server.SignatureTrace
module O = TLS13.Impl.ServerCredentials
module CI = Common.ChannelImplementation
module MR = Pulse.Lib.MonotonicGhostRef
module HTO = TLS13.Impl.Server.HandshakeTrace.Output
module HC = TLS13.Impl.Server.HandshakeTrace.Current
module HT = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BS = Common.BufferedStream

type handshake_status =
  | HandshakeOk
  | HandshakeExhausted
  | HandshakeStepFailed
  | HandshakeRandomFailed
  | HandshakeSelectionNotReady
  | HandshakeSentinelCollision
  | HandshakeTransportFailed

noeq type handshake_result = {
  handshake_status: handshake_status;
  handshake_pending_len: SZ.t;
}

let entry_active (before:CS.connection_state) : bool =
  match before.cs_model.model_control with
  | CS.ControlApplicationData | CS.ControlFailed _ -> false
  | _ -> true

let rec replay_status (fuel:nat) (after:CS.connection_state) (steps:list HT.step)
  : Tot (option handshake_status) (decreases steps) =
  if fuel = 0 then (if List.isEmpty steps then Some HandshakeExhausted else None)
  else match steps with
  | [] ->
    (match after.cs_model.model_control with
     | CS.ControlApplicationData -> Some HandshakeOk
     | CS.ControlFailed _ -> Some HandshakeStepFailed
     | _ -> None)
  | step::rest ->
    if not (entry_active step.HT.before) then None else
    let stop last = if List.isEmpty rest then Some last else None in
    match step.HT.action with
    | HT.StartServer -> replay_status (fuel - 1) after rest
    | HT.Local BL.LocalProcessed _ -> replay_status (fuel - 1) after rest
    | HT.Local BL.LocalNotReady _ ->
      (match rest with
       | network::tail ->
         (match network.HT.action with
          | HT.Network _ _ _ _ result ->
            (match result.BN.completed_drive_outcome with
             | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ ->
               replay_status (fuel - 1) after tail
             | BS.DriveExhausted ->
               if List.isEmpty tail then Some HandshakeExhausted else None
             | _ -> if List.isEmpty tail then Some HandshakeStepFailed else None)
          | _ -> None)
       | [] -> None)
    | HT.Local BL.LocalTransportFailed _ -> stop HandshakeTransportFailed
    | HT.Local _ _ -> stop HandshakeStepFailed
    | HT.Flight BH.ServerFlightOk _ _ -> replay_status (fuel - 1) after rest
    | HT.Flight BH.ServerFlightTransportFailed _ _ -> stop HandshakeTransportFailed
    | HT.Flight _ _ _ -> stop HandshakeStepFailed
    | HT.StoppedRefresh HT.RefreshRandomFailed _ -> stop HandshakeRandomFailed
    | HT.StoppedRefresh HT.RefreshSelectionNotReady _ -> stop HandshakeSelectionNotReady
    | HT.StoppedRefresh HT.RefreshSentinelCollision _ -> stop HandshakeSentinelCollision
    | HT.Network _ _ _ _ _ -> None

let rec read_budget (fuel:nat) (steps:list HT.step) : GTot prop (decreases steps) =
  match steps with
  | [] -> True
  | step::rest ->
    (match step.HT.action with
     | HT.Network _ _ _ _ result -> SZ.v (Ghost.reveal result.BN.completed_drive_read_fuel) == fuel
     | _ -> True) /\
    read_budget fuel rest

val read_budget_append (fuel:nat) (left right:list HT.step)
  : Lemma (read_budget fuel (List.append left right) <==>
      (read_budget fuel left /\ read_budget fuel right))
      (decreases left)

let rec finished_draws (last:handshake_status) (draws:RT.trace) : Tot prop =
  match draws with
  | [] -> last <> HandshakeRandomFailed
  | event::rest ->
    (event.RT.width == 32 \/ event.RT.width == 128) /\
    (if Some? event.RT.value then finished_draws last rest
     else rest == [] /\
       ((event.RT.width == 32 /\ last == HandshakeStepFailed) \/
        (event.RT.width == 128 /\ last == HandshakeRandomFailed)))

let bounded_draws (fuel:nat) (last:handshake_status) (draws:RT.trace) : prop =
  List.length draws <= fuel /\ finished_draws last draws

let selection_source
  (before after:CS.connection_state) (draws:RT.trace) : prop =
  after.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    before.CS.cs_model.CS.model_handshake.CS.hs_server_selection \/
  (exists (material:B.bytes_of_len 128).
    List.memP { RT.width = 128; RT.value = Some material } draws /\
    BH.selected_material_from_payload after material)

let traced_handshake
  (hist:MR.mref CI.io_history_preorder) (log:GR.ref RT.trace) (identity secret:B.bytes)
  (history:RT.trace) (fuel:nat) (last:handshake_status)
  (before after:CS.connection_state)
  : slprop =
  exists* draws.
    GR.pts_to log (List.append history draws) **
    HTO.outputs hist before after identity secret (2 * fuel)
      (last = HandshakeTransportFailed) (last = HandshakeOk) draws **
    pure (bounded_draws fuel last draws /\ selection_source before after draws /\
      SigTrace.source identity secret before after draws)

let current_handshake
  (d:DS.buffered_driver) (log:GR.ref RT.trace) (identity secret:B.bytes)
  (history:RT.trace) (fuel:nat) (last:handshake_status)
  (before after:CS.connection_state) (certificate_chain buffered:B.bytes) (buffered_len:SZ.t)
  : slprop =
  exists* draws.
    GR.pts_to log (List.append history draws) **
    HC.outputs d before after certificate_chain identity secret buffered buffered_len
      (2 * fuel) (last = HandshakeTransportFailed) (last = HandshakeOk) draws **
    pure (bounded_draws fuel last draws /\ selection_source before after draws /\
      SigTrace.source identity secret before after draws)

let current_handshake_indexed
  (d:DS.buffered_driver) (read_fuel:nat) (received:B.bytes)
  (log:GR.ref RT.trace) (identity secret:B.bytes)
  (history:RT.trace) (fuel:nat) (last:handshake_status)
  (before after:CS.connection_state) (certificate_chain buffered:B.bytes) (buffered_len:SZ.t)
  : slprop =
  exists* draws steps.
    GR.pts_to log (List.append history draws) **
    HC.journal d received before after certificate_chain identity secret buffered buffered_len
      (2 * fuel) (last = HandshakeTransportFailed) (last = HandshakeOk) draws steps **
    pure (bounded_draws fuel last draws /\ selection_source before after draws /\
      SigTrace.source identity secret before after draws /\
      replay_status fuel after steps == Some last /\ read_budget read_fuel steps)

let startup_shape (fuel:nat) (steps:list HT.step) : prop =
  if fuel = 0 then steps == []
  else match steps with
  | first::_ -> first.HT.action == HT.StartServer
  | [] -> False

let current_handshake_indexed_where
  (d:DS.buffered_driver) (read_fuel:nat) (received:B.bytes)
  (log:GR.ref RT.trace) (identity secret:B.bytes)
  (history:RT.trace) (fuel:nat) (last:handshake_status)
  (before after:CS.connection_state) (certificate_chain buffered:B.bytes) (buffered_len:SZ.t)
  (condition:list HT.step -> prop)
  : slprop =
  exists* draws steps.
    GR.pts_to log (List.append history draws) **
    HC.journal d received before after certificate_chain identity secret buffered buffered_len
      (2 * fuel) (last = HandshakeTransportFailed) (last = HandshakeOk) draws steps **
    pure (bounded_draws fuel last draws /\ selection_source before after draws /\
      SigTrace.source identity secret before after draws /\
      replay_status fuel after steps == Some last /\ read_budget read_fuel steps /\ condition steps)

ghost fn forget_input_indices
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (read_fuel fuel:nat) (last:handshake_status)
  requires current_handshake_indexed d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len
  ensures current_handshake d log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len

ghost fn observe_handshake
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:handshake_status)
  requires current_handshake d log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len
  ensures traced_handshake d.DS.buffered_driver_tcp_history log 'identity 'secret
      'history fuel last 'before 'after **
    Interrupted.after_write (last <> HandshakeTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len

ghost fn forget_journal_condition
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (read_fuel fuel:nat) (last:handshake_status)
  (condition:list HT.step -> prop)
  requires current_handshake_indexed_where d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len condition
  ensures current_handshake_indexed d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len

fn run_indexed
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (material_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (buffered_len:SZ.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    BN.received_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered buffered_len 'received **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to material_payload 'material_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'buffered == SZ.v buffered_len /\
      B.length 'empty_payload_bytes == 0 /\
      B.length 'material_bytes == SZ.v DS.driver_material_capacity /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      CM.can_start_server 'st0)
  returns result:handshake_result
  ensures
    exists* st1 buffered_after material_after network_out_bytes app_out_bytes.
      current_handshake_indexed_where d (SZ.v local_fuel) 'received log 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials)
        'history (SZ.v fuel) result.handshake_status 'st0 st1
        'certificate_chain buffered_after result.handshake_pending_len (startup_shape (SZ.v fuel)) **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to material_payload material_after **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length buffered_after == SZ.v result.handshake_pending_len /\
        B.length material_after == SZ.v DS.driver_material_capacity /\
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result.handshake_status == HandshakeOk ==>
         st1.CS.cs_model.CS.model_control == CS.ControlApplicationData))

fn run_traced
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (material_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (buffered_len:SZ.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to material_payload 'material_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'buffered == SZ.v buffered_len /\
      B.length 'empty_payload_bytes == 0 /\
      B.length 'material_bytes == SZ.v DS.driver_material_capacity /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      CM.can_start_server 'st0)
  returns result:handshake_result
  ensures
    exists* st1 buffered_after material_after network_out_bytes app_out_bytes.
      current_handshake d log 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
        'history (SZ.v fuel) result.handshake_status 'st0 st1
        'certificate_chain buffered_after result.handshake_pending_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to material_payload material_after **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length buffered_after == SZ.v result.handshake_pending_len /\
        B.length material_after == SZ.v DS.driver_material_capacity /\
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result.handshake_status == HandshakeOk ==>
         st1.CS.cs_model.CS.model_control == CS.ControlApplicationData))

fn run
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (material_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (buffered_len:SZ.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to material_payload 'material_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'buffered == SZ.v buffered_len /\
      B.length 'empty_payload_bytes == 0 /\
      B.length 'material_bytes == SZ.v DS.driver_material_capacity /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      CM.can_start_server 'st0)
  returns result:handshake_result
  ensures
    exists* st1 buffered_after material_after network_out_bytes app_out_bytes.
      Interrupted.after_write (result.handshake_status <> HandshakeTransportFailed)
        d
        st1
        'certificate_chain
        'credential_identity
        buffered_after
        result.handshake_pending_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to material_payload material_after **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length buffered_after == SZ.v result.handshake_pending_len /\
        B.length material_after == SZ.v DS.driver_material_capacity /\
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result.handshake_status == HandshakeOk ==>
         st1.CS.cs_model.CS.model_control == CS.ControlApplicationData))
