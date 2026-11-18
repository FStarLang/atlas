module TLS13.Impl.Server.Driver.BufferedLocal

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module List = FStar.List.Tot
module ST = TLS13.Impl.Server.Types
module LT = TLS13.Impl.Server.LocalTrace
module O = TLS13.Impl.ServerCredentials
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module CL = TLS13.ConnectionLog
module MR = Pulse.Lib.MonotonicGhostRef
module Schedule = TLS13.Impl.Server.Schedule

type local_status =
  | LocalProcessed
  | LocalStepFailed
  | LocalNotReady
  | LocalUnsupported
  | LocalTransportFailed

inline_for_extraction
let write_status (resp:ST.server_response) (written:SZ.t) : local_status =
  if SZ.eq written resp.ST.network_out_len
  then (if resp.ST.status = ST.StepOk then LocalProcessed else LocalStepFailed)
  else LocalTransportFailed

noeq type drain_result = {
  drain_last: local_status;
  drain_exhausted: bool;
}

let rec finished_draws (last:local_status) (draws:RT.trace) : Tot prop =
  match draws with
  | [] -> True
  | event::rest ->
    event.RT.width == 32 /\
    (if Some? event.RT.value then finished_draws last rest
     else rest == [] /\ last == LocalStepFailed)

let bounded_draws (fuel:nat) (last:local_status) (draws:RT.trace) : prop =
  List.length draws <= fuel /\ finished_draws last draws

let traced_actions
  (log:GR.ref RT.trace) (history:RT.trace) (fuel:nat) (last:local_status)
  : slprop =
  exists* draws.
    GR.pts_to log (List.append history draws) **
    pure (bounded_draws fuel last draws)

let certificate_guard_failed (st:CS.connection_state) : prop =
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
  (match st.cs_model.model_config.config_server with
  | Some cfg -> B.length cfg.server_certificate_chain == 0
  | None -> False)

let supported_kind (kind:ST.local_event_kind) : bool =
  match kind with
  | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
  | ST.LocalInstallServerApplicationTrafficKeys | ST.LocalInstallClientApplicationTrafficKeys
  | ST.LocalSendEncryptedExtensions | ST.LocalSendServerFinished | ST.LocalSendCertificate
  | ST.LocalSignCertificateVerify | ST.LocalSendCertificateVerify | ST.LocalVerifyClientFinished -> true
  | _ -> false

let unsupported (st:CS.connection_state) : prop =
  exists (action:ST.next_local_action).
    ST.next_local_action_sound st action /\ Schedule.flight_decision st action /\
    action.next_local_ready /\ not (supported_kind action.next_local_kind)

let execution
  (before after:CS.connection_state) (identity secret:B.bytes)
  (fuel:nat) (last:local_status) (steps:list LT.step) : prop =
  LT.follows identity secret before after steps /\ LT.ordered steps /\
  (last <> LocalTransportFailed <==> LT.complete steps) /\
  (last == LocalProcessed ==> LT.successful steps /\ List.length steps == fuel) /\
  (last == LocalNotReady ==>
    LT.successful steps /\
    (List.length steps == fuel \/ not (Schedule.local_available after))) /\
  (last == LocalStepFailed ==> not (LT.successful steps) \/ certificate_guard_failed after) /\
  (last == LocalUnsupported ==> unsupported after) /\
  List.length steps <= fuel /\ bounded_draws fuel last (LT.draws steps)

let traced_execution
  (d:DS.buffered_driver) (log:GR.ref RT.trace) (history:RT.trace)
  (before after:CS.connection_state) (identity secret:B.bytes)
  (fuel:nat) (last:local_status) : slprop =
  exists* steps received.
    GR.pts_to log (List.append history (LT.draws steps)) **
    MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received (LT.sent before.CS.cs_wire_log.CL.raw_sent steps)) **
    pure (execution before after identity secret fuel last steps)

ghost fn forget_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:local_status)
  requires traced_execution d log 'history 'before 'after 'identity 'secret fuel last
  ensures traced_actions log 'history fuel last

let current_execution
  (d:DS.buffered_driver) (log:GR.ref RT.trace) (history:RT.trace)
  (before after:CS.connection_state) (certificate_chain identity secret:B.bytes)
  (buffered:B.bytes) (buffered_len:SZ.t) (fuel:nat) (last:local_status) : slprop =
  exists* (steps:list LT.step).
    GR.pts_to log (List.append history (LT.draws steps)) **
    Interrupted.after_write_sent (last <> LocalTransportFailed)
      d after certificate_chain identity buffered buffered_len
      (LT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (execution before after identity secret fuel last steps)

ghost fn observe_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:local_status)
  requires current_execution d log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last
  ensures traced_execution d log 'history 'before 'after 'identity 'secret fuel last **
    Interrupted.after_write (last <> LocalTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len

val append_execution (before middle after:CS.connection_state) (identity secret:B.bytes)
  (fuel1 fuel2:nat) (last:local_status) (left right:list LT.step)
  : Lemma
      (requires execution before middle identity secret fuel1 LocalProcessed left /\
        execution middle after identity secret fuel2 last right)
      (ensures execution before after identity secret (fuel1 + fuel2) last
        (List.append left right) /\
        LT.draws (List.append left right) == List.append (LT.draws left) (LT.draws right) /\
        LT.sent before.CS.cs_wire_log.CL.raw_sent (List.append left right) ==
          LT.sent middle.CS.cs_wire_log.CL.raw_sent right)

let current_execution_indexed
  (d:DS.buffered_driver) (model:BT.phys_buffer) (received committed:B.bytes)
  (log:GR.ref RT.trace) (history:RT.trace)
  (before after:CS.connection_state) (certificate_chain identity secret:B.bytes)
  (buffered:B.bytes) (buffered_len:SZ.t) (fuel:nat) (last:local_status) : slprop =
  exists* (steps:list LT.step).
    GR.pts_to log (List.append history (LT.draws steps)) **
    Interrupted.settled_indexed (last <> LocalTransportFailed)
      d after certificate_chain identity buffered buffered_len model received committed
      (LT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (execution before after identity secret fuel last steps)

fn process_ready_empty_local_action_once_indexed
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution_indexed d 'model 'received 'committed
        log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (status == LocalNotReady ==>
          not (Schedule.local_available 'st0) /\ not (Schedule.local_available st1)) /\
        (status == LocalUnsupported ==> unsupported 'st0) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)

fn drain_ready_empty_local_actions_indexed
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns result:drain_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution_indexed d 'model 'received 'committed
        log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials)
        'buffered 'buffered_len (SZ.v fuel) result.drain_last **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)

fn process_ready_empty_local_action_once_traced
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (status == LocalNotReady ==>
          not (Schedule.local_available 'st0) /\ not (Schedule.local_available st1)) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)

fn drain_ready_empty_local_actions_traced
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns result:drain_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials)
        'buffered 'buffered_len (SZ.v fuel) result.drain_last **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)

fn process_ready_empty_local_action_once
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      Interrupted.after_write (status <> LocalTransportFailed)
        d
        st1
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)

fn drain_ready_empty_local_actions
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns result:drain_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      Interrupted.after_write (result.drain_last <> LocalTransportFailed)
        d
        st1
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)
