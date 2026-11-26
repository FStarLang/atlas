module TLS13.Impl.Server.Driver.BufferedWorkflow

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BS = Common.BufferedStream
module CM = TLS13.Impl.ConnectionState.Model
module CR = TLS13.Impl.ConnectionState.Repr
module CQ = TLS13.Impl.ConnectionState.Queries
module CS = TLS13.Spec.StateMachine
module Crypto = TLS13.Crypto
module CryptoSpec = TLS13.Crypto.Spec
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module SP = TLS13.Impl.Server.CanonicalProtocol
module S = TLS13.Impl.Server
module Seq = FStar.Seq
module SS = TLS13.Impl.Server.Send
module SZ = FStar.SizeT
module T = TLS13.Types
module U8 = FStar.UInt8
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module O = TLS13.Impl.ServerCredentials
module U16 = FStar.UInt16
module GNG = TLS13.Wire.Generated.NamedGroup
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module List = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module LT = TLS13.Impl.Server.LocalTrace
module Sig = TLS13.Impl.Server.SignaturePreservation
module SigTrace = TLS13.Impl.Server.SignatureTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module HTO = TLS13.Impl.Server.HandshakeTrace.Output
module HC = TLS13.Impl.Server.HandshakeTrace.Current
module CI = Common.ChannelImplementation
module CL = TLS13.ConnectionLog
module MR = Pulse.Lib.MonotonicGhostRef
module ID = FStar.IndefiniteDescription

let rec read_budget_append fuel left right =
  match left with
  | [] -> ()
  | _::rest -> read_budget_append fuel rest right

let payload_selection_source
  (before after:CS.connection_state) (material:B.bytes_of_len 128)
  : Lemma
    (requires BH.selection_payload_transition before after material)
    (ensures selection_source before after
      [{ RT.width = 128; RT.value = Some material }])
  = ()

let compose_selection_source
  (before middle after:CS.connection_state) (first rest:RT.trace)
  : Lemma
    (requires selection_source before middle first /\
      selection_source middle after rest)
    (ensures selection_source before after (List.append first rest))
  = LP.append_memP_forall first rest

let rec local_draws
  (draws:RT.trace) (local:BL.local_status) (last:handshake_status)
  : Lemma
    (requires BL.finished_draws local draws /\
      last <> HandshakeRandomFailed /\
      (local == BL.LocalStepFailed ==> last == HandshakeStepFailed))
    (ensures finished_draws last draws)
  =
  match draws with
  | [] -> ()
  | event::rest ->
    if Some? event.RT.value then local_draws rest local last
    else ()

let rec append_finished
  (first rest:RT.trace) (last:handshake_status)
  : Lemma
    (requires finished_draws HandshakeOk first /\ finished_draws last rest)
    (ensures finished_draws last (List.append first rest))
  =
  match first with
  | [] -> ()
  | event::tail ->
    if Some? event.RT.value then append_finished tail rest last
    else ()

let local_fragment (before:CS.connection_state) (local:BL.local_status) (steps:list HT.step) : prop =
  match steps with
  | [step] -> step.HT.before == before /\
    (match step.HT.action with | HT.Local actual _ -> actual == local | _ -> False)
  | _ -> False

let flight_fragment (before:CS.connection_state) (flight:BH.server_flight_result) (steps:list HT.step) : prop =
  match steps with
  | [step] -> step.HT.before == before /\
    (match step.HT.action with | HT.Flight actual _ _ -> actual == flight | _ -> False)
  | _ -> False

let iteration (steps:list HT.step) : prop =
  match steps with
  | [step] ->
    entry_active step.HT.before /\
    (match step.HT.action with
     | HT.StartServer | HT.Local BL.LocalProcessed _ | HT.Flight BH.ServerFlightOk _ _ -> True
     | _ -> False)
  | [local; network] ->
    entry_active local.HT.before /\
    (match local.HT.action, network.HT.action with
     | HT.Local BL.LocalNotReady _, HT.Network _ _ _ _ result ->
       BS.DriveYield? result.BN.completed_drive_outcome \/ BS.DriveProgress? result.BN.completed_drive_outcome
     | _, _ -> False)
  | _ -> False

private let replay_stopped_flight (fuel:pos) (before after:CS.connection_state)
  (r:BH.server_flight_result{r <> BH.ServerFlightOk}) (steps:list HT.step)
  : Lemma (requires entry_active before /\ flight_fragment before r steps)
    (ensures replay_status fuel after steps == Some
      (if r = BH.ServerFlightTransportFailed then HandshakeTransportFailed else HandshakeStepFailed)) =
  let [s] = steps in
  let HT.Flight actual _ _ = s.action in
  match actual with | BH.ServerFlightTransportFailed | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> ()

let replay_iteration (fuel:nat{fuel > 0}) (after:CS.connection_state)
  (prefix rest:list HT.step)
  : Lemma
      (requires iteration prefix)
      (ensures replay_status fuel after (List.append prefix rest) ==
        replay_status (fuel - 1) after rest)
  =
  match prefix with
  | [step] ->
    (match step.HT.action with
     | HT.StartServer | HT.Local BL.LocalProcessed _ | HT.Flight BH.ServerFlightOk _ _ -> ()
     | _ -> ())
  | [local; network] ->
    assert (List.append [] rest == rest);
    assert (List.append [network] rest == network::rest);
    assert (List.append [local; network] rest == local::network::rest);
    (match local.HT.action, network.HT.action with
     | HT.Local BL.LocalNotReady _, HT.Network _ _ _ _ result ->
       (match result.BN.completed_drive_outcome with
        | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ -> ()
        | _ -> ())
     | _, _ -> ())
  | _ -> ()

ghost fn forget_input_indices
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (read_fuel fuel:nat) (last:handshake_status)
  requires current_handshake_indexed d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len
  ensures current_handshake d log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len
{
  unfold (current_handshake_indexed d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len);
  with draws steps. _;
  HC.journal_forget d #'received #steps #'before #'after #'identity #'secret #draws
    (2 * fuel) (last = HandshakeTransportFailed) (last = HandshakeOk);
  HC.io_forget d #'received #'before #'after #'identity #'secret #draws
    (2 * fuel) (last = HandshakeTransportFailed) (last = HandshakeOk);
  fold (current_handshake d log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len)
}

ghost fn observe_handshake
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:handshake_status)
  requires current_handshake d log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len
  ensures traced_handshake d.DS.buffered_driver_tcp_history log 'identity 'secret
      'history fuel last 'before 'after **
    Interrupted.after_write (last <> HandshakeTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len
{
  unfold (current_handshake d log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len);
  with draws. _;
  HC.observe d #'before #'after #'identity #'secret #draws
    (2 * fuel) (last = HandshakeTransportFailed) (last = HandshakeOk);
  Interrupted.reindex d (not (last = HandshakeTransportFailed)) (last <> HandshakeTransportFailed);
  fold (traced_handshake d.DS.buffered_driver_tcp_history log 'identity 'secret
    'history fuel last 'before 'after);
}

ghost fn resume_outputs (d:DS.buffered_driver) (#steps:list HT.step) (budget:nat)
  requires HC.journal d 'received 'before 'after 'certificate_chain 'identity 'secret
      'buffered 'buffered_len budget 'transport 'all_continuing 'draws steps **
    pure ('transport == false /\ 'all_continuing == true)
  returns result:Ghost.erased (list HT.step)
  ensures BN.received_indexed d 'after 'certificate_chain 'identity 'buffered 'buffered_len
      (HT.received 'received (Ghost.reveal result)) **
    pure (Ghost.reveal result == steps /\
      HTO.execution 'before 'after 'identity 'secret budget false true 'draws steps /\
      HT.reads_from 'received steps)
{
  rewrite (HC.journal d 'received 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len budget 'transport 'all_continuing 'draws steps)
    as (HC.journal d 'received 'before 'after 'certificate_chain 'identity 'secret
      'buffered 'buffered_len budget false true 'draws steps);
  HC.journal_resume d #'received #steps #'before #'after #'identity #'secret #'draws budget;
  Ghost.hide steps
}

ghost fn forget_journal_condition
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (read_fuel fuel:nat) (last:handshake_status)
  (condition:list HT.step -> prop)
  requires current_handshake_indexed_where d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len condition
  ensures current_handshake_indexed d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len
{
  unfold (current_handshake_indexed_where d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len condition);
  with draws steps. _;
  fold (current_handshake_indexed d read_fuel 'received log 'identity 'secret 'history fuel last 'before 'after
    'certificate_chain 'buffered 'buffered_len);
}

ghost fn close_draws_where
  (d:DS.buffered_driver)
  (read_fuel:nat)
  (#log:GR.ref RT.trace)
  (#identity:B.bytes) (#secret:B.bytes)
  (#history:RT.trace)
  (#draws:RT.trace)
  (#before:CS.connection_state)
  (#after:CS.connection_state)
  (#steps:list HT.step)
  (output_budget fuel:nat)
  (last:handshake_status)
  (#transport:bool) (#all_continuing:bool)
  (condition:list HT.step -> prop)
  requires GR.pts_to log (List.append history draws) **
           HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len output_budget
             transport all_continuing draws steps **
           pure (transport == (last = HandshakeTransportFailed) /\
             (last = HandshakeOk ==> all_continuing) /\
             output_budget <= 2 * fuel /\ bounded_draws fuel last draws /\ selection_source before after draws /\
             SigTrace.source identity secret before after draws /\
             replay_status fuel after steps == Some last /\ read_budget read_fuel steps /\ condition steps)
  ensures current_handshake_indexed_where d read_fuel 'received log identity secret history fuel last before after
    'certificate_chain 'buffered 'buffered_len condition
{
  HC.journal_widen d #'received #steps #before #after #identity #secret #draws output_budget (2 * fuel)
    transport all_continuing (last = HandshakeOk);
  rewrite (HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len (2 * fuel)
    transport (last = HandshakeOk) draws steps)
    as (HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len (2 * fuel)
      (last = HandshakeTransportFailed) (last = HandshakeOk) draws steps);
  introduce exists* (events:list HT.step).
    GR.pts_to log (List.append history draws) **
    HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len (2 * fuel)
      (last = HandshakeTransportFailed) (last = HandshakeOk) draws events **
    pure (bounded_draws fuel last draws /\ selection_source before after draws /\
      SigTrace.source identity secret before after draws /\ replay_status fuel after events == Some last /\
      read_budget read_fuel events /\ condition events)
    with steps;
  introduce exists* (suffix:RT.trace).
    (exists* (events:list HT.step).
    GR.pts_to log (List.append history suffix) **
    HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len (2 * fuel)
      (last = HandshakeTransportFailed) (last = HandshakeOk) suffix events **
    pure (bounded_draws fuel last suffix /\ selection_source before after suffix /\
      SigTrace.source identity secret before after suffix /\ replay_status fuel after events == Some last /\
      read_budget read_fuel events /\ condition events))
    with draws;
  fold (current_handshake_indexed_where d read_fuel 'received log identity secret history fuel last before after
    'certificate_chain 'buffered 'buffered_len condition);
}

ghost fn close_draws
  (d:DS.buffered_driver) (read_fuel:nat)
  (#log:GR.ref RT.trace) (#identity:B.bytes) (#secret:B.bytes)
  (#history:RT.trace) (#draws:RT.trace)
  (#before:CS.connection_state) (#after:CS.connection_state) (#steps:list HT.step)
  (output_budget fuel:nat) (last:handshake_status)
  (#transport:bool) (#all_continuing:bool)
  requires GR.pts_to log (List.append history draws) **
    HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len output_budget
      transport all_continuing draws steps **
    pure (transport == (last = HandshakeTransportFailed) /\
      (last = HandshakeOk ==> all_continuing) /\
      output_budget <= 2 * fuel /\ bounded_draws fuel last draws /\ selection_source before after draws /\
      SigTrace.source identity secret before after draws /\
      replay_status fuel after steps == Some last /\ read_budget read_fuel steps)
  ensures current_handshake_indexed d read_fuel 'received log identity secret history fuel last before after
    'certificate_chain 'buffered 'buffered_len
{
  close_draws_where d read_fuel #log #identity #secret #history #draws #before #after #steps
    output_budget fuel last #transport #all_continuing (fun _ -> True);
  forget_journal_condition #log d read_fuel fuel last (fun _ -> True);
}

ghost fn close_empty_draws
  (d:DS.buffered_driver)
  (read_fuel:nat)
  (#log:GR.ref RT.trace)
  (#identity:B.bytes) (#secret:B.bytes)
  (#before:CS.connection_state)
  (fuel:nat)
  (last:handshake_status)
  requires GR.pts_to log 'history **
    DS.buffered_driver_indexed d before 'certificate_chain identity 'buffered 'buffered_len
      'model 'received 'committed 'sent **
    pure (last <> HandshakeRandomFailed /\ last <> HandshakeTransportFailed /\
      replay_status fuel before [] == Some last)
  ensures current_handshake_indexed d read_fuel 'received log identity secret 'history fuel last before before
    'certificate_chain 'buffered 'buffered_len
{
  fold (BN.received_indexed d before 'certificate_chain identity 'buffered 'buffered_len 'received);
  HC.journal_empty d #'received #before #identity #secret (2 * fuel) (last = HandshakeOk);
  LP.append_l_nil (Ghost.reveal 'history);
  close_draws d read_fuel #log #identity #secret #'history #[] #before #before (2 * fuel) fuel last;
}

let local_source
  (d:DS.buffered_driver) (received:B.bytes) (log:GR.ref RT.trace) (identity secret:B.bytes) (history:RT.trace)
  (before after:CS.connection_state) (local:BL.local_status)
  (certificate_chain buffered:B.bytes) (buffered_len:SZ.t) : slprop =
  exists* draws events.
    GR.pts_to log (List.append history draws) **
    HC.journal d received before after certificate_chain identity secret buffered buffered_len 1
      (local = BL.LocalTransportFailed)
      (local = BL.LocalProcessed || local = BL.LocalNotReady) draws events **
    pure (BL.bounded_draws 1 local draws /\ SigTrace.source identity secret before after draws /\
      local_fragment before local events)

ghost fn summarize_local
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (local:BL.local_status)
  requires BL.current_execution_indexed d 'model 'received 'committed log 'history before after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len 1 local **
    pure (before.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived /\
      HT.selection_same before after /\
      (local == BL.LocalNotReady ==> not (TLS13.Impl.Server.Schedule.local_available before)) /\
      (local == BL.LocalUnsupported ==> BL.unsupported before))
  ensures local_source d 'received log 'identity 'secret 'history before after local 'certificate_chain 'buffered 'buffered_len
{
  unfold (BL.current_execution_indexed d 'model 'received 'committed log 'history before after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len 1 local);
  with steps. _;
  SigTrace.from_journal 'identity 'secret before after steps;
  let s = { HT.before = before; HT.after = after; HT.action = HT.Local local steps };
  rewrite (Interrupted.settled_indexed (local <> BL.LocalTransportFailed)
    d after 'certificate_chain 'identity 'buffered 'buffered_len 'model 'received 'committed
    (LT.sent before.CS.cs_wire_log.CL.raw_sent steps))
    as (Interrupted.settled_indexed (not (local = BL.LocalTransportFailed))
      d s.HT.after 'certificate_chain 'identity 'buffered 'buffered_len
      'model (HT.step_received 'received s.HT.action) 'committed
      (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action));
  HC.journal_record d #'received #s #'identity #'secret
    (local = BL.LocalTransportFailed) (local = BL.LocalProcessed || local = BL.LocalNotReady);
  rewrite (HC.journal d 'received s.HT.before s.HT.after 'certificate_chain 'identity 'secret 'buffered 'buffered_len 1
    (local = BL.LocalTransportFailed) (local = BL.LocalProcessed || local = BL.LocalNotReady)
    (HT.step_draws s.HT.action) [s])
    as (HC.journal d 'received before after 'certificate_chain 'identity 'secret 'buffered 'buffered_len 1
      (local = BL.LocalTransportFailed) (local = BL.LocalProcessed || local = BL.LocalNotReady)
      (LT.draws steps) [s]);
  introduce exists* (events:list HT.step).
    GR.pts_to log (List.append 'history (LT.draws steps)) **
    HC.journal d 'received before after 'certificate_chain 'identity 'secret 'buffered 'buffered_len 1
      (local = BL.LocalTransportFailed)
      (local = BL.LocalProcessed || local = BL.LocalNotReady) (LT.draws steps) events **
    pure (BL.bounded_draws 1 local (LT.draws steps) /\
      SigTrace.source 'identity 'secret before after (LT.draws steps) /\ local_fragment before local events)
    with [s];
  introduce exists* (draws:RT.trace).
    (exists* (events:list HT.step).
    GR.pts_to log (List.append 'history draws) **
    HC.journal d 'received before after 'certificate_chain 'identity 'secret 'buffered 'buffered_len 1
      (local = BL.LocalTransportFailed)
      (local = BL.LocalProcessed || local = BL.LocalNotReady) draws events **
    pure (BL.bounded_draws 1 local draws /\ SigTrace.source 'identity 'secret before after draws /\
      local_fragment before local events))
    with (LT.draws steps);
  fold (local_source d 'received log 'identity 'secret 'history before after local 'certificate_chain 'buffered 'buffered_len);
}

ghost fn close_local_draws
  (d:DS.buffered_driver)
  (read_fuel:nat)
  (#log:GR.ref RT.trace)
  (#identity:B.bytes) (#secret:B.bytes)
  (#before:CS.connection_state)
  (#after:CS.connection_state)
  (local:BL.local_status)
  (fuel:nat)
  (last:handshake_status)
  requires local_source d 'received log identity secret 'history before after local 'certificate_chain 'buffered 'buffered_len **
           pure (entry_active before /\ 1 <= fuel /\ last <> HandshakeRandomFailed /\
             local <> BL.LocalProcessed /\ local <> BL.LocalNotReady /\
             (local <> BL.LocalTransportFailed ==> last == HandshakeStepFailed) /\
             (last = HandshakeTransportFailed <==> local = BL.LocalTransportFailed) /\
             (last = HandshakeOk ==> local = BL.LocalProcessed \/ local = BL.LocalNotReady) /\
             after.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
               before.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
             (local == BL.LocalStepFailed ==> last == HandshakeStepFailed))
  ensures current_handshake_indexed d read_fuel 'received log identity secret 'history fuel last before after 'certificate_chain 'buffered 'buffered_len
{
  unfold (local_source d 'received log identity secret 'history before after local 'certificate_chain 'buffered 'buffered_len);
  with draws events. _;
  assert (GR.pts_to log (List.append 'history draws));
  local_draws draws local last;
  HC.journal_widen d #'received #events #before #after #identity #secret #draws 1 1
    (local = BL.LocalTransportFailed) (local = BL.LocalProcessed || local = BL.LocalNotReady)
    (last = HandshakeOk);
  close_draws d read_fuel #log #identity #secret #'history #draws #before #after 1 fuel last;
}

ghost fn join_draws_where
  (d:DS.buffered_driver) (read_fuel:nat) (#received:B.bytes) (#prefix:list HT.step)
  (#log:GR.ref RT.trace)
  (#identity:B.bytes) (#secret:B.bytes)
  (#history:RT.trace)
  (#first:RT.trace)
  (#before:CS.connection_state)
  (#middle:CS.connection_state)
  (#after:CS.connection_state)
  (prefix_budget remaining:nat)
  (budget:nat)
  (last:handshake_status)
  (condition:list HT.step -> prop)
  requires current_handshake_indexed d read_fuel (HT.received received prefix) log identity secret (List.append history first) remaining last middle after
             'certificate_chain 'buffered 'buffered_len **
           pure (HTO.execution before middle identity secret prefix_budget false true first prefix /\
             HT.reads_from received prefix /\
             prefix_budget <= 2 /\ List.length first <= 1 /\ finished_draws HandshakeOk first /\
             selection_source before middle first /\
             SigTrace.source identity secret before middle first /\
             iteration prefix /\ remaining + 1 == budget /\ read_budget read_fuel prefix /\
             (forall suffix. condition (List.append prefix suffix)))
  ensures current_handshake_indexed_where d read_fuel received log identity secret history budget last before after
    'certificate_chain 'buffered 'buffered_len condition
{
  unfold (current_handshake_indexed d read_fuel (HT.received received prefix) log identity secret (List.append history first) remaining last middle after
    'certificate_chain 'buffered 'buffered_len);
  with rest events. _;
  assert (GR.pts_to log (List.append (List.append history first) rest));
  append_finished first rest last;
  compose_selection_source before middle after first rest;
  SigTrace.append identity secret before middle after first rest;
  LP.append_length first rest;
  LP.append_assoc history first rest;
  replay_iteration budget after prefix events;
  read_budget_append read_fuel prefix events;
  HC.journal_join d #received #prefix #events #before #middle #after #identity #secret #first #rest
    prefix_budget (2 * remaining) (2 * budget) (last = HandshakeTransportFailed) (last = HandshakeOk);
  close_draws_where d read_fuel #log #identity #secret #history #(List.append first rest) #before #after
    (2 * budget) budget last condition;
}

ghost fn join_draws
  (d:DS.buffered_driver) (read_fuel:nat) (#received:B.bytes) (#prefix:list HT.step)
  (#log:GR.ref RT.trace) (#identity:B.bytes) (#secret:B.bytes)
  (#history:RT.trace) (#first:RT.trace)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (prefix_budget remaining budget:nat) (last:handshake_status)
  requires current_handshake_indexed d read_fuel (HT.received received prefix) log identity secret
      (List.append history first) remaining last middle after 'certificate_chain 'buffered 'buffered_len **
    pure (HTO.execution before middle identity secret prefix_budget false true first prefix /\
      HT.reads_from received prefix /\
      prefix_budget <= 2 /\ List.length first <= 1 /\ finished_draws HandshakeOk first /\
      selection_source before middle first /\ SigTrace.source identity secret before middle first /\
      iteration prefix /\ remaining + 1 == budget /\ read_budget read_fuel prefix)
  ensures current_handshake_indexed d read_fuel received log identity secret history budget last before after
    'certificate_chain 'buffered 'buffered_len
{
  join_draws_where d read_fuel #received #prefix #log #identity #secret #history #first #before #middle #after
    prefix_budget remaining budget last (fun _ -> True);
  forget_journal_condition #log d read_fuel budget last (fun _ -> True);
}

private let fuel_pred (fuel:SZ.t{SZ.v fuel > 0}) : Lemma (SZ.v (SZ.sub fuel 1sz) + 1 == SZ.v fuel) = ()

ghost fn record_flight
  (d:DS.buffered_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#material:B.bytes_of_len 128) (#event:RT.event)
  (flight:BH.server_flight_result)
  requires BH.current_flight_indexed d 'model 'received 'committed before after 'certificate_chain identity 'buffered 'buffered_len flight **
    pure (BH.selection_payload_transition before after material /\ Sig.same before after /\
      BH.server_hello_produced before after material flight /\
      (if BH.uses_hybrid_flight before then BH.hybrid_flight_correct before after material flight
       else BH.classical_flight_correct before after material flight) /\
      CQ.server_parameters_ready before /\
      before.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
      event == { RT.width = 128; RT.value = Some material })
  ensures exists* events.
    HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len 1
    (flight = BH.ServerFlightTransportFailed) (flight = BH.ServerFlightOk)
    [event] events ** pure (flight_fragment before flight events)
{
  unfold (BH.current_flight_indexed d 'model 'received 'committed before after 'certificate_chain identity 'buffered 'buffered_len flight);
  with output. _;
  let s = { HT.before = before; HT.after = after; HT.action = HT.Flight flight material output };
  rewrite (Interrupted.settled_indexed (flight <> BH.ServerFlightTransportFailed)
    d after 'certificate_chain identity 'buffered 'buffered_len 'model 'received 'committed
    (B.append before.CS.cs_wire_log.CL.raw_sent
      (Common.ProtocolImplementation.output_prefix output.BH.network output.BH.written)))
    as (Interrupted.settled_indexed (not (flight = BH.ServerFlightTransportFailed))
      d s.HT.after 'certificate_chain identity 'buffered 'buffered_len
      'model (HT.step_received 'received s.HT.action) 'committed
      (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action));
  HC.journal_record d #'received #s #identity #secret
    (flight = BH.ServerFlightTransportFailed) (flight = BH.ServerFlightOk);
  rewrite (HC.journal d 'received s.HT.before s.HT.after 'certificate_chain identity secret 'buffered 'buffered_len 1
    (flight = BH.ServerFlightTransportFailed) (flight = BH.ServerFlightOk) (HT.step_draws s.HT.action) [s])
    as (HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len 1
      (flight = BH.ServerFlightTransportFailed) (flight = BH.ServerFlightOk)
      [event] [s]);
  introduce exists* (events:list HT.step).
    HC.journal d 'received before after 'certificate_chain identity secret 'buffered 'buffered_len 1
      (flight = BH.ServerFlightTransportFailed) (flight = BH.ServerFlightOk)
      [event] events ** pure (flight_fragment before flight events)
    with [s];
}

ghost fn record_live_action
  (d:DS.buffered_driver) (#received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#action:HT.action) (#draws:RT.trace)
  (all_continuing:bool)
  requires BN.received_indexed d after 'certificate_chain identity 'buffered 'buffered_len
      (HT.step_received received action) **
    pure (HT.valid identity secret { HT.before = before; HT.after = after; HT.action = action } /\
      HT.step_reads_from received action /\
      HT.write_complete action /\ (all_continuing ==> HT.continuing action) /\
      draws == HT.step_draws action)
  ensures HC.journal d received before after 'certificate_chain identity secret 'buffered 'buffered_len
    1 false all_continuing draws [{ HT.before = before; HT.after = after; HT.action = action }]
{
  HC.journal_record_live d #received #{ HT.before = before; HT.after = after; HT.action = action } #identity #secret all_continuing;
  rewrite (HC.journal d received before after 'certificate_chain identity secret 'buffered 'buffered_len 1 false all_continuing
    (HT.step_draws action) [{ HT.before = before; HT.after = after; HT.action = action }])
    as (HC.journal d received before after 'certificate_chain identity secret 'buffered 'buffered_len 1 false all_continuing draws
      [{ HT.before = before; HT.after = after; HT.action = action }]);
}

fn control_snapshot
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent
  returns snapshot:CR.control_snapshot
  ensures
    DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (CR.control_snapshot_matches snapshot 'st0)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  rewrite
    (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as
    (CR.connection_exactly d.DS.buffered_driver_server 'st0);
  let snapshot =
    CQ.get_control_snapshot d.DS.buffered_driver_server;
  rewrite
    (CR.connection_exactly d.DS.buffered_driver_server 'st0)
    as
    (S.connection_exactly d.DS.buffered_driver_server 'st0);
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  snapshot
}

fn selection_ready
  (d:DS.buffered_driver)
  (#server_random:erased (b:B.bytes{B.length b == 32}))
  (#server_private_key:erased (b:B.bytes{B.length b == 32}))
  requires
    DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (
      'st0.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsClientHelloReceived)
  returns ready:bool
  ensures
    DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (ready <==> CQ.server_parameters_ready 'st0) **
    pure (
      ready ==>
      CR.server_selection_absent
        'st0.CS.cs_model.CS.model_handshake /\
      'st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret ==
        None /\
      Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      Some? 'st0.CS.cs_model.CS.model_config.CS.config_server /\
      (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello,
             'st0.CS.cs_model.CS.model_config.CS.config_server with
       | Some ch, Some cfg ->
         CM.can_select_server_parameters 'st0 {
           CS.server_selected_client_hello = ch;
           CS.server_selected_cipher_suite =
             CM.server_selected_suite 'st0;
           CS.server_selected_group = CM.named_group_of_kex_group (CM.client_hello_kex_group_for (ch));
           CS.server_selected_signature_scheme =
             CryptoSpec.credential_signature_scheme
               cfg.CS.server_credential_identity;
           CS.server_random = Ghost.reveal server_random;
           CS.server_key_share_private =
             Some (Ghost.reveal server_private_key);
           CS.server_key_share_public =
             CryptoSpec.x25519_public_from_private
               (Ghost.reveal server_private_key);
           CS.server_p256_private = Some (Ghost.reveal server_private_key);
           CS.server_p256_public =
             CryptoSpec.p256_public_from_private (Ghost.reveal server_private_key);
           CS.server_hybrid_private = None;
           CS.server_hybrid_share = CS.server_hybrid_absent;
           CS.server_selected_credential =
             cfg.CS.server_credential_identity;
         }
       | _, _ -> False))
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  assert (pure (SP.server_invariant_pure
    (Ghost.reveal d.DS.buffered_driver_initial)
    'st0.CS.cs_wire_log.TLS13.ConnectionLog.raw_received
    'st0.CS.cs_wire_log.TLS13.ConnectionLog.raw_sent
    'st0));
  assert (pure (SP.server_config_matches_credentials
    (Ghost.reveal d.DS.buffered_driver_initial)
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  (Ghost.reveal
    (DS.buffered_driver_canonical d).SP.canonical_server_supported_profile)
    'st0.CS.cs_wire_log.TLS13.ConnectionLog.raw_received
    'st0.CS.cs_wire_log.TLS13.ConnectionLog.raw_sent
    'st0
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity);
  fold (DS.buffered_driver_canonical_progress d 'st0);
  assert (pure (Some? 'st0.CS.cs_model.CS.model_config.CS.config_server));
  assert (pure (
    match 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello,
          'st0.CS.cs_model.CS.model_config.CS.config_server with
    | Some ch, Some cfg ->
      CS.cipher_suite_offered
        cfg.CS.server_supported_cipher_suites
        (CM.server_selected_suite 'st0) /\
      CS.cipher_suite_offered
        cfg.CS.server_supported_cipher_suites
        T.TLS_AES_128_GCM_SHA256 /\
      CS.named_group_offered
        cfg.CS.server_supported_groups
        T.X25519 /\
      (* G2: the selected group follows the peer's accepted key_share offer,
         so the profile must offer both groups the gate can pick. *)
      CS.named_group_offered
        cfg.CS.server_supported_groups
        T.Secp256r1 /\
      CS.signature_scheme_offered
        cfg.CS.server_allowed_signature_schemes
        (CryptoSpec.credential_signature_scheme
          cfg.CS.server_credential_identity) /\
      CS.sni_policy_accepts
        cfg.CS.server_sni_policy
        (TLS13.Wire.Semantics.clientHello_server_name ch)
    | _, _ -> True));
  rewrite
    (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as
    (CR.connection_exactly d.DS.buffered_driver_server 'st0);
  (* The negotiation query now returns the *selected* wire code (0 = refuse), so
     the server can accept AES-128-GCM-only clients as well as ChaCha20 ones. *)
  // Parity gap G5: the scheme the negotiation looks for in the client's offer
  // is the one this server's credential can produce, read off the credential
  // itself rather than pinned to rsa_pss_rsae_sha256.
  assert (pure (DS.server_driver_config_matches_credentials
    'st0
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  let cred_scheme =
    O.server_credential_signature_scheme d.DS.buffered_driver_credentials;
  let selected_suite =
    CQ.select_supported_server_parameters_runtime
      d.DS.buffered_driver_server
      cred_scheme
      #server_random
      #server_private_key;
  let ready = selected_suite <> 0us;
  rewrite
    (CR.connection_exactly d.DS.buffered_driver_server 'st0)
    as
    (S.connection_exactly d.DS.buffered_driver_server 'st0);
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  ready
}

fn rec drive_handshake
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
    BN.received_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered buffered_len 'received **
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
      app_out_len == DS.driver_app_out_capacity)
  returns result:handshake_result
  ensures
    exists* st1 buffered_after material_after network_out_bytes app_out_bytes.
      current_handshake_indexed d (SZ.v local_fuel) 'received log 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
        (Ghost.reveal 'history) (SZ.v fuel) result.handshake_status 'st0 st1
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
  decreases (SZ.v fuel)
{
  unfold (BN.received_indexed d 'st0 'certificate_chain 'credential_identity
    'buffered buffered_len 'received);
  with model committed sent. _;
  if (fuel = 0sz) {
    close_empty_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #'st0 (SZ.v fuel) HandshakeExhausted;
    ({
      handshake_status = HandshakeExhausted;
      handshake_pending_len = buffered_len;
    })
  } else {
    assert (pure (0 < SZ.v fuel));
    assert (pure (2 <= 2 * SZ.v fuel));
    let snapshot = control_snapshot d;
    let app_ready = snapshot.CR.snapshot_control_tag = 2uy;
    if app_ready {
      assert (pure (CR.control_snapshot_matches snapshot 'st0));
      assert (pure (
        'st0.CS.cs_model.CS.model_control == CS.ControlApplicationData));
      close_empty_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #'st0 (SZ.v fuel) HandshakeOk;
      ({
        handshake_status = HandshakeOk;
        handshake_pending_len = buffered_len;
      })
    } else {
      let failed = snapshot.CR.snapshot_control_tag = 5uy;
      if failed {
        close_empty_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #'st0 (SZ.v fuel) HandshakeStepFailed;
        ({
          handshake_status = HandshakeStepFailed;
          handshake_pending_len = buffered_len;
        })
      } else {
        assert (pure (entry_active 'st0));
        let client_hello_ready =
          (snapshot.CR.snapshot_control_tag = 1uy) &&
          (snapshot.CR.snapshot_handshake_stage_tag = 13uy);
        if client_hello_ready {
          assert (pure (CR.control_snapshot_matches snapshot 'st0));
          assert (pure (
            'st0.CS.cs_model.CS.model_control ==
              CS.ControlHandshaking CS.HsClientHelloReceived));
          let material_ok =
            RT.random_bytes #log
              material_payload
              DS.driver_material_capacity;
          with material_bytes.
            assert (pts_to material_payload material_bytes);
          let draw : Ghost.erased RT.event =
            Ghost.hide (RT.recorded 128 material_ok material_bytes);
          assert (GR.pts_to log
            (List.append (Ghost.reveal 'history) [Ghost.reveal draw]));
          if material_ok {
            assert (pure (B.length material_bytes == 128));
            Seq.lemma_len_slice material_bytes 0 32;
            Seq.lemma_len_slice material_bytes 32 64;
            let server_random : erased (b:B.bytes{B.length b == 32}) =
              Ghost.hide (TLS13.ConnectionLog.raw_slice material_bytes 0 32);
            let server_private_key : erased (b:B.bytes{B.length b == 32}) =
              Ghost.hide (TLS13.ConnectionLog.raw_slice material_bytes 32 64);
            let ready =
              selection_ready
                d
                #server_random
                #server_private_key;
            if ready {
              Seq.lemma_eq_elim
                (Ghost.reveal server_random)
                (TLS13.ConnectionLog.raw_slice material_bytes 0 32);
              Seq.lemma_eq_elim
                (Ghost.reveal server_private_key)
                (TLS13.ConnectionLog.raw_slice material_bytes 32 64);
              BH.lemma_select_server_parameters_input_ready_intro
                'st0
                material_bytes
                (Ghost.reveal server_random)
                (Ghost.reveal server_private_key);
              let differs =
                SS.server_random_differs_from_cst material_payload;
              if differs {
                // RFC 10024: answer with X25519MLKEM768 when the build prefers
                // it and the ClientHello offered it; otherwise the classical
                // (EC)DH group.  Either way there is no HelloRetryRequest.
                let hybrid_eligible = BH.hybrid_server_hello_eligible_indexed d;
                if (KEX.server_prefers_hybrid && hybrid_eligible) {
                  let flight =
                    BH.select_derive_send_hybrid_server_hello_from_payload_once_indexed
                      d
                      material_payload
                      DS.driver_material_capacity
                      network_out
                      network_out_len
                      app_out
                      app_out_len;
                  with st_flight.
                    assert (BH.current_flight_indexed d model 'received committed 'st0 st_flight
                      'certificate_chain 'credential_identity 'buffered buffered_len flight);
                  record_flight d #'st0 #st_flight #'credential_identity
                    #(O.private_material d.DS.buffered_driver_credentials) #material_bytes #(Ghost.reveal draw) flight;
                  with flight_steps. _;
                  payload_selection_source 'st0 st_flight material_bytes;
                  match flight {
                    BH.ServerFlightOk -> {
                      let prefix = resume_outputs d 1;
                      let next_fuel = SZ.sub fuel 1sz;
                      fuel_pred fuel;
                      assert (pure (SZ.v next_fuel < SZ.v fuel));
                      let result = drive_handshake #log
                        d
                        empty_payload
                        material_payload
                        network_out
                        network_out_len
                        app_out
                        app_out_len
                        buffered_len
                        local_fuel
                        next_fuel;
                      with st_final buffered_final.
                        assert (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
                          (List.append (Ghost.reveal 'history) [Ghost.reveal draw])
                          (SZ.v next_fuel) result.handshake_status st_flight st_final
                          'certificate_chain buffered_final result.handshake_pending_len);
                      join_draws d (SZ.v local_fuel) #'received #(Ghost.reveal prefix) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                        #[Ghost.reveal draw] #'st0 #st_flight #st_final
                        1 (SZ.v next_fuel) (SZ.v fuel) result.handshake_status;
                      result
                    }
                    BH.ServerFlightTransportFailed -> {
                      replay_stopped_flight (SZ.v fuel) 'st0 st_flight flight flight_steps;
                      close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                        #[Ghost.reveal draw] #'st0 #st_flight 1 (SZ.v fuel) HandshakeTransportFailed;
                      ({
                        handshake_status = HandshakeTransportFailed;
                        handshake_pending_len = buffered_len;
                      })
                    }
                    _ -> {
                      replay_stopped_flight (SZ.v fuel) 'st0 st_flight flight flight_steps;
                      close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                        #[Ghost.reveal draw] #'st0 #st_flight 1 (SZ.v fuel) HandshakeStepFailed;
                      ({
                        handshake_status = HandshakeStepFailed;
                        handshake_pending_len = buffered_len;
                      })
                    }
                  }
                } else {
                  SS.lemma_mk_server_hello_witness_bytesize (CM.stored_client_hello_named_group 'st0)
                    (TLS13.ConnectionLog.raw_slice material_bytes 0 32)
                    (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group 'st0)
                      (TLS13.ConnectionLog.raw_slice material_bytes 32 64))
                    (CM.stored_client_hello_session_id 'st0)
                    (CM.server_selected_suite 'st0);
                  let flight =
                    BH.select_derive_send_server_hello_from_payload_once_indexed
                      d
                      material_payload
                      DS.driver_material_capacity
                      network_out
                      network_out_len
                      app_out
                      app_out_len;
                  with st_flight.
                    assert (BH.current_flight_indexed d model 'received committed 'st0 st_flight
                      'certificate_chain 'credential_identity 'buffered buffered_len flight);
                  record_flight d #'st0 #st_flight #'credential_identity
                    #(O.private_material d.DS.buffered_driver_credentials) #material_bytes #(Ghost.reveal draw) flight;
                  with flight_steps. _;
                  payload_selection_source 'st0 st_flight material_bytes;
                  match flight {
                    BH.ServerFlightOk -> {
                      let prefix = resume_outputs d 1;
                      let next_fuel = SZ.sub fuel 1sz;
                      fuel_pred fuel;
                      assert (pure (SZ.v next_fuel < SZ.v fuel));
                      let result = drive_handshake #log
                        d
                        empty_payload
                        material_payload
                        network_out
                        network_out_len
                        app_out
                        app_out_len
                        buffered_len
                        local_fuel
                        next_fuel;
                      with st_final buffered_final.
                        assert (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
                          (List.append (Ghost.reveal 'history) [Ghost.reveal draw])
                          (SZ.v next_fuel) result.handshake_status st_flight st_final
                          'certificate_chain buffered_final result.handshake_pending_len);
                      join_draws d (SZ.v local_fuel) #'received #(Ghost.reveal prefix) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                        #[Ghost.reveal draw] #'st0 #st_flight #st_final
                        1 (SZ.v next_fuel) (SZ.v fuel) result.handshake_status;
                      result
                    }
                    BH.ServerFlightTransportFailed -> {
                      replay_stopped_flight (SZ.v fuel) 'st0 st_flight flight flight_steps;
                      close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                        #[Ghost.reveal draw] #'st0 #st_flight 1 (SZ.v fuel) HandshakeTransportFailed;
                      ({
                        handshake_status = HandshakeTransportFailed;
                        handshake_pending_len = buffered_len;
                      })
                    }
                    _ -> {
                      replay_stopped_flight (SZ.v fuel) 'st0 st_flight flight flight_steps;
                      close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                        #[Ghost.reveal draw] #'st0 #st_flight 1 (SZ.v fuel) HandshakeStepFailed;
                      ({
                        handshake_status = HandshakeStepFailed;
                        handshake_pending_len = buffered_len;
                      })
                    }
                  }
                }
              } else {
                fold (BN.received_indexed d 'st0 'certificate_chain 'credential_identity
                  'buffered buffered_len 'received);
                record_live_action d #'received #'st0 #'st0 #'credential_identity #(O.private_material d.DS.buffered_driver_credentials)
                  #(HT.StoppedRefresh HT.RefreshSentinelCollision (Ghost.reveal draw)) #[Ghost.reveal draw] false;
                close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                  #[Ghost.reveal draw] #'st0 #'st0 1 (SZ.v fuel) HandshakeSentinelCollision;
                ({
                  handshake_status = HandshakeSentinelCollision;
                  handshake_pending_len = buffered_len;
                })
              }
            } else {
              fold (BN.received_indexed d 'st0 'certificate_chain 'credential_identity
                'buffered buffered_len 'received);
              record_live_action d #'received #'st0 #'st0 #'credential_identity #(O.private_material d.DS.buffered_driver_credentials)
                #(HT.StoppedRefresh HT.RefreshSelectionNotReady (Ghost.reveal draw)) #[Ghost.reveal draw] false;
              close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
                #[Ghost.reveal draw] #'st0 #'st0 1 (SZ.v fuel) HandshakeSelectionNotReady;
              ({
                handshake_status = HandshakeSelectionNotReady;
                handshake_pending_len = buffered_len;
              })
            }
          } else {
            fold (BN.received_indexed d 'st0 'certificate_chain 'credential_identity
              'buffered buffered_len 'received);
            record_live_action d #'received #'st0 #'st0 #'credential_identity #(O.private_material d.DS.buffered_driver_credentials)
              #(HT.StoppedRefresh HT.RefreshRandomFailed (Ghost.reveal draw)) #[Ghost.reveal draw] false;
            close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history)
              #[Ghost.reveal draw] #'st0 #'st0 1 (SZ.v fuel) HandshakeRandomFailed;
            ({
              handshake_status = HandshakeRandomFailed;
              handshake_pending_len = buffered_len;
            })
          }
        } else {
          assert (pure ('st0.CS.cs_model.CS.model_control <>
            CS.ControlHandshaking CS.HsClientHelloReceived));
          let local =
            BL.process_ready_empty_local_action_once_indexed #log
              d
              empty_payload
              network_out
              network_out_len
              app_out
              app_out_len;
          with st_local.
            assert (BL.current_execution_indexed d model 'received committed log 'history 'st0 st_local 'certificate_chain 'credential_identity
              (O.private_material d.DS.buffered_driver_credentials) 'buffered buffered_len 1 local);
          summarize_local #log d #'st0 #st_local local;
          match local {
            BL.LocalProcessed -> {
              unfold (local_source d 'received log 'credential_identity
                (O.private_material d.DS.buffered_driver_credentials) 'history
                'st0 st_local BL.LocalProcessed 'certificate_chain 'buffered buffered_len);
              with draws local_steps. _;
              assert (GR.pts_to log (List.append (Ghost.reveal 'history) draws));
              let prefix = resume_outputs d 1;
              local_draws draws BL.LocalProcessed HandshakeOk;
              let next_fuel = SZ.sub fuel 1sz;
              assert (pure (SZ.v next_fuel < SZ.v fuel));
              let result = drive_handshake #log
                d
                empty_payload
                material_payload
                network_out
                network_out_len
                app_out
                app_out_len
                buffered_len
                local_fuel
                next_fuel;
              with st_final buffered_final.
                assert (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity (O.private_material d.DS.buffered_driver_credentials) (List.append (Ghost.reveal 'history) draws)
                  (SZ.v next_fuel) result.handshake_status st_local st_final
                  'certificate_chain buffered_final result.handshake_pending_len);
              join_draws d (SZ.v local_fuel) #'received #(Ghost.reveal prefix) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history) #draws
                #'st0 #st_local #st_final
                1 (SZ.v next_fuel) (SZ.v fuel) result.handshake_status;
              result
            }
            BL.LocalNotReady -> {
              unfold (local_source d 'received log 'credential_identity
                (O.private_material d.DS.buffered_driver_credentials) 'history
                'st0 st_local BL.LocalNotReady 'certificate_chain 'buffered buffered_len);
              with draws local_steps. _;
              assert (GR.pts_to log (List.append (Ghost.reveal 'history) draws));
              let prefix = resume_outputs d 1;
              local_draws draws BL.LocalNotReady HandshakeOk;
              local_draws draws BL.LocalNotReady HandshakeStepFailed;
              assert (pure (bounded_draws (SZ.v fuel) HandshakeStepFailed draws));
              local_draws draws BL.LocalNotReady HandshakeExhausted;
              assert (pure (bounded_draws (SZ.v fuel) HandshakeExhausted draws));
              with old_network old_application.
                assert (pts_to network_out old_network ** pts_to app_out old_application);
              let read_log = GR.alloc #(list B.bytes) [];
              let network =
                BN.drive_traced #read_log
                  d
                  network_out
                  network_out_len
                  app_out
                  app_out_len
                  buffered_len
                  local_fuel;
              with chunks st_network network_pending new_network new_application.
                assert (BN.received_indexed d st_network
                  'certificate_chain 'credential_identity network_pending
                  network.BN.completed_drive_pending_len
                  (BS.received_after (HT.received 'received (Ghost.reveal prefix)) chunks) **
                  GR.pts_to read_log (List.append [] chunks) **
                  pts_to network_out new_network ** pts_to app_out new_application);
              GR.free read_log;
              assert (pure (selection_source 'st0 st_network draws));
              rewrite (BN.received_indexed d st_network 'certificate_chain 'credential_identity
                network_pending network.BN.completed_drive_pending_len
                (BS.received_after (HT.received 'received (Ghost.reveal prefix)) chunks))
                as (BN.received_indexed d st_network 'certificate_chain 'credential_identity
                  network_pending network.BN.completed_drive_pending_len
                  (HT.step_received (HT.received 'received (Ghost.reveal prefix))
                    (HT.Network old_network new_network old_application new_application network)));
              record_live_action d #(HT.received 'received (Ghost.reveal prefix))
                #st_local #st_network #'credential_identity #(O.private_material d.DS.buffered_driver_credentials)
                #(HT.Network old_network new_network old_application new_application network) #[]
                (BS.DriveYield? network.BN.completed_drive_outcome);
              let network_steps : Ghost.erased (list HT.step) =
                Ghost.hide [{ HT.before = st_local; HT.after = st_network;
                  HT.action = HT.Network old_network new_network old_application new_application network }];
              read_budget_append (SZ.v local_fuel) (Ghost.reveal prefix) (Ghost.reveal network_steps);
              rewrite (HC.journal d (HT.received 'received (Ghost.reveal prefix)) st_local st_network
                'certificate_chain 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
                network_pending network.BN.completed_drive_pending_len 1 false
                (BS.DriveYield? network.BN.completed_drive_outcome) []
                [{ HT.before = st_local; HT.after = st_network;
                  HT.action = HT.Network old_network new_network old_application new_application network }])
                as (HC.journal d (HT.received 'received (Ghost.reveal prefix)) st_local st_network
                  'certificate_chain 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
                  network_pending network.BN.completed_drive_pending_len 1 false
                  (BS.DriveYield? network.BN.completed_drive_outcome) [] (Ghost.reveal network_steps));
              HC.journal_join d #'received #(Ghost.reveal prefix) #(Ghost.reveal network_steps) #'st0 #st_local #st_network
                #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #draws #[]
                1 1 2 false (BS.DriveYield? network.BN.completed_drive_outcome);
              SigTrace.append 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
                'st0 st_local st_network draws [];
              LP.append_l_nil draws;
              assert (pure (SigTrace.source 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
                'st0 st_network draws));
              rewrite (HC.journal d 'received 'st0 st_network 'certificate_chain 'credential_identity
                (O.private_material d.DS.buffered_driver_credentials) network_pending network.BN.completed_drive_pending_len 2 false
                (BS.DriveYield? network.BN.completed_drive_outcome) (List.append draws [])
                (List.append (Ghost.reveal prefix) (Ghost.reveal network_steps)))
                as (HC.journal d 'received 'st0 st_network 'certificate_chain 'credential_identity
                  (O.private_material d.DS.buffered_driver_credentials) network_pending network.BN.completed_drive_pending_len 2 false
                  (BS.DriveYield? network.BN.completed_drive_outcome) draws
                  (List.append (Ghost.reveal prefix) (Ghost.reveal network_steps)));
              match network.BN.completed_drive_outcome {
                BS.DriveYield _ _ _ _ -> {
                  let prefix = resume_outputs d 2;
                  let next_fuel = SZ.sub fuel 1sz;
                  assert (pure (SZ.v next_fuel < SZ.v fuel));
                  let result = drive_handshake #log
                    d
                    empty_payload
                    material_payload
                    network_out
                    network_out_len
                    app_out
                    app_out_len
                    network.BN.completed_drive_pending_len
                    local_fuel
                    next_fuel;
                  with st_final buffered_final.
                    assert (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity (O.private_material d.DS.buffered_driver_credentials) (List.append (Ghost.reveal 'history) draws)
                      (SZ.v next_fuel) result.handshake_status st_network st_final
                      'certificate_chain buffered_final result.handshake_pending_len);
                  join_draws d (SZ.v local_fuel) #'received #(Ghost.reveal prefix) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history) #draws
                    #'st0 #st_network #st_final
                    2 (SZ.v next_fuel) (SZ.v fuel) result.handshake_status;
                  result
                }
                BS.DriveProgress _ _ _ -> {
                  let prefix = resume_outputs d 2;
                  let next_fuel = SZ.sub fuel 1sz;
                  assert (pure (SZ.v next_fuel < SZ.v fuel));
                  let result = drive_handshake #log
                    d
                    empty_payload
                    material_payload
                    network_out
                    network_out_len
                    app_out
                    app_out_len
                    network.BN.completed_drive_pending_len
                    local_fuel
                    next_fuel;
                  with st_final buffered_final.
                    assert (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity (O.private_material d.DS.buffered_driver_credentials) (List.append (Ghost.reveal 'history) draws)
                      (SZ.v next_fuel) result.handshake_status st_network st_final
                      'certificate_chain buffered_final result.handshake_pending_len);
                  join_draws d (SZ.v local_fuel) #'received #(Ghost.reveal prefix) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history) #draws
                    #'st0 #st_network #st_final
                    2 (SZ.v next_fuel) (SZ.v fuel) result.handshake_status;
                  result
                }
                BS.DriveExhausted -> {
                  local_draws draws BL.LocalNotReady HandshakeExhausted;
                  close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history) #draws
                    #'st0 #st_network
                    2 (SZ.v fuel) HandshakeExhausted;
                  ({
                    handshake_status = HandshakeExhausted;
                    handshake_pending_len =
                      network.BN.completed_drive_pending_len;
                  })
                }
                _ -> {
                  local_draws draws BL.LocalNotReady HandshakeStepFailed;
                  close_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #(Ghost.reveal 'history) #draws
                    #'st0 #st_network
                    2 (SZ.v fuel) HandshakeStepFailed;
                  ({
                    handshake_status = HandshakeStepFailed;
                    handshake_pending_len =
                      network.BN.completed_drive_pending_len;
                  })
                }
              }
            }
            BL.LocalTransportFailed -> {
              close_local_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials)
                #'st0 #st_local BL.LocalTransportFailed (SZ.v fuel) HandshakeTransportFailed;
              ({
                handshake_status = HandshakeTransportFailed;
                handshake_pending_len = buffered_len;
              })
            }
            _ -> {
              close_local_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #'st0 #st_local local (SZ.v fuel) HandshakeStepFailed;
              ({
                handshake_status = HandshakeStepFailed;
                handshake_pending_len = buffered_len;
              })
            }
          }
        }
      }
    }
  }
}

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
    BN.received_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered buffered_len 'received **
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
      current_handshake_indexed_where d (SZ.v local_fuel) 'received log 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
        (Ghost.reveal 'history) (SZ.v fuel) result.handshake_status 'st0 st1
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
{
  unfold (BN.received_indexed d 'st0 'certificate_chain 'credential_identity
    'buffered buffered_len 'received);
  with model committed sent. _;
  if (fuel = 0sz) {
    close_empty_draws d (SZ.v local_fuel) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials) #'st0 (SZ.v fuel) HandshakeExhausted;
    unfold (current_handshake_indexed d (SZ.v local_fuel) 'received log 'credential_identity
      (O.private_material d.DS.buffered_driver_credentials) 'history (SZ.v fuel) HandshakeExhausted
      'st0 'st0 'certificate_chain 'buffered buffered_len);
    with draws steps. _;
    assert (pure (startup_shape (SZ.v fuel) steps));
    fold (current_handshake_indexed_where d (SZ.v local_fuel) 'received log 'credential_identity
      (O.private_material d.DS.buffered_driver_credentials) 'history (SZ.v fuel) HandshakeExhausted
      'st0 'st0 'certificate_chain 'buffered buffered_len (startup_shape (SZ.v fuel)));
    ({
      handshake_status = HandshakeExhausted;
      handshake_pending_len = buffered_len;
    })
  } else {
    let _ =
      BH.start_server_once_indexed
        d
        empty_payload
        network_out
        network_out_len
        app_out
        app_out_len;
    Sig.started 'st0;
    fold (BN.received_indexed d (CM.started_server_state 'st0) 'certificate_chain 'credential_identity
      'buffered buffered_len 'received);
    record_live_action d #'received #'st0 #(CM.started_server_state 'st0) #'credential_identity
      #(O.private_material d.DS.buffered_driver_credentials) #HT.StartServer #[] true;
    let prefix = resume_outputs d 1;
    let next_fuel = SZ.sub fuel 1sz;
    assert (pure (SZ.v next_fuel < SZ.v fuel));
    let result = drive_handshake #log
      d
      empty_payload
      material_payload
      network_out
      network_out_len
      app_out
      app_out_len
      buffered_len
      local_fuel
      next_fuel;
    with st_final buffered_final.
      assert (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity (O.private_material d.DS.buffered_driver_credentials) (Ghost.reveal 'history)
        (SZ.v next_fuel) result.handshake_status (CM.started_server_state 'st0) st_final
        'certificate_chain buffered_final result.handshake_pending_len);
    LP.append_l_nil (Ghost.reveal 'history);
    rewrite (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity
      (O.private_material d.DS.buffered_driver_credentials) 'history
      (SZ.v next_fuel) result.handshake_status (CM.started_server_state 'st0) st_final
      'certificate_chain buffered_final result.handshake_pending_len)
      as (current_handshake_indexed d (SZ.v local_fuel) (HT.received 'received (Ghost.reveal prefix)) log 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) (List.append 'history [])
        (SZ.v next_fuel) result.handshake_status (CM.started_server_state 'st0) st_final
        'certificate_chain buffered_final result.handshake_pending_len);
    join_draws_where d (SZ.v local_fuel) #'received #(Ghost.reveal prefix) #log #'credential_identity #(O.private_material d.DS.buffered_driver_credentials)
      #(Ghost.reveal 'history) #[] #'st0 #(CM.started_server_state 'st0) #st_final
      1 (SZ.v next_fuel) (SZ.v fuel) result.handshake_status (startup_shape (SZ.v fuel));
    result
  }
}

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
{
  unfold (DS.buffered_driver_exactly d 'st0 'certificate_chain 'credential_identity
    'buffered buffered_len);
  with model received committed sent. _;
  fold (BN.received_indexed d 'st0 'certificate_chain 'credential_identity
    'buffered buffered_len received);
  let result = run_indexed #log d empty_payload material_payload network_out network_out_len
    app_out app_out_len buffered_len local_fuel fuel;
  forget_journal_condition #log d (SZ.v local_fuel) (SZ.v fuel) result.handshake_status
    (startup_shape (SZ.v fuel));
  forget_input_indices #log d (SZ.v local_fuel) (SZ.v fuel) result.handshake_status;
  result
}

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
      Interrupted.after_write (result.handshake_status <> HandshakeTransportFailed)
        d st1 'certificate_chain 'credential_identity
        buffered_after result.handshake_pending_len **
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
{
  let log = GR.alloc #RT.trace [];
  let result = run_traced #log
    d empty_payload material_payload network_out network_out_len
    app_out app_out_len buffered_len local_fuel fuel;
  observe_handshake #log d (SZ.v fuel) result.handshake_status;
  with st1 buffered_after material_after network_out_bytes app_out_bytes.
    assert (
      Interrupted.after_write (result.handshake_status <> HandshakeTransportFailed)
        d st1 'certificate_chain 'credential_identity
        buffered_after result.handshake_pending_len **
      traced_handshake d.DS.buffered_driver_tcp_history log 'credential_identity (O.private_material d.DS.buffered_driver_credentials) [] (SZ.v fuel) result.handshake_status 'st0 st1 **
      pts_to material_payload material_after **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  unfold (traced_handshake d.DS.buffered_driver_tcp_history log 'credential_identity (O.private_material d.DS.buffered_driver_credentials) [] (SZ.v fuel) result.handshake_status 'st0 st1);
  with draws. assert (GR.pts_to log (List.append [] draws));
  unfold (HTO.outputs d.DS.buffered_driver_tcp_history 'st0 st1 'credential_identity
    (O.private_material d.DS.buffered_driver_credentials) (2 * SZ.v fuel)
    (result.handshake_status = HandshakeTransportFailed) (result.handshake_status = HandshakeOk) draws);
  GR.free log;
  result
}
