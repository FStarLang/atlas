module TLS13.Impl.Client.HandshakeTrace.Workflow

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module HC = TLS13.Impl.Client.HandshakeTrace.Current
module O = TLS13.Impl.Client.HandshakeTrace.Output
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module RT = TLS13.Crypto.RandomTrace
module Interrupted = TLS13.Impl.Client.Driver.Interrupted
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let application_ready (st:CS.connection_state) : bool =
  CS.ControlApplicationData? st.cs_model.model_control &&
  B.length st.cs_model.model_handshake.hs_buffers.hb_encrypted_server_handshake_bytes = 0 &&
  st.cs_model.model_handshake.hs_buffers.hb_encrypted_server_handshake_parsed = 0

let entry_active (st:CS.connection_state) : bool =
  not (application_ready st) && not (CS.ControlFailed? st.cs_model.model_control)

let handshake_read_allowed (st:CS.connection_state) : bool =
  match st.cs_model.model_control with
  | CS.ControlNew -> true
  | CS.ControlHandshaking stage ->
    not (CS.HsServerFinishedVerified? stage || CS.HsClientFinishedSent? stage)
  | _ -> false

module CR = TLS13.Impl.ConnectionState.Repr

let snapshot_read_allowed (s:CR.control_snapshot) : bool =
  s.snapshot_control_tag = 0uy ||
  (s.snapshot_control_tag = 1uy && s.snapshot_handshake_stage_tag <> 10uy && s.snapshot_handshake_stage_tag <> 11uy)

let snapshot_read_correct (s:CR.control_snapshot) (st:CS.connection_state)
  : Lemma (requires CR.control_snapshot_matches s st)
    (ensures snapshot_read_allowed s == handshake_read_allowed st) =
  match st.cs_model.model_control with | CS.ControlHandshaking stage -> (match stage with | _ -> ()) | _ -> ()

let application_ready_correct (st:CS.connection_state)
  : Lemma
      (application_ready st <==>
        st.cs_model.model_control == CS.ControlApplicationData /\
        CS.protected_handshake_buffer_empty st.cs_model)
  =
  if B.length st.cs_model.model_handshake.hs_buffers.hb_encrypted_server_handshake_bytes = 0 then
    FStar.Seq.lemma_eq_intro st.cs_model.model_handshake.hs_buffers.hb_encrypted_server_handshake_bytes B.empty

let rec replay_status (fuel:nat) (after:CS.connection_state) (steps:list HT.step)
  : GTot (option DS.driver_workflow_status) (decreases steps) =
  if fuel = 0 then (if L.isEmpty steps then Some DS.DriverWorkflowExhausted else None)
  else match steps with
  | [] ->
    if application_ready after then Some DS.DriverWorkflowOk
    else if CS.ControlFailed? after.cs_model.model_control then Some DS.DriverWorkflowStepFailed
    else None
  | step::rest ->
    if not (entry_active step.before) then None
    else match step.action with
    | HT.Local local _ _ ->
      if local.ready_local_processed then
        if local.ready_local_resp.status = CT.StepOk && HT.write_complete step.action then
          (match rest with
           | drained::tail ->
             if HT.Drained? drained.action then replay_status (fuel-1) after tail else None
           | [] -> None)
        else if L.isEmpty rest then Some DS.DriverWorkflowStepFailed else None
      else if local.ready_local_action.next_local_ready || not (handshake_read_allowed step.before) then
        if L.isEmpty rest then Some DS.DriverWorkflowStepFailed else None
      else
        (match rest with
         | network::tail ->
           (match network.action with
            | HT.Network _ _ _ _ result ->
              if SZ.v (Ghost.reveal result.completed_drive_read_fuel) <> fuel then None
              else
                (match result.completed_drive_outcome with
                 | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ ->
                   replay_status (fuel-1) after tail
                 | BS.DriveExhausted ->
                   if L.isEmpty tail then Some DS.DriverWorkflowExhausted else None
                 | _ -> if L.isEmpty tail then Some DS.DriverWorkflowStepFailed else None)
            | _ -> None)
         | [] -> None)
    | _ -> None

let local_stops (fuel:pos) (after:CS.connection_state) (local:HT.step)
  : Lemma
      (requires entry_active local.before /\
        (match local.action with
         | HT.Local result _ _ ->
           if result.ready_local_processed then
             result.ready_local_resp.status <> CT.StepOk \/ not (HT.write_complete local.action)
           else result.ready_local_action.next_local_ready || not (handshake_read_allowed local.before)
         | _ -> False))
      (ensures replay_status fuel after [local] == Some DS.DriverWorkflowStepFailed)
= ()

let local_continues (fuel:pos) (after:CS.connection_state) (local drained:HT.step)
  : Lemma
      (requires entry_active local.before /\ HT.Drained? drained.action /\
        (match local.action with
         | HT.Local result _ _ ->
           result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk /\
           HT.write_complete local.action
         | _ -> False))
      (ensures forall tail. replay_status fuel after (L.append [local;drained] tail) ==
        replay_status (fuel-1) after tail)
  =
  let law (tail:list HT.step)
    : Lemma (replay_status fuel after (L.append [local;drained] tail) ==
        replay_status (fuel-1) after tail) =
    assert (L.append [local;drained] tail == local::drained::tail)
      by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro law

let network_continues (fuel:pos) (after:CS.connection_state) (local network:HT.step)
  : Lemma
      (requires entry_active local.before /\ handshake_read_allowed local.before /\
        (match local.action with
         | HT.Local result _ _ ->
           not result.ready_local_processed /\ not result.ready_local_action.next_local_ready
         | _ -> False) /\
        (match network.action with
         | HT.Network _ _ _ _ result ->
           SZ.v (Ghost.reveal result.completed_drive_read_fuel) == fuel /\
           (BS.DriveYield? result.completed_drive_outcome \/ BS.DriveProgress? result.completed_drive_outcome)
         | _ -> False))
      (ensures forall tail. replay_status fuel after (L.append [local;network] tail) ==
        replay_status (fuel-1) after tail)
  =
  let law (tail:list HT.step)
    : Lemma (replay_status fuel after (L.append [local;network] tail) ==
        replay_status (fuel-1) after tail) =
    assert (L.append [local;network] tail == local::network::tail)
      by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro law

let network_stops (fuel:pos) (after:CS.connection_state) (local network:HT.step)
  : Lemma
      (requires entry_active local.before /\ handshake_read_allowed local.before /\
        (match local.action with
         | HT.Local result _ _ ->
           not result.ready_local_processed /\ not result.ready_local_action.next_local_ready
         | _ -> False) /\
        (match network.action with
         | HT.Network _ _ _ _ result ->
           SZ.v (Ghost.reveal result.completed_drive_read_fuel) == fuel
         | _ -> False))
      (ensures (match network.action with
        | HT.Network _ _ _ _ result ->
          (match result.completed_drive_outcome with
           | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ -> True
           | BS.DriveExhausted ->
             replay_status fuel after [local;network] == Some DS.DriverWorkflowExhausted
           | _ ->
             replay_status fuel after [local;network] == Some DS.DriverWorkflowStepFailed)
        | _ -> False))
= ()

let current (d:DS.top_driver) (received:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (buffered:B.bytes) (buffered_len:SZ.t) (fuel capacity certificate_capacity:nat)
  (transport:bool) (last:DS.driver_workflow_status) : slprop =
  exists* (steps:list HT.step).
    HC.io_journal d received before after history final_history buffered buffered_len
      (2*fuel) transport (last = DS.DriverWorkflowOk) steps **
    pure (replay_status fuel after steps == Some last /\ HT.output_capacity capacity steps /\
      HT.certificate_checks certificate_capacity steps)

ghost fn finish
  (d:DS.top_driver) (#received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small fuel capacity certificate_capacity:nat) (transport:bool) (last:DS.driver_workflow_status)
  (#old_transport:bool) (#old_continuing:bool)
  requires HC.io_journal d received before after history final_history 'buffered 'buffered_len
      small old_transport old_continuing steps **
    pure (small <= 2*fuel /\ transport == old_transport /\
      (last == DS.DriverWorkflowOk ==> old_continuing) /\
      replay_status fuel after steps == Some last /\ HT.output_capacity capacity steps /\
      HT.certificate_checks certificate_capacity steps)
  ensures current d received before after history final_history 'buffered 'buffered_len fuel capacity certificate_capacity transport last
{
  unfold (HC.io_journal d received before after history final_history 'buffered 'buffered_len
    small old_transport old_continuing steps);
  with model committed. _;
  rewrite (Interrupted.settled_indexed (not old_transport) (DS.driver_as_buffered d.top_driver_core)
    after 'buffered 'buffered_len model (HT.received received steps) committed
    (HT.sent before.cs_wire_log.raw_sent steps))
    as (Interrupted.settled_indexed (not transport) (DS.driver_as_buffered d.top_driver_core)
      after 'buffered 'buffered_len model (HT.received received steps) committed
      (HT.sent before.cs_wire_log.raw_sent steps));
  fold (HC.io_journal d received before after history final_history 'buffered 'buffered_len
    (2*fuel) transport (last = DS.DriverWorkflowOk) steps);
  introduce exists* (events:list HT.step).
    HC.io_journal d received before after history final_history 'buffered 'buffered_len
      (2*fuel) transport (last = DS.DriverWorkflowOk) events **
    pure (replay_status fuel after events == Some last /\ HT.output_capacity capacity events /\
      HT.certificate_checks certificate_capacity events)
    with steps;
  fold (current d received before after history final_history 'buffered 'buffered_len fuel capacity certificate_capacity transport last)
}

ghost fn empty
  (d:DS.top_driver) (#received:B.bytes) (#st:CS.connection_state) (#history:RT.trace)
  (fuel capacity certificate_capacity:nat) (transport:bool) (last:DS.driver_workflow_status)
  requires BN.received_indexed (DS.top_driver_as_buffered d) st 'buffered 'buffered_len received **
    pure (not transport /\ replay_status fuel st [] == Some last)
  ensures current d received st st history history 'buffered 'buffered_len fuel capacity certificate_capacity transport last
{
  HC.io_empty d #received #st #history 0 (last = DS.DriverWorkflowOk);
  let steps = HC.io_name d #received #st #st #history #history 0 false (last = DS.DriverWorkflowOk);
  assert (pure (Ghost.reveal steps == []));
  finish d #received #(Ghost.reveal steps) #st #st #history #history
    0 fuel capacity certificate_capacity false last;
  rewrite (current d received st st history history 'buffered 'buffered_len fuel capacity certificate_capacity false last)
    as (current d received st st history history 'buffered 'buffered_len fuel capacity certificate_capacity transport last)
}

#push-options "--fuel 0 --ifuel 0"
ghost fn prepend
  (d:DS.top_driver) (#received:B.bytes) (#left:list HT.step)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#midway:RT.trace) (#final_history:RT.trace)
  (fuel:pos) (next capacity certificate_capacity:nat) (transport:bool) (last:DS.driver_workflow_status)
  requires current d (HT.received received left) middle after midway final_history
      'buffered 'buffered_len next capacity certificate_capacity transport last **
    pure (next == fuel-1 /\ O.execution before middle history midway 2 false true left /\
      HT.reads_from received left /\
      HT.output_capacity capacity left /\
      HT.certificate_checks certificate_capacity left /\
      (forall tail. replay_status fuel after (L.append left tail) == replay_status (fuel-1) after tail))
  ensures current d received before after history final_history 'buffered 'buffered_len fuel capacity certificate_capacity transport last
{
  unfold (current d (HT.received received left) middle after midway final_history
    'buffered 'buffered_len next capacity certificate_capacity transport last);
  with right. _;
  HT.capacity_append capacity left right;
  HT.certificate_checks_append certificate_capacity left right;
  HC.io_join_named d #received #left #right #before #middle #after #history #midway #final_history
    2 (2*next) (2*fuel) transport (last = DS.DriverWorkflowOk);
  finish d #received #(L.append left right) #before #after #history #final_history
    (2*fuel) fuel capacity certificate_capacity transport last
}
#pop-options

ghost fn forget
  (d:DS.top_driver) (#received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (fuel capacity certificate_capacity:nat) (transport:bool) (last:DS.driver_workflow_status)
  requires current d received before after history final_history 'buffered 'buffered_len fuel capacity certificate_capacity transport last
  ensures HC.io_outputs d received before after history final_history 'buffered 'buffered_len
    (2*fuel) transport (last = DS.DriverWorkflowOk)
{
  unfold (current d received before after history final_history 'buffered 'buffered_len fuel capacity certificate_capacity transport last);
  with steps. _;
  HC.io_hide d #received #steps #before #after #history #final_history
    (2*fuel) transport (last = DS.DriverWorkflowOk)
}
