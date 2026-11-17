module Atlas.KeySchedule.ClientFinished

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLS = TLS13.Impl.ConnectionState.LocalSend
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module HL = TLS13.Impl.Handle.Local
module AT = TLS13.Impl.Client.ActionTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DR = TLS13.Impl.Client.DrainReplay
module RT = TLS13.Crypto.RandomTrace
module M = TLS13.Messages
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module G = TLS13.Wire.Generated.Finished
module R = TLS13.Record.Spec
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let selected (step:HT.step) : prop =
  match step.action with
  | HT.Local result _ _ -> result.ready_local_action.next_local_kind == CT.LocalSendClientFinished
  | _ -> False

let readiness (before:CS.connection_state) (network_len:nat)
  : Lemma
      (C.local_action_enabled before network_len 0 CT.LocalSendClientFinished <==>
        CLS.client_finished_ready before network_len)
  = ()

let executed (step:HT.step)
  : Lemma
      (requires HT.valid step /\ selected step)
      (ensures step.final_history == step.history /\ HT.continuing step.action /\
        (match step.action with
         | HT.Local result network _ ->
           result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk /\
           result.ready_local_resp.network_out_len == 58sz /\ result.ready_local_resp.app_out_len == 0sz /\
           CLS.client_finished_ready step.before (B.length network) /\
           (HT.write_complete step.action <==> result.ready_local_written == 58sz) /\
           SZ.v result.ready_local_written <= 58
         | _ -> False))
  =
  match step.action with
  | HT.Local result network _ ->
    assert (result.ready_local_action.next_local_ready);
    assert (result.ready_local_processed);
    readiness step.before (B.length network);
    assert (HL.local_execution_result step.before step.after CT.LocalSendClientFinished
      result.ready_local_resp (B.length network))
  | _ -> false_elim ()

let recorded (step:HT.step{HT.valid step /\ selected step})
  : GTot (pair:(G.finished & B.bytes){
      step.after == CM.sent_client_finished_state step.before (fst pair) (snd pair) /\
      CM.can_send_client_finished step.before (fst pair) (snd pair)})
  =
  executed step;
  let fin = ID.indefinite_description_ghost G.finished
    (fun fin -> exists raw.
      step.after == CM.sent_client_finished_state step.before fin raw /\
      CM.can_send_client_finished step.before fin raw) in
  let raw = ID.indefinite_description_ghost B.bytes
    (fun raw -> step.after == CM.sent_client_finished_state step.before fin raw /\
      CM.can_send_client_finished step.before fin raw) in
  fin, raw

let activated (before after:CS.connection_state) : prop =
  Workflow.application_ready after /\
  after.cs_model.model_config == before.cs_model.model_config /\
  after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
  after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
  (match before.cs_model.model_handshake.hs_keys.ks_client_application_traffic with
   | None -> False
   | Some material ->
     after.cs_model.model_record.record_write == {
       R.epoch=R.Application; R.alg=material.traffic_alg; R.seq=0;
       R.key=Some material.traffic_key; R.static_iv=Some material.traffic_iv })

let activate_model (before:CS.connection_state) (network_len:nat) (fin:G.finished) (raw:B.bytes)
  : Lemma
      (requires CLS.client_finished_ready before network_len)
      (ensures activated before (CM.sent_client_finished_state before fin raw))
  =
  Workflow.application_ready_correct (CM.sent_client_finished_state before fin raw)

let activation (step:HT.step)
  : Lemma
      (requires HT.valid step /\ selected step)
      (ensures activated step.before step.after)
  =
  executed step;
  let fin, raw = recorded step in
  match step.action with
  | HT.Local _ network _ -> activate_model step.before (B.length network) fin raw
  | _ -> false_elim ()

let drain_stutters (before after:CS.connection_state)
  : Lemma
      (requires Workflow.application_ready before /\ DR.completed before after)
      (ensures before == after)
  =
  (match C.pending_prefix before with
   | None -> ()
   | Some (msg, _) -> (match msg with
     | M.Certificate _ -> ()
     | M.CertificateVerify _ -> ()
     | M.Finished _ -> ()
     | _ -> ()));
  assert (~(C.pending_dispatch_ready before));
  assert (~(DR.accepted before after))

let completed_tail (fuel:nat) (before after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.application_ready before /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures steps == [] /\ after == before /\ final_history == history /\
        last == (if fuel = 0 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk))
  =
  if fuel = 0 then () else
  match steps with
  | [] -> ()
  | _::_ -> ()

let workflow_step (step:HT.step)
  : Lemma
      (requires HT.valid step /\ selected step)
      (ensures Workflow.entry_active step.before /\ Workflow.application_ready step.after /\
        step.final_history == step.history /\
        (match step.action with
         | HT.Local result _ _ -> result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk
         | _ -> False))
  =
  executed step;
  activation step

let workflow (fuel:pos) (first:HT.step) (after:CS.connection_state)
  (final_history:RT.trace) (tail:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires selected first /\
        HT.follows first.before after first.history final_history (first::tail) /\
        Workflow.replay_status fuel after (first::tail) == Some last)
      (ensures after == first.after /\ final_history == first.history /\
        (if HT.write_complete first.action then
           (exists (drained:HT.step). tail == [drained] /\ HT.Drained? drained.action) /\
           last == (if fuel = 1 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)
         else tail == [] /\ last == DS.DriverWorkflowStepFailed))
  =
  workflow_step first;
  assert (HT.follows first.after after first.final_history final_history tail);
  if HT.write_complete first.action then
    (match tail with
     | [] -> ()
     | drained::rest ->
       assert (HT.Drained? drained.action);
       drain_stutters drained.before drained.after;
       Prefix.local_tail fuel after first drained rest;
       assert (HT.follows drained.after after drained.final_history final_history rest);
       completed_tail (fuel-1) drained.after after first.history final_history rest last)
  else ()
