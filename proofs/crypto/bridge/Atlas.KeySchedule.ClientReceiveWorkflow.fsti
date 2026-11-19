module Atlas.KeySchedule.ClientReceiveWorkflow

module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module BS = Common.BufferedStream
module SZ = FStar.SizeT
module Local = Atlas.KeySchedule.ClientAuthenticationLocal

let local_tail (fuel:pos) (after:CS.connection_state) (rest:list HT.step)
  (last:DS.driver_workflow_status) : GTot prop =
  match rest with
  | drained::tail ->
    HT.Drained? drained.action /\ Workflow.replay_status (fuel-1) after tail == Some last
  | [] -> False

let network_tail (fuel:pos) (after:CS.connection_state) (rest:list HT.step)
  (last:DS.driver_workflow_status) : GTot prop =
  match rest with
  | network::tail ->
    (match network.action with
     | HT.Network _ _ _ _ execution ->
       SZ.v (Ghost.reveal execution.completed_drive_read_fuel) == fuel /\
       (match execution.completed_drive_outcome with
        | BS.DriveYield _ _ _ _ -> Workflow.replay_status (fuel-1) after tail == Some last
        | BS.DriveReject _ _ _ -> tail == [] /\ last == DS.DriverWorkflowStepFailed
        | BS.DriveExhausted -> tail == [] /\ last == DS.DriverWorkflowExhausted
        | _ -> False)
     | _ -> False)
  | [] -> False

val head (fuel:pos) (after:CS.connection_state) (first:HT.step) (rest:list HT.step)
  (final_history:RT.trace) (last:DS.driver_workflow_status)
  : Lemma
      (requires Local.receiving first.before /\
        HT.follows first.before after first.history final_history (first::rest) /\
        Workflow.replay_status fuel after (first::rest) == Some last)
      (ensures HT.write_complete first.action /\
        (match first.action with
         | HT.Local action _ _ ->
           if action.ready_local_action.next_local_ready then
             if HT.continuing first.action then local_tail fuel after rest last
             else rest == [] /\ last == DS.DriverWorkflowStepFailed
           else not action.ready_local_processed /\ network_tail fuel after rest last
         | _ -> False))

val status (fuel:nat) (after:CS.connection_state) (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after steps == Some last)
      (ensures last == DS.DriverWorkflowOk \/ last == DS.DriverWorkflowStepFailed \/ last == DS.DriverWorkflowExhausted)
      (decreases steps)
