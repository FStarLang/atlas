module Atlas.KeySchedule.ClientHelloPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module Production = Atlas.KeySchedule.ClientHelloProduction
module Receive = Atlas.KeySchedule.ClientServerHelloPrefix
module Flight = Atlas.KeySchedule.ClientFlight
module Startup = Atlas.KeySchedule.ClientStartup
module History = Common.TCP.History

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (st:CS.connection_state) (capacity:nat) : prop =
  Client.local_action_enabled st capacity 0 CT.LocalSendClientHello /\
  CS.protected_handshake_buffer_empty st.cs_model /\
  st.cs_model.model_handshake.hs_keys.ks_handshake_secret == None /\
  st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
  st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None

let stopped (first:HT.step) (rest:list HT.step) (after:CS.connection_state)
  (history final_history:RT.trace) (last:DS.driver_workflow_status) : prop =
  rest == [] /\ after == first.after /\ final_history == history /\ last == DS.DriverWorkflowStepFailed

let receipt (capacity:nat) (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted
  else match steps with
  | first::rest ->
    HT.valid first /\ first.before == before /\ first.history == history /\ first.final_history == history /\
    (match first.action with
     | HT.Local result _ _ ->
       result.ready_local_processed /\ result.ready_local_action.next_local_kind == CT.LocalSendClientHello /\
       (result.ready_local_resp.status == CT.StepOk <==> CLH.client_hello_ready before capacity) /\
       (if result.ready_local_resp.status = CT.StepOk then
          (match before.cs_model.model_handshake.hs_start with
           | Some start ->
             CM.valid_start start /\
             first.after == CM.sent_client_hello_state before (CM.client_hello_of_start start) (Production.packet start) /\
             Receive.pending first.after /\
             History.bytes_exact_prefix (HT.step_sent before.cs_wire_log.raw_sent first.action)
               (B.append before.cs_wire_log.raw_sent (Production.packet start))
           | None -> False) /\
          (if HT.write_complete first.action then
             match rest with
             | drained::tail ->
               HT.valid drained /\ HT.Drained? drained.action /\ drained.before == first.after /\
               drained.after == first.after /\ drained.history == history /\ drained.final_history == history /\
               HT.follows first.after after history final_history tail /\
               (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False)
             | [] -> False
           else stopped first rest after history final_history last)
        else
          result.ready_local_resp.status == CT.IllegalTransition /\
          first.after == CM.local_fail_state before CM.tls_unexpected_message_error /\
          HT.write_complete first.action /\
          HT.step_sent before.cs_wire_log.raw_sent first.action == before.cs_wire_log.raw_sent /\
          stopped first rest after history final_history last)
     | _ -> False)
  | [] -> False

let extract (capacity:nat) (before:CS.connection_state{pending before capacity})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history steps /\ HT.output_capacity capacity steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures receipt capacity before after history final_history steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | first::rest ->
    let remaining : nat = fuel-1 in
    let positive_fuel : pos = fuel in
    assert (HT.Local? first.action);
    assert (HT.follows first.after after first.final_history final_history rest);
    Production.actual first capacity;
    (match first.action with
     | HT.Local result _ _ ->
       if result.ready_local_resp.status = CT.StepOk then (
         let start = Some?.v before.cs_model.model_handshake.hs_start in
         Production.state before first.after start;
         if HT.write_complete first.action then (
           Startup.successful_round positive_fuel after first rest last;
           match rest with
           | drained::tail ->
             assert (HT.Drained? drained.action);
             Flight.empty_drain drained.before drained.after;
             assert (HT.follows first.after after history final_history tail);
             assert (Workflow.replay_status remaining after tail == Some last)
           | [] -> false_elim ()
         ) else (
           assert (rest == []);
           assert (after == first.after /\ final_history == history)
         )
       ) else (
         assert (rest == []);
         assert (after == first.after /\ final_history == history)
       )
     | _ -> false_elim ())
  | [] -> false_elim ()

let unanswered (capacity:nat) (before:CS.connection_state{pending before capacity})
  (after:CS.connection_state) (history final_history:RT.trace)
  (send:HT.step) (rest:list HT.step) (received:B.bytes) (fuel:pos) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history (send::rest) /\
        HT.reads_from received (send::rest) /\ HT.output_capacity capacity (send::rest) /\
        Workflow.replay_status fuel after (send::rest) == Some last /\
        (match send.action with
         | HT.Local result _ _ -> result.ready_local_resp.status == CT.StepOk
         | _ -> False) /\
        History.bytes_exact_prefix (HT.received received (send::rest)) before.cs_wire_log.raw_received)
      (ensures after == send.after /\ final_history == history /\ send.final_history == history /\
        (if HT.write_complete send.action then last == DS.DriverWorkflowExhausted
         else rest == [] /\ last == DS.DriverWorkflowStepFailed))
  =
  let remaining : nat = fuel-1 in
  extract capacity before after history final_history (send::rest) fuel last;
  let start = Some?.v before.cs_model.model_handshake.hs_start in
  Production.state before send.after start;
  if HT.write_complete send.action then
    match rest with
    | drained::tail ->
      assert (HT.received received (drained::tail) == HT.received received tail);
      assert (HT.follows send.after after history final_history tail /\ HT.reads_from received tail);
      Receive.empty_stream send.after after history final_history received tail remaining last
    | [] -> false_elim ()
  else assert (rest == [])
