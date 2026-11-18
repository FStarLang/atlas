module Atlas.KeySchedule.PeerPublicClientHello

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Impl.Client.HandshakeTrace
module CW = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module Connect = TLS13.Impl.Client.Driver.Connect
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Accept = TLS13.Impl.Server.Driver.BufferedAccept
module RT = TLS13.Crypto.RandomTrace
module Client = Atlas.KeySchedule.ClientInitialPrefix
module Server = Atlas.KeySchedule.ServerInitialPrefix
module Initial = Atlas.KeySchedule.PeerInitialPrefix
module Stop = Atlas.KeySchedule.PeerClientHelloStop
module Startup = Atlas.KeySchedule.ClientStartup
module Receive = Atlas.KeySchedule.ServerClientHello
module History = Common.TCP.History
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type execution = {
  client_config: (config:CS.connection_config{config.config_role == CS.ClientEndpoint});
  server_config: (config:CS.connection_config{config.config_role == CS.ServerEndpoint});
  client_after: CS.connection_state;
  history: RT.trace;
  final_history: RT.trace;
  client_steps: list CH.step;
  client_fuel: nat;
  client_status: DS.driver_workflow_status;
  client_last: option DS.driver_workflow_status;
  server_after: CS.connection_state;
  server_steps: list HT.step;
  server_draws: RT.trace;
  server_fuel: nat;
  server_status: Accept.accept_status;
  server_last: option Workflow.handshake_status;
}

let valid (identity secret:B.bytes) (r:execution) : GTot prop =
  CH.follows (CS.initial r.client_config) r.client_after r.history r.final_history r.client_steps /\
  CH.reads_from B.empty r.client_steps /\
  Connect.completion (CS.initial r.client_config) r.client_after r.history r.final_history
    r.client_fuel r.client_status r.client_last r.client_steps /\
  Accept.execution (CS.initial r.server_config) r.server_after identity secret
    r.server_fuel r.server_status r.server_last r.server_steps r.server_draws /\
  HT.reads_from B.empty r.server_steps

let causal (r:execution) : GTot prop =
  History.bytes_exact_prefix (HT.received B.empty r.server_steps) (CH.sent B.empty r.client_steps) /\
  History.bytes_exact_prefix (CH.received B.empty r.client_steps) (HT.sent B.empty r.server_steps) /\
  (match r.client_steps, r.server_steps with
   | _::_::send::_, _::_::receive::_ ->
     History.bytes_exact_prefix (Receive.received receive)
       (CH.step_sent send.CH.before.cs_wire_log.raw_sent send.CH.action)
   | _, _ -> True)

noeq type outcome =
  | NoClientHello
  | EarlyServer: draws:RT.trace -> outcome
  | ReceiveStopped: draws:RT.trace -> start:CS.handshake_start -> outcome
  | ClientHelloAccepted: draws:RT.trace -> outcome

let empty_server (r:execution) : prop =
  r.server_draws == [] /\ HT.sent B.empty r.server_steps == B.empty /\
  (match r.server_last with
   | None -> r.server_steps == [] /\ r.server_after == CS.initial r.server_config /\
       (r.server_status == Accept.BufferedAcceptListenFailed \/ r.server_status == Accept.BufferedAcceptTransportFailed)
   | Some inner -> inner == Workflow.HandshakeExhausted /\ r.server_status == Accept.BufferedAcceptExhausted /\
       (if r.server_fuel = 0 then r.server_steps == [] /\ r.server_after == CS.initial r.server_config
        else r.server_after == CM.started_server_state (CS.initial r.server_config)))

let unanswered (r:execution) (send:CH.step) (tail:list CH.step) (draws:RT.trace) : prop =
  Startup.selected (CS.initial r.client_config) send.before draws /\
  send.history == L.append r.history draws /\ r.final_history == send.history /\ r.client_after == send.after /\
  (if CH.write_complete send.action then
     r.client_last == Some DS.DriverWorkflowExhausted /\ r.client_status == DS.DriverWorkflowExhausted
   else tail == [] /\ r.client_last == Some DS.DriverWorkflowStepFailed /\ r.client_status == DS.DriverWorkflowStepFailed)

let receipt (identity secret:B.bytes) (r:execution) (result:outcome) : GTot prop =
  match result with
  | NoClientHello ->
    Client.no_client_hello r.client_steps /\ CH.sent B.empty r.client_steps == B.empty /\ empty_server r /\
    (match r.client_last with
     | None -> r.client_steps == [] /\ r.client_after == CS.initial r.client_config /\ r.final_history == r.history /\
         r.client_status == DS.DriverWorkflowStepFailed
     | Some inner -> Client.receipt 20000 (CS.initial r.client_config) r.client_after r.history r.final_history
         r.client_steps r.client_fuel inner)
  | EarlyServer draws ->
    2 <= r.client_fuel /\ Client.client_hello_shape r.client_steps /\
    (r.server_last == None \/ r.server_fuel <= 1) /\ empty_server r /\ HT.received B.empty r.server_steps == B.empty /\
    (match r.client_steps with
     | _::_::send::tail -> unanswered r send tail draws
     | _ -> False)
  | ReceiveStopped draws start ->
    2 <= r.client_fuel /\ 2 <= r.server_fuel /\ Client.client_hello_shape r.client_steps /\
    Server.receive_shape r.server_steps /\
    (match r.client_steps, r.server_steps, r.server_last with
     | _::_::send::tail, _::_::receive::_, Some inner ->
       unanswered r send tail draws /\
       send.CH.before.cs_model.model_handshake.hs_start == Some start /\ CM.valid_start start /\
       r.server_draws == [] /\ r.server_after == CM.started_server_state (CS.initial r.server_config) /\
       (inner == Workflow.HandshakeExhausted \/ inner == Workflow.HandshakeStepFailed) /\
       (match receive.HT.action with
        | HT.Network _ _ _ _ result -> not (BS.DriveYield? result.BN.completed_drive_outcome)
        | _ -> False) /\
       Server.receipt (CM.client_hello_of_start start) identity secret
         (CS.initial r.server_config) r.server_after r.server_steps r.server_fuel inner
     | _, _, _ -> False)
  | ClientHelloAccepted draws ->
    2 <= r.client_fuel /\ 2 <= r.server_fuel /\ Client.client_hello_shape r.client_steps /\
    Server.receive_shape r.server_steps /\
    (match r.client_steps, r.server_steps, r.client_last, r.server_last with
     | _::_::send::drained::client_tail, _::_::receive::server_tail, Some client_last, Some server_last ->
       CH.Drained? drained.CH.action /\ Startup.selected (CS.initial r.client_config) send.CH.before draws /\
       send.CH.history == L.append r.history draws /\ send.CH.final_history == send.CH.history /\
       CH.valid send /\ CH.output_capacity 20000 [send] /\ CH.write_complete send.CH.action /\
       receive.HT.before == CM.started_server_state (CS.initial r.server_config) /\
       HT.valid identity secret receive /\ HT.step_draws receive.HT.action == [] /\
       (match receive.HT.action with
        | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
        | _ -> False) /\
       send.CH.after.cs_wire_log.raw_received == B.empty /\ receive.HT.after.cs_wire_log.raw_sent == B.empty /\
       receive.HT.after.cs_model.model_config == r.server_config /\
       CH.follows send.CH.after r.client_after send.CH.final_history r.final_history client_tail /\
       CH.reads_from B.empty client_tail /\ CH.output_capacity 20000 client_tail /\
       (if r.client_fuel >= 2 then CW.replay_status (r.client_fuel-2) r.client_after client_tail == Some client_last else False) /\
       HT.follows identity secret receive.HT.after r.server_after server_tail /\ HT.ordered server_tail /\
       HT.reads_from (Receive.received receive) server_tail /\
       (if r.server_fuel >= 2 then Workflow.replay_status (r.server_fuel-2) r.server_after server_tail == Some server_last else False) /\
       r.server_draws == HT.draws server_tail /\
       HT.sent B.empty r.server_steps == HT.sent B.empty server_tail /\
       CH.received B.empty r.client_steps == CH.received B.empty client_tail /\
       HT.received B.empty r.server_steps == HT.received (Receive.received receive) server_tail
     | _, _, _, _ -> False)

let classify (identity secret:B.bytes) (r:execution)
  : Ghost outcome
      (requires valid identity secret r /\ causal r)
      (ensures (receipt identity secret r))
  =
  if Client.no_client_hello r.client_steps then (
    Stop.public_no_hello r.client_config r.server_config identity secret
      r.client_after r.history r.final_history r.client_steps r.client_fuel r.client_status r.client_last
      r.server_after r.server_steps r.server_draws r.server_fuel r.server_status r.server_last;
    NoClientHello
  ) else (
    Client.public_hello_shape r.client_config r.client_after r.history r.final_history
      r.client_steps r.client_fuel r.client_status r.client_last;
    let client_last = Some?.v r.client_last in
    match r.client_steps with
    | client_start::client_started::send::client_tail ->
      if None? r.server_last || r.server_fuel <= 1 then (
        let draws = Stop.public_early_server r.client_config r.server_config identity secret
          client_start client_started send client_tail r.client_after r.history r.final_history
          r.client_fuel r.client_status client_last r.server_after r.server_steps r.server_draws
          r.server_fuel r.server_status r.server_last in
        EarlyServer draws
      ) else (
        let server_last = Some?.v r.server_last in
        Server.public_receive_shape r.server_config identity secret r.server_after r.server_steps r.server_draws
          r.server_fuel r.server_status r.server_last;
        match r.server_steps with
        | server_start::probe::receive::server_tail ->
          (match receive.action with
           | HT.Network _ _ _ _ result ->
             if BS.DriveYield? result.BN.completed_drive_outcome then (
               Initial.public_accepted_drain r.client_config r.server_config identity secret
                 client_start client_started send client_tail r.client_after r.history r.final_history
                 r.client_fuel r.client_status client_last server_start probe receive server_tail
                 r.server_after r.server_draws r.server_fuel r.server_status server_last;
               match client_tail with
               | client_sent::tail ->
                 let draws = Initial.public_accepted r.client_config r.server_config identity secret
                   client_start client_started send client_sent tail r.client_after r.history r.final_history
                   r.client_fuel r.client_status client_last server_start probe receive server_tail
                   r.server_after r.server_draws r.server_fuel r.server_status server_last in
                 ClientHelloAccepted draws
               | [] -> false_elim ()
             ) else (
               Initial.server_silent_frame B.empty server_start (probe::receive::server_tail);
               Initial.server_silent_frame B.empty probe (receive::server_tail);
               Initial.stopped_receive_tail receive server_tail;
               Initial.server_network_frame B.empty receive server_tail;
               let draws,start = Stop.public_stopped r.client_config r.server_config identity secret
                 client_start client_started send client_tail r.client_after r.history r.final_history
                 r.client_fuel r.client_status client_last server_start probe receive server_tail
                 r.server_after r.server_draws r.server_fuel r.server_status server_last in
               ReceiveStopped draws start
             )
           | _ -> false_elim ())
        | _ -> false_elim ()
      )
    | _ -> false_elim ()
  )
