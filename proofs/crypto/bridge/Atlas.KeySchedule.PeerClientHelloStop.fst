module Atlas.KeySchedule.PeerClientHelloStop

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module Connect = TLS13.Impl.Client.Driver.Connect
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Accept = TLS13.Impl.Server.Driver.BufferedAccept
module RT = TLS13.Crypto.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartup
module Client = Atlas.KeySchedule.ClientInitialPrefix
module Hello = Atlas.KeySchedule.ClientHelloPrefix
module Production = Atlas.KeySchedule.ClientHelloProduction
module Server = Atlas.KeySchedule.ServerInitialPrefix
module ReadPrefix = Atlas.KeySchedule.ServerClientHelloPrefix
module Frames = Atlas.KeySchedule.PeerInitialPrefix
module Clear = Atlas.KeySchedule.CleartextWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module History = Common.TCP.History
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Seq = FStar.Seq
module SZ = FStar.SizeT
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let stopped_draws (draws:RT.trace) (start probe receive:HT.step) (rest:list HT.step)
  : Lemma
      (requires draws == HT.draws (start::probe::receive::rest) /\
        start.action == HT.StartServer /\ probe.action == HT.Local BL.LocalNotReady [] /\
        HT.Network? receive.action /\ rest == [])
      (ensures draws == [])
  =
  assert (HT.draws (receive::rest) == []);
  assert (HT.draws (probe::receive::rest) == [])

private let stopped_receive (hello:TLS13.Wire.Generated.ClientHello.clientHello) (identity secret:B.bytes)
  (before after:CS.connection_state) (probe receive:HT.step) (rest:list HT.step)
  (fuel:pos) (last:Workflow.handshake_status)
  : Lemma
      (requires ReadPrefix.receipt hello identity secret before after (probe::receive::rest) fuel last /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> not (BS.DriveYield? result.BN.completed_drive_outcome)
         | _ -> False))
      (ensures rest == [] /\ after == before /\
        (last == Workflow.HandshakeExhausted \/ last == Workflow.HandshakeStepFailed))
  =
  match receive.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveExhausted | BS.DriveReject _ _ _ -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let public_stopped
  (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (client_after:CS.connection_state) (history final_history:RT.trace)
  (client_fuel:nat{2 <= client_fuel}) (client_status client_last:DS.driver_workflow_status)
  (server_start probe receive:HT.step) (server_tail:list HT.step)
  (server_after:CS.connection_state) (server_draws:RT.trace)
  (server_fuel:nat{2 <= server_fuel}) (server_status:Accept.accept_status)
  (server_last:Workflow.handshake_status)
  : Ghost (RT.trace & CS.handshake_start)
      (requires
        CH.follows (CS.initial client_config) client_after history final_history
          (client_start::client_started::send::client_tail) /\
        CH.reads_from B.empty (client_start::client_started::send::client_tail) /\
        Connect.completion (CS.initial client_config) client_after history final_history
          client_fuel client_status (Some client_last) (client_start::client_started::send::client_tail) /\
        (match client_start.action, send.action with
         | CH.Local first _ _, CH.Local hello _ _ ->
           first.ready_local_resp.status == CT.StepOk /\ hello.ready_local_resp.status == CT.StepOk
         | _, _ -> False) /\
        Accept.execution (CS.initial server_config) server_after identity secret
          server_fuel server_status (Some server_last)
          (server_start::probe::receive::server_tail) server_draws /\
        HT.reads_from B.empty (server_start::probe::receive::server_tail) /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> not (BS.DriveYield? result.BN.completed_drive_outcome)
         | _ -> False) /\
        History.bytes_exact_prefix (HT.received B.empty (server_start::probe::receive::server_tail))
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action) /\
        History.bytes_exact_prefix (CH.received B.empty (client_start::client_started::send::client_tail))
          (HT.sent B.empty (server_start::probe::receive::server_tail)))
      (ensures (fun (draws,start) ->
        Startup.selected (CS.initial client_config) send.before draws /\
        send.before.cs_model.model_handshake.hs_start == Some start /\ CM.valid_start start /\
        send.history == L.append history draws /\ final_history == send.history /\
        client_after == send.after /\ server_draws == [] /\
        server_after == CM.started_server_state (CS.initial server_config) /\
        (server_last == Workflow.HandshakeExhausted \/ server_last == Workflow.HandshakeStepFailed) /\
        Server.receipt (CM.client_hello_of_start start) identity secret
          (CS.initial server_config) server_after (server_start::probe::receive::server_tail) server_fuel server_last /\
        (if CH.write_complete send.action then
           client_last == DS.DriverWorkflowExhausted /\ client_status == DS.DriverWorkflowExhausted
         else client_tail == [] /\ client_last == DS.DriverWorkflowStepFailed /\ client_status == DS.DriverWorkflowStepFailed)))
  =
  let remaining : pos = client_fuel-1 in
  let server_remaining : pos = server_fuel-1 in
  assert (server_draws == HT.draws (server_start::probe::receive::server_tail));
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  Frames.client_capacity 20000 client_start (client_started::send::client_tail);
  Frames.client_capacity 20000 client_started (send::client_tail);
  Frames.client_capacity 20000 send client_tail;
  Client.public_initial client_config client_after history final_history
    (client_start::client_started::send::client_tail) client_fuel client_status (Some client_last);
  let draws = ID.indefinite_description_ghost RT.trace
    (Startup.outcome (CS.initial client_config) client_after history final_history
      client_start (client_started::send::client_tail) client_fuel client_last) in
  assert (Startup.selected (CS.initial client_config) send.before draws);
  assert (Hello.receipt 20000 send.before client_after send.history final_history
    (send::client_tail) remaining client_last);
  Startup.selected_frame (CS.initial client_config) send.before draws;
  Client.initial client_config;
  Client.selected_pending (CS.initial client_config) send.before draws 20000;
  Production.actual send 20000;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  let hello = CM.client_hello_of_start start in
  let packet = Clear.packet (M.ClientHello hello) in
  Production.state send.before send.after start;
  assert (send.after.cs_wire_log.raw_received == B.empty);
  W.lemma_serialize_tls_message_handshake (M.ClientHello hello);
  assert (Production.packet start == packet);
  assert (send.before.cs_wire_log.raw_sent == B.empty /\
    (CM.started_server_state (CS.initial server_config)).cs_wire_log.raw_received == B.empty);
  Seq.lemma_eq_intro (B.append B.empty packet) packet;
  Seq.lemma_eq_elim (B.append B.empty packet) packet;
  Seq.lemma_eq_intro (B.append packet B.empty) packet;
  Seq.lemma_eq_elim (B.append packet B.empty) packet;
  Transport.prefix_transitive (HT.received B.empty (server_start::probe::receive::server_tail))
    (CH.step_sent send.before.cs_wire_log.raw_sent send.action) packet;
  Server.extract hello identity secret (CS.initial server_config) server_after
    (server_start::probe::receive::server_tail) B.empty server_fuel server_last B.empty;
  stopped_receive hello identity secret server_start.after server_after probe receive server_tail
    server_remaining server_last;
  Frames.server_silent_frame B.empty server_start (probe::receive::server_tail);
  Frames.server_silent_frame B.empty probe (receive::server_tail);
  Frames.server_network_frame B.empty receive server_tail;
  stopped_draws server_draws server_start probe receive server_tail;
  assert (HT.sent B.empty (server_start::probe::receive::server_tail) == B.empty);
  Frames.client_read_frame B.empty client_start (client_started::send::client_tail);
  Frames.client_read_frame B.empty client_started (send::client_tail);
  Hello.unanswered 20000 send.before client_after send.history final_history send client_tail B.empty remaining client_last;
  draws,start

let public_no_hello
  (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes)
  (client_after:CS.connection_state) (history final_history:RT.trace) (client_steps:list CH.step)
  (client_fuel:nat) (client_status:DS.driver_workflow_status) (client_last:option DS.driver_workflow_status)
  (server_after:CS.connection_state) (server_steps:list HT.step) (server_draws:RT.trace)
  (server_fuel:nat) (server_status:Accept.accept_status) (server_last:option Workflow.handshake_status)
  : Lemma
      (requires
        CH.follows (CS.initial client_config) client_after history final_history client_steps /\
        Connect.completion (CS.initial client_config) client_after history final_history
          client_fuel client_status client_last client_steps /\ Client.no_client_hello client_steps /\
        Accept.execution (CS.initial server_config) server_after identity secret
          server_fuel server_status server_last server_steps server_draws /\
        HT.reads_from B.empty server_steps /\
        History.bytes_exact_prefix (HT.received B.empty server_steps) (CH.sent B.empty client_steps))
      (ensures
        CH.sent B.empty client_steps == B.empty /\ HT.sent B.empty server_steps == B.empty /\ server_draws == [] /\
        (match client_last with
         | None -> client_steps == [] /\ client_after == CS.initial client_config /\ final_history == history /\
             client_status == DS.DriverWorkflowStepFailed
         | Some inner ->
           Client.receipt 20000 (CS.initial client_config) client_after history final_history client_steps client_fuel inner) /\
        (match server_last with
         | None -> server_steps == [] /\ server_after == CS.initial server_config /\
             (server_status == Accept.BufferedAcceptListenFailed \/ server_status == Accept.BufferedAcceptTransportFailed)
         | Some inner -> inner == Workflow.HandshakeExhausted /\ server_status == Accept.BufferedAcceptExhausted /\
             (if server_fuel = 0 then server_steps == [] /\ server_after == CS.initial server_config
              else server_after == CM.started_server_state (CS.initial server_config))))
  =
  Client.public_no_hello client_config client_after history final_history client_steps client_fuel client_status client_last;
  Server.public_empty server_config identity secret server_after server_steps server_draws server_fuel server_status server_last

let public_early_server
  (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (client_after:CS.connection_state) (history final_history:RT.trace)
  (client_fuel:nat{2 <= client_fuel}) (client_status client_last:DS.driver_workflow_status)
  (server_after:CS.connection_state) (server_steps:list HT.step) (server_draws:RT.trace)
  (server_fuel:nat) (server_status:Accept.accept_status) (server_last:option Workflow.handshake_status)
  : Ghost RT.trace
      (requires
        CH.follows (CS.initial client_config) client_after history final_history
          (client_start::client_started::send::client_tail) /\
        CH.reads_from B.empty (client_start::client_started::send::client_tail) /\
        Connect.completion (CS.initial client_config) client_after history final_history
          client_fuel client_status (Some client_last) (client_start::client_started::send::client_tail) /\
        (match client_start.action, send.action with
         | CH.Local first _ _, CH.Local hello _ _ ->
           first.ready_local_resp.status == CT.StepOk /\ hello.ready_local_resp.status == CT.StepOk
         | _, _ -> False) /\
        Accept.execution (CS.initial server_config) server_after identity secret
          server_fuel server_status server_last server_steps server_draws /\
        (server_last == None \/ server_fuel <= 1) /\
        History.bytes_exact_prefix (CH.received B.empty (client_start::client_started::send::client_tail))
          (HT.sent B.empty server_steps))
      (ensures (fun draws ->
        Startup.selected (CS.initial client_config) send.before draws /\
        send.history == L.append history draws /\ final_history == send.history /\ client_after == send.after /\
        (if CH.write_complete send.action then
           client_last == DS.DriverWorkflowExhausted /\ client_status == DS.DriverWorkflowExhausted
         else client_tail == [] /\ client_last == DS.DriverWorkflowStepFailed /\ client_status == DS.DriverWorkflowStepFailed) /\
        server_draws == [] /\ HT.sent B.empty server_steps == B.empty /\ HT.received B.empty server_steps == B.empty /\
        (match server_last with
         | None -> server_steps == [] /\ server_after == CS.initial server_config /\
             (server_status == Accept.BufferedAcceptListenFailed \/ server_status == Accept.BufferedAcceptTransportFailed)
         | Some inner -> inner == Workflow.HandshakeExhausted /\ server_status == Accept.BufferedAcceptExhausted /\
             (if server_fuel = 0 then server_steps == [] /\ server_after == CS.initial server_config
              else server_after == CM.started_server_state (CS.initial server_config)))))
  =
  let remaining : pos = client_fuel-1 in
  Server.public_early server_config identity secret server_after server_steps server_draws server_fuel server_status server_last;
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  Frames.client_capacity 20000 client_start (client_started::send::client_tail);
  Frames.client_capacity 20000 client_started (send::client_tail);
  Client.public_initial client_config client_after history final_history
    (client_start::client_started::send::client_tail) client_fuel client_status (Some client_last);
  let draws = ID.indefinite_description_ghost RT.trace
    (Startup.outcome (CS.initial client_config) client_after history final_history
      client_start (client_started::send::client_tail) client_fuel client_last) in
  assert (Startup.selected (CS.initial client_config) send.before draws);
  Client.initial client_config;
  Client.selected_pending (CS.initial client_config) send.before draws 20000;
  Startup.selected_frame (CS.initial client_config) send.before draws;
  assert (send.before.cs_wire_log.raw_received == B.empty);
  Frames.client_read_frame B.empty client_start (client_started::send::client_tail);
  Frames.client_read_frame B.empty client_started (send::client_tail);
  Hello.unanswered 20000 send.before client_after send.history final_history send client_tail B.empty remaining client_last;
  draws
