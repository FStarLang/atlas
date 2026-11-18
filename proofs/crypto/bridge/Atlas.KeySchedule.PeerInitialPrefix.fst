module Atlas.KeySchedule.PeerInitialPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module CW = TLS13.Impl.Client.HandshakeTrace.Workflow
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
module Server = Atlas.KeySchedule.ServerInitialPrefix
module Probe = Atlas.KeySchedule.ServerClientHelloPrefix
module Receive = Atlas.KeySchedule.ServerClientHello
module Pair = Atlas.KeySchedule.PeerClientHello
module History = Common.TCP.History
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let client_capacity (capacity:nat) (first:CH.step) (rest:list CH.step)
  : Lemma
      (requires CH.output_capacity capacity (first::rest))
      (ensures CH.output_capacity capacity [first] /\ CH.output_capacity capacity rest)
  = ()

let client_read_frame (initial:B.bytes) (first:CH.step) (rest:list CH.step)
  : Lemma
      (requires not (CH.Network? first.action))
      (ensures
        CH.received initial (first::rest) == CH.received initial rest /\
        (CH.reads_from initial (first::rest) <==> CH.reads_from initial rest))
  = match first.action with | CH.Local _ _ _ | CH.Drained -> () | _ -> false_elim ()

let server_silent_frame (initial:B.bytes) (first:HT.step) (rest:list HT.step)
  : Lemma
      (requires first.action == HT.StartServer \/ first.action == HT.Local BL.LocalNotReady [])
      (ensures
        HT.received initial (first::rest) == HT.received initial rest /\
        HT.sent initial (first::rest) == HT.sent initial rest /\
        (HT.reads_from initial (first::rest) <==> HT.reads_from initial rest) /\
        HT.draws (first::rest) == HT.draws rest /\
        (HT.ordered (first::rest) ==> HT.ordered rest))
  = match first.action with | HT.StartServer | HT.Local _ _ -> () | _ -> false_elim ()

let server_network_frame (initial:B.bytes) (first:HT.step) (rest:list HT.step)
  : Lemma
      (requires HT.Network? first.action /\ HT.reads_from initial (first::rest))
      (ensures
        HT.received initial (first::rest) == HT.received (Receive.received first) rest /\
        HT.sent initial (first::rest) == HT.sent initial rest /\
        HT.reads_from (Receive.received first) rest /\
        HT.draws (first::rest) == HT.draws rest /\
        (HT.ordered (first::rest) ==> HT.ordered rest))
  = match first.action with | HT.Network _ _ _ _ _ -> () | _ -> false_elim ()

private let server_round (after:CS.connection_state) (probe receive:HT.step)
  (rest:list HT.step) (fuel:pos) (last:Workflow.handshake_status)
  : Lemma
      (requires probe.action == HT.Local BL.LocalNotReady [] /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
         | _ -> False) /\
        Workflow.replay_status fuel after (probe::receive::rest) == Some last)
      (ensures Workflow.replay_status (fuel-1) after rest == Some last)
  =
  match receive.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with | BS.DriveYield _ _ _ _ -> () | _ -> false_elim ())
  | _ -> false_elim ()

let public_accepted
  (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes)
  (client_start client_started send client_sent:CH.step) (client_tail:list CH.step)
  (client_after:CS.connection_state) (history final_history:RT.trace)
  (client_fuel:nat{2 <= client_fuel}) (client_status client_last:DS.driver_workflow_status)
  (server_start probe receive:HT.step) (server_tail:list HT.step)
  (server_after:CS.connection_state) (server_draws:RT.trace)
  (server_fuel:nat{2 <= server_fuel}) (server_status:Accept.accept_status)
  (server_last:Workflow.handshake_status)
  : Ghost RT.trace
      (requires
        CH.follows (CS.initial client_config) client_after history final_history
          (client_start::client_started::send::client_sent::client_tail) /\
        CH.reads_from B.empty (client_start::client_started::send::client_sent::client_tail) /\
        Connect.completion (CS.initial client_config) client_after history final_history
          client_fuel client_status (Some client_last)
          (client_start::client_started::send::client_sent::client_tail) /\
        (match client_start.action, send.action with
         | CH.Local first _ _, CH.Local hello _ _ ->
           first.ready_local_resp.status == CT.StepOk /\ hello.ready_local_resp.status == CT.StepOk
         | _, _ -> False) /\
        Accept.execution (CS.initial server_config) server_after identity secret
          server_fuel server_status (Some server_last)
          (server_start::probe::receive::server_tail) server_draws /\
        HT.reads_from B.empty (server_start::probe::receive::server_tail) /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
         | _ -> False) /\
        History.bytes_exact_prefix (Receive.received receive)
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action))
      (ensures (fun draws ->
        Startup.selected (CS.initial client_config) send.before draws /\
        send.history == L.append history draws /\ send.final_history == send.history /\
        CH.valid send /\ CH.output_capacity 20000 [send] /\ CH.write_complete send.action /\
        receive.before == CM.started_server_state (CS.initial server_config) /\
        HT.valid identity secret receive /\ HT.step_draws receive.action == [] /\
        send.after.cs_wire_log.raw_received == B.empty /\ receive.after.cs_wire_log.raw_sent == B.empty /\
        receive.after.cs_model.model_config == server_config /\
        CH.follows send.after client_after send.final_history final_history client_tail /\
        CH.reads_from B.empty client_tail /\ CH.output_capacity 20000 client_tail /\
        CW.replay_status (client_fuel-2) client_after client_tail == Some client_last /\
        HT.follows identity secret receive.after server_after server_tail /\ HT.ordered server_tail /\
        HT.reads_from (Receive.received receive) server_tail /\
        Workflow.replay_status (server_fuel-2) server_after server_tail == Some server_last /\
        server_draws == HT.draws server_tail /\
        HT.sent B.empty (server_start::probe::receive::server_tail) == HT.sent B.empty server_tail /\
        CH.received B.empty (client_start::client_started::send::client_sent::client_tail) ==
          CH.received B.empty client_tail /\
        HT.received B.empty (server_start::probe::receive::server_tail) ==
          HT.received (Receive.received receive) server_tail))
  =
  let client_remaining : pos = client_fuel-1 in
  let server_remaining : pos = server_fuel-1 in
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  client_capacity 20000 client_start (client_started::send::client_sent::client_tail);
  client_capacity 20000 client_started (send::client_sent::client_tail);
  client_capacity 20000 send (client_sent::client_tail);
  client_capacity 20000 client_sent client_tail;
  Client.public_initial client_config client_after history final_history
    (client_start::client_started::send::client_sent::client_tail)
    client_fuel client_status (Some client_last);
  let draws = ID.indefinite_description_ghost RT.trace
    (Startup.outcome (CS.initial client_config) client_after history final_history
      client_start (client_started::send::client_sent::client_tail) client_fuel client_last) in
  assert (Startup.selected (CS.initial client_config) send.before draws);
  assert (Hello.receipt 20000 send.before client_after send.history final_history
    (send::client_sent::client_tail) client_remaining client_last);
  Server.extract_startup identity secret (CS.initial server_config) server_after
    (server_start::probe::receive::server_tail) server_fuel server_last;
  Probe.first_probe identity secret server_start.after server_after probe (receive::server_tail)
    server_remaining server_last;
  server_round server_after probe receive server_tail server_remaining server_last;
  server_silent_frame B.empty server_start (probe::receive::server_tail);
  server_silent_frame B.empty probe (receive::server_tail);
  server_network_frame B.empty receive server_tail;
  assert (receive.before == CM.started_server_state (CS.initial server_config));
  Pair.accepted client_config server_config identity secret draws send receive 20000;
  assert (CH.Drained? client_sent.action);
  assert (CH.follows send.after client_after send.final_history final_history client_tail);
  assert (CW.replay_status (client_remaining-1) client_after client_tail == Some client_last);
  client_read_frame B.empty client_start (client_started::send::client_sent::client_tail);
  client_read_frame B.empty client_started (send::client_sent::client_tail);
  client_read_frame B.empty send (client_sent::client_tail);
  client_read_frame B.empty client_sent client_tail;
  draws

let public_accepted_drain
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
  : Lemma
      (requires
        CH.follows (CS.initial client_config) client_after history final_history
          (client_start::client_started::send::client_tail) /\
        Connect.completion (CS.initial client_config) client_after history final_history
          client_fuel client_status (Some client_last) (client_start::client_started::send::client_tail) /\
        Client.client_hello_shape (client_start::client_started::send::client_tail) /\
        Accept.execution (CS.initial server_config) server_after identity secret
          server_fuel server_status (Some server_last)
          (server_start::probe::receive::server_tail) server_draws /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
         | _ -> False) /\
        History.bytes_exact_prefix (Receive.received receive)
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action))
      (ensures CH.write_complete send.action /\
        (match client_tail with | drained::_ -> CH.Drained? drained.action | [] -> False))
  =
  let client_remaining : pos = client_fuel-1 in
  let server_remaining : pos = server_fuel-1 in
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  client_capacity 20000 client_start (client_started::send::client_tail);
  client_capacity 20000 client_started (send::client_tail);
  client_capacity 20000 send client_tail;
  Client.public_initial client_config client_after history final_history
    (client_start::client_started::send::client_tail) client_fuel client_status (Some client_last);
  let draws = ID.indefinite_description_ghost RT.trace
    (Startup.outcome (CS.initial client_config) client_after history final_history
      client_start (client_started::send::client_tail) client_fuel client_last) in
  assert (Startup.selected (CS.initial client_config) send.before draws);
  assert (Hello.receipt 20000 send.before client_after send.history final_history
    (send::client_tail) client_remaining client_last);
  Server.extract_startup identity secret (CS.initial server_config) server_after
    (server_start::probe::receive::server_tail) server_fuel server_last;
  Probe.first_probe identity secret server_start.after server_after probe (receive::server_tail)
    server_remaining server_last;
  assert (receive.before == CM.started_server_state (CS.initial server_config));
  Pair.accepted client_config server_config identity secret draws send receive 20000

let stopped_receive_tail (receive:HT.step) (rest:list HT.step)
  : Lemma
      (requires HT.ordered (receive::rest) /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> not (BS.DriveYield? result.BN.completed_drive_outcome)
         | _ -> False))
      (ensures rest == [])
  = ()
