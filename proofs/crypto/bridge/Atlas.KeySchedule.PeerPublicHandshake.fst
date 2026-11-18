module Atlas.KeySchedule.PeerPublicHandshake

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module Connect = TLS13.Impl.Client.Driver.Connect
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Accept = TLS13.Impl.Server.Driver.BufferedAccept
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Initial = Atlas.KeySchedule.PeerInitialPrefix
module Pair = Atlas.KeySchedule.PeerClientHello
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Hello = Atlas.KeySchedule.PeerServerHello
module Startup = Atlas.KeySchedule.ClientStartup
module Receive = Atlas.KeySchedule.ServerClientHello
module Client = Atlas.KeySchedule.ClientServerHelloPrefix
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Production = Atlas.KeySchedule.ServerHelloProduction
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Flight = Atlas.KeySchedule.ClientFlight
module Peer = Atlas.KeySchedule.ClientFlightPeer
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module History = Common.TCP.History
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let accepted_hellos
  (x:X.functions{X.realizes x}) (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (f:Server.families template.certificate_chain signer) (write:Write.writer) (index:nat)
  (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (client_start client_started send client_sent:CH.step) (client_tail:list CH.step)
  (client_after:CS.connection_state) (history final_history:RT.trace)
  (client_fuel:nat{2 <= client_fuel}) (client_status client_last:DS.driver_workflow_status)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (material:B.bytes_of_len 128) (output:BH.flight_output)
  (server_after:CS.connection_state) (server_draws:RT.trace)
  (server_fuel:nat{3 <= server_fuel}) (server_status:Accept.accept_status)
  (server_last:Workflow.handshake_status)
  : Ghost (RT.trace & C.secret & option Signing.nonce)
      (requires not KEX.client_offers_hybrid /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        server_config.config_server == Some config /\ config.server_certificate_chain == template.certificate_chain /\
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
          (server_start::probe::receive::first::server_tail) server_draws /\
        HT.reads_from B.empty (server_start::probe::receive::first::server_tail) /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
         | _ -> False) /\
        History.bytes_exact_prefix (Receive.received receive)
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action) /\
        first.action == HT.Flight BH.ServerFlightOk material output /\
        Server.write_policy (server_fuel-2) (first::server_tail) write index /\
        History.bytes_exact_prefix
          (CH.received B.empty (client_start::client_started::send::client_sent::client_tail))
          (HT.sent B.empty (server_start::probe::receive::first::server_tail)))
      (ensures (fun (draws,shared,sample) ->
        Startup.selected (CS.initial client_config) send.before draws /\
        send.history == L.append history draws /\ send.final_history == send.history /\
        CH.write_complete send.action /\
        Install.pending first.after /\ B.length first.after.cs_model.model_handshake.hs_transcript <= 16762 /\
        first.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        (let result = Server.observed template.certificate_chain signer f
           (server_fuel-3) write (index+1) first.after sample in
         E.to_bytes result.output.sent == HT.sent B.empty (server_start::probe::receive::first::server_tail) /\
         server_draws == {RT.width=128; RT.value=Some material}::result.draws) /\
        (let boundary = {template with hello=first.after.cs_model.model_handshake.hs_transcript} in
         let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
         Client.completion_receipt (Production.message first.before material) flight shared
           send.after client_after send.final_history final_history client_tail (client_fuel-2) client_last)))
  =
  let server_remaining : pos = server_fuel-2 in
  let client_remaining : nat = client_fuel-2 in
  let draws = Initial.public_accepted client_config server_config identity secret
    client_start client_started send client_sent client_tail client_after history final_history
    client_fuel client_status client_last server_start probe receive (first::server_tail)
    server_after server_draws server_fuel server_status server_last in
  let shared,sample = Hello.from_client_hello x template identity secret signer config f write index
    client_config server_config draws send receive first material output
    server_after server_tail (Receive.received receive) server_remaining server_last
    client_after send.final_history final_history B.empty client_tail client_remaining client_last 20000 in
  draws,shared,sample

let stopped_server_hello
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
      (requires not KEX.client_offers_hybrid /\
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
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action) /\
        (match server_tail with
         | first::_ ->
           (match first.action with | HT.Flight result _ _ -> result <> BH.ServerFlightOk | _ -> True)
         | [] -> True) /\
        History.bytes_exact_prefix
          (CH.received B.empty (client_start::client_started::send::client_sent::client_tail))
          (HT.sent B.empty (server_start::probe::receive::server_tail)))
      (ensures (fun draws ->
        Startup.selected (CS.initial client_config) send.before draws /\
        send.history == L.append history draws /\ CH.write_complete send.action /\
        client_after == send.after /\ final_history == send.history /\
        client_last == DS.DriverWorkflowExhausted /\ client_status == DS.DriverWorkflowExhausted /\
        server_draws == HT.draws server_tail /\
        Prefix.receipt identity secret receive.after server_after server_tail (server_fuel-2) server_last))
  =
  let server_remaining : nat = server_fuel-2 in
  let client_remaining : nat = client_fuel-2 in
  let draws = Initial.public_accepted client_config server_config identity secret
    client_start client_started send client_sent client_tail client_after history final_history
    client_fuel client_status client_last server_start probe receive server_tail
    server_after server_draws server_fuel server_status server_last in
  Pair.accepted client_config server_config identity secret draws send receive 20000;
  Hello.stopped identity secret receive.after server_after server_tail server_remaining server_last
    send.after client_after send.history final_history B.empty client_tail client_remaining client_last;
  draws
