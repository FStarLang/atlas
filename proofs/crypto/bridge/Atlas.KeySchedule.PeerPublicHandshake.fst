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
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Transport = Atlas.KeySchedule.PeerTransport
module Causal = Atlas.KeySchedule.PeerTransportInitial
module Pair = Atlas.KeySchedule.PeerClientHello
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Hello = Atlas.KeySchedule.PeerServerHello
module Startup = Atlas.KeySchedule.ClientStartup
module Receive = Atlas.KeySchedule.ServerClientHello
module Client = Atlas.KeySchedule.ClientServerHelloPrefix
module Wire = Atlas.KeySchedule.ClientServerHelloWire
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
         History.bytes_exact_prefix
           (CH.received B.empty (client_start::client_started::send::client_sent::client_tail))
           (B.append send.after.cs_wire_log.raw_received
             (B.append (Wire.packet (Production.message first.before material))
               (Client.stream (Production.message first.before material) send.after flight shared)))) /\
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

noeq type outcome =
  | InitialStop: result:Public.outcome -> outcome
  | ServerHelloStopped: draws:RT.trace -> outcome
  | ServerHelloComplete: draws:RT.trace -> shared:C.secret -> sample:option Signing.nonce -> outcome

let write_policy (r:Public.execution) (write:Write.writer) (index:nat) : GTot prop =
  if r.server_fuel >= 2 then
    match r.server_steps with
    | _::_::_::tail -> Server.write_policy (r.server_fuel-2) tail write index
    | _ -> True
  else True

let complete_server_hello (steps:list HT.step) : bool =
  match steps with
  | first::_ -> (match first.HT.action with | HT.Flight result _ _ -> result = BH.ServerFlightOk | _ -> false)
  | [] -> false

let receipt
  (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families template.certificate_chain signer) (write:Write.writer) (index:nat)
  (r:Public.execution) (result:outcome) : GTot prop =
  match result with
  | InitialStop stopped ->
    not (Public.ClientHelloAccepted? stopped) /\ Public.receipt identity secret r stopped
  | ServerHelloStopped draws ->
    Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
    (match r.client_steps, r.server_steps, r.server_last with
     | _::_::send::_, _::_::receive::tail, Some last ->
       not (complete_server_hello tail) /\
       r.client_after == send.CH.after /\ r.final_history == send.CH.history /\
       r.client_last == Some DS.DriverWorkflowExhausted /\ r.client_status == DS.DriverWorkflowExhausted /\
       (if r.server_fuel >= 2 then
          Prefix.receipt identity secret receive.HT.after r.server_after tail (r.server_fuel-2) last
        else False)
     | _, _, _ -> False)
  | ServerHelloComplete draws shared sample ->
    Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
    (if r.server_fuel >= 3 /\ r.client_fuel >= 2 then
       match r.client_steps, r.server_steps, r.client_last with
       | _::_::send::_::client_tail, _::_::_::first::_, Some client_last ->
         Install.pending first.HT.after /\ B.length first.HT.after.cs_model.model_handshake.hs_transcript <= 16762 /\
         first.HT.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
         (match first.HT.action with
          | HT.Flight status material _ ->
            status == BH.ServerFlightOk /\
            (let observed = Server.observed template.certificate_chain signer f
               (r.server_fuel-3) write (index+1) first.HT.after sample in
             E.to_bytes observed.output.sent == HT.sent B.empty r.server_steps /\
             r.server_draws == {RT.width=128; RT.value=Some material}::observed.draws) /\
            (let boundary = {template with hello=first.HT.after.cs_model.model_handshake.hs_transcript} in
             let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.HT.after) in
             History.bytes_exact_prefix (CH.received B.empty r.client_steps)
               (B.append send.CH.after.cs_wire_log.raw_received
                 (B.append (Wire.packet (Production.message first.HT.before material))
                   (Client.stream (Production.message first.HT.before material) send.CH.after flight shared)))) /\
            (let boundary = {template with hello=first.HT.after.cs_model.model_handshake.hs_transcript} in
             let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.HT.after) in
             Client.completion_receipt (Production.message first.HT.before material) flight shared
               send.CH.after r.client_after send.CH.final_history r.final_history client_tail
               (r.client_fuel-2) client_last)
          | _ -> False)
       | _, _, _ -> False
     else False)

private let nonempty_server_fuel (fuel:nat) (after:CS.connection_state) (first:HT.step) (rest:list HT.step)
  (last:Workflow.handshake_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::rest) == Some last)
      (ensures fuel > 0)
  = ()

let public_execution
  (x:X.functions{X.realizes x}) (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (f:Server.families template.certificate_chain signer) (write:Write.writer) (index:nat)
  (r:Public.execution)
  : Ghost outcome
      (requires Public.valid identity secret r /\ Public.causal r /\
        not KEX.client_offers_hybrid /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        r.server_config.config_server == Some config /\ config.server_certificate_chain == template.certificate_chain /\
        write_policy r write index)
      (ensures (receipt template identity secret signer f write index r))
  =
  let initial = Public.classify identity secret r in
  match initial with
  | Public.NoClientHello | Public.EarlyServer _ | Public.ReceiveStopped _ _ -> InitialStop initial
  | Public.ClientHelloAccepted draws ->
    let client_last = Some?.v r.client_last in
    let server_last = Some?.v r.server_last in
    match r.client_steps, r.server_steps with
    | client_start::client_started::send::client_sent::client_tail, server_start::probe::receive::server_tail ->
      if complete_server_hello server_tail then (
        match server_tail with
        | first::tail ->
          nonempty_server_fuel (r.server_fuel-2) r.server_after first tail server_last;
          (match first.action with
           | HT.Flight _ material output ->
             let _,shared,sample = accepted_hellos x template identity secret signer config f write index
               r.client_config r.server_config client_start client_started send client_sent client_tail
               r.client_after r.history r.final_history r.client_fuel r.client_status client_last
               server_start probe receive first tail material output r.server_after r.server_draws
               r.server_fuel r.server_status server_last in
             assert (receipt template identity secret signer f write index r
               (ServerHelloComplete draws shared sample))
               by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ());
             ServerHelloComplete draws shared sample
           | _ -> false_elim ())
        | [] -> false_elim ()
      ) else (
        let _ = stopped_server_hello r.client_config r.server_config identity secret
          client_start client_started send client_sent client_tail r.client_after r.history r.final_history
          r.client_fuel r.client_status client_last server_start probe receive server_tail
          r.server_after r.server_draws r.server_fuel r.server_status server_last in
        ServerHelloStopped draws
      )
    | _, _ -> false_elim ()

let interleaved_execution
  (x:X.functions{X.realizes x}) (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (f:Server.families template.certificate_chain signer) (write:Write.writer) (index:nat)
  (r:Public.execution) (turns:list Transport.turn)
  : Ghost outcome
      (requires Public.valid identity secret r /\
        r.client_steps == Transport.client_steps turns /\ r.server_steps == Transport.server_steps turns /\
        Transport.admissible B.empty B.empty B.empty B.empty turns /\
        not KEX.client_offers_hybrid /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        r.server_config.config_server == Some config /\ config.server_certificate_chain == template.certificate_chain /\
        write_policy r write index)
      (ensures (receipt template identity secret signer f write index r))
  =
  Causal.causal identity secret r turns;
  public_execution x template identity secret signer config f write index r
