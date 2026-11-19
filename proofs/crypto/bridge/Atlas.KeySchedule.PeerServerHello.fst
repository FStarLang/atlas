module Atlas.KeySchedule.PeerServerHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module K = TLS13.Keys
module HT = TLS13.Impl.Server.HandshakeTrace
module CH = TLS13.Impl.Client.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module CW = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Production = Atlas.KeySchedule.ServerHelloProduction
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Client = Atlas.KeySchedule.ClientServerHelloPrefix
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Flight = Atlas.KeySchedule.ClientFlight
module Peer = Atlas.KeySchedule.ClientFlightPeer
module Transport = Atlas.KeySchedule.ClientFlightTransport
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module History = Common.TCP.History
module ID = FStar.IndefiniteDescription
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module BS = Common.BufferedStream
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module Startup = Atlas.KeySchedule.ClientStartup
module ClientHello = Atlas.KeySchedule.PeerClientHello
module ReceiveHello = Atlas.KeySchedule.ServerClientHello
module KEX = TLS13.KEX

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let actual (x:X.functions{X.realizes x}) (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (f:Server.families template.certificate_chain signer) (write:Write.writer) (index:nat)
  (first:HT.step{Production.profile first.before}) (material:B.bytes_of_len 128) (output:BH.flight_output)
  (server_after:CS.connection_state) (tail:list HT.step) (server_received:B.bytes)
  (server_fuel:pos) (server_last:Workflow.handshake_status)
  (before:CS.connection_state{Client.pending before}) (after:CS.connection_state)
  (start:CS.handshake_start) (own:C.x25519_private)
  (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status) (capacity:nat{58 <= capacity})
  : Ghost (C.secret & option Signing.nonce)
      (requires first.action == HT.Flight BH.ServerFlightOk material output /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        first.before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == template.certificate_chain /\
        B.length first.before.cs_model.model_handshake.hs_transcript <= 16640 /\
        HT.follows identity secret first.before server_after (first::tail) /\ HT.ordered (first::tail) /\
        HT.reads_from server_received (first::tail) /\
        Workflow.replay_status server_fuel server_after (first::tail) == Some server_last /\
        Server.write_policy server_fuel (first::tail) write index /\
        before.cs_model.model_handshake.hs_start == Some start /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        (match first.before.cs_model.model_handshake.hs_client_hello with
         | Some ch -> CS.client_hello_kex ch C.KexX25519 == Some (x.public own)
         | None -> False) /\
        before.cs_model.model_handshake.hs_client_finished == None /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        before.cs_model.model_handshake.hs_transcript ==
          first.before.cs_model.model_handshake.hs_transcript /\
        before.cs_wire_log.raw_received == first.before.cs_wire_log.raw_sent /\
        CH.follows before after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\ CH.output_capacity capacity steps /\
        History.bytes_exact_prefix (CH.received received steps)
          (HT.sent first.before.cs_wire_log.raw_sent (first::tail)))
      (ensures (fun (shared,sample) ->
        Install.pending first.after /\ B.length first.after.cs_model.model_handshake.hs_transcript <= 16762 /\
        x.shared own (x.public (CL.raw_slice material 32 64)) == Some shared /\
        first.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        (let result = Server.observed template.certificate_chain signer f
           (server_fuel-1) write (index+1) first.after sample in
         E.to_bytes result.output.sent == HT.sent first.before.cs_wire_log.raw_sent (first::tail) /\
         HT.draws (first::tail) == {RT.width=128; RT.value=Some material}::result.draws) /\
        (let boundary = {template with hello=first.after.cs_model.model_handshake.hs_transcript} in
         let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
         History.bytes_exact_prefix (CH.received received steps)
           (B.append before.cs_wire_log.raw_received
             (B.append (Wire.packet (Production.message first.before material))
               (Client.stream (Production.message first.before material) before flight shared)))) /\
        (let boundary = {template with hello=first.after.cs_model.model_handshake.hs_transcript} in
         let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
         Client.completion_receipt (Production.message first.before material) flight shared
           before after history final_history steps fuel last)))
  =
  Server.actual template.certificate_chain identity secret signer config f write index
    first.before server_after (first::tail) server_received server_fuel server_last;
  Production.state first.before first.after material BH.ServerFlightOk;
  let seed = CL.raw_slice material 32 64 in
  let shared = ID.indefinite_description_ghost C.secret
    (fun shared ->
      first.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
      C.x25519_shared seed (x.public own) == Some shared /\
      first.after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
        Some (K.handshake_secret (K.early_secret B.empty) shared)) in
  X.agrees x own seed;
  assert (x.shared own (x.public seed) == Some shared);
  let sample = ID.indefinite_description_ghost (option Signing.nonce)
    (fun sample ->
      let result = Server.observed template.certificate_chain signer f
        (server_fuel-1) write (index+1) first.after sample in
      E.to_bytes result.output.sent == HT.sent first.before.cs_wire_log.raw_sent (first::tail) /\
      HT.draws (first::tail) == {RT.width=128; RT.value=Some material}::result.draws) in
  let boundary = {template with hello=first.after.cs_model.model_handshake.hs_transcript} in
  let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
  let hello = Production.message first.before material in
  assert (Server.traffic first.after == Derive.server_traffic shared flight.hello);
  assert (CS.negotiated_aead_alg first.after.cs_model.model_handshake ==
    CS.negotiated_aead_alg (Client.entry hello before).cs_model.model_handshake);
  Server.wire_prefix boundary identity secret signer f first (server_fuel-1) write (index+1) sample;
  let stream = B.append before.cs_wire_log.raw_received
    (B.append (Wire.packet hello)
      (Client.stream hello before flight shared)) in
  Transport.prefix_transitive (CH.received received steps)
    (HT.sent first.before.cs_wire_log.raw_sent (first::tail)) stream;
  Client.from_stream x hello flight shared before after start own seed
    history final_history received steps fuel last capacity;
  shared, sample

let from_client_hello (x:X.functions{X.realizes x}) (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (f:Server.families template.certificate_chain signer) (write:Write.writer) (index:nat)
  (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (startup_draws:RT.trace) (send:CH.step) (receive:HT.step)
  (first:HT.step) (material:B.bytes_of_len 128) (output:BH.flight_output)
  (server_after:CS.connection_state) (tail:list HT.step) (server_received:B.bytes)
  (server_fuel:pos) (server_last:Workflow.handshake_status)
  (after:CS.connection_state) (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status) (capacity:nat{1766 <= capacity})
  : Ghost (C.secret & option Signing.nonce)
      (requires not KEX.client_offers_hybrid /\
        Startup.selected (CS.initial client_config) send.before startup_draws /\
        CH.valid send /\ CH.output_capacity capacity [send] /\
        (match send.action with
         | CH.Local result _ _ -> result.ready_local_resp.status == CT.StepOk
         | _ -> False) /\
        receive.before == CM.started_server_state (CS.initial server_config) /\
        HT.valid identity secret receive /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
         | _ -> False) /\
        History.bytes_exact_prefix (ReceiveHello.received receive)
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action) /\
        first.before == receive.after /\ first.action == HT.Flight BH.ServerFlightOk material output /\
        history == send.final_history /\ server_received == ReceiveHello.received receive /\
        received == send.after.cs_wire_log.raw_received /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        first.before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == template.certificate_chain /\
        HT.follows identity secret first.before server_after (first::tail) /\ HT.ordered (first::tail) /\
        HT.reads_from server_received (first::tail) /\
        Workflow.replay_status server_fuel server_after (first::tail) == Some server_last /\
        Server.write_policy server_fuel (first::tail) write index /\
        CH.follows send.after after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\ CH.output_capacity capacity steps /\
        History.bytes_exact_prefix (CH.received received steps)
          (HT.sent first.before.cs_wire_log.raw_sent (first::tail)))
      (ensures (fun (shared,sample) ->
        CH.write_complete send.action /\ send.final_history == send.history /\
        HT.step_draws receive.action == [] /\
        Install.pending first.after /\ B.length first.after.cs_model.model_handshake.hs_transcript <= 16762 /\
        first.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        (exists (start:CS.handshake_start) (own:C.x25519_private).
          send.after.cs_model.model_handshake.hs_start == Some start /\
          start.start_client_key_share_private == Some own /\
          start.start_client_key_share_public == x.public own /\
          x.shared own (x.public (CL.raw_slice material 32 64)) == Some shared) /\
        (let result = Server.observed template.certificate_chain signer f
           (server_fuel-1) write (index+1) first.after sample in
         E.to_bytes result.output.sent == HT.sent first.before.cs_wire_log.raw_sent (first::tail) /\
         HT.draws (first::tail) == {RT.width=128; RT.value=Some material}::result.draws) /\
        (let boundary = {template with hello=first.after.cs_model.model_handshake.hs_transcript} in
         let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
         History.bytes_exact_prefix (CH.received received steps)
           (B.append send.after.cs_wire_log.raw_received
             (B.append (Wire.packet (Production.message first.before material))
               (Client.stream (Production.message first.before material) send.after flight shared)))) /\
        (let boundary = {template with hello=first.after.cs_model.model_handshake.hs_transcript} in
         let flight = Peer.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
         Client.completion_receipt (Production.message first.before material) flight shared
           send.after after history final_history steps fuel last)))
  =
  ClientHello.accepted client_config server_config identity secret startup_draws send receive capacity;
  let start = Some?.v send.after.cs_model.model_handshake.hs_start in
  let own = Some?.v start.start_client_key_share_private in
  actual x template identity secret signer config f write index first material output
    server_after tail server_received server_fuel server_last send.after after start own
    history final_history received steps fuel last capacity

let partial (identity secret:B.bytes)
  (first:HT.step{Production.profile first.before}) (material:B.bytes_of_len 128) (output:BH.flight_output)
  (server_after:CS.connection_state) (tail:list HT.step)
  (server_fuel:pos) (server_last:Workflow.handshake_status)
  (before:CS.connection_state{Client.pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires first.action == HT.Flight BH.ServerFlightTransportFailed material output /\
        HT.follows identity secret first.before server_after (first::tail) /\
        Workflow.replay_status server_fuel server_after (first::tail) == Some server_last /\
        before.cs_wire_log.raw_received == first.before.cs_wire_log.raw_sent /\
        CH.follows before after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (CH.received received steps)
          (HT.sent first.before.cs_wire_log.raw_sent (first::tail)))
      (ensures tail == [] /\ server_after == first.after /\ server_last == Workflow.HandshakeTransportFailed /\
        after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted)
  =
  Prefix.extract identity secret first.before server_after (first::tail) server_fuel server_last;
  Production.written first.before first.after material BH.ServerFlightTransportFailed output;
  let hello = Production.message first.before material in
  assert (BH.flight_output_correct first.before first.after BH.ServerFlightTransportFailed output);
  assert (FStar.SizeT.v output.written <= FStar.SizeT.v output.requested /\
    not (FStar.SizeT.eq output.written output.requested));
  assert (FStar.SizeT.v output.written < FStar.SizeT.v output.requested);
  assert (B.length (HT.sent first.before.cs_wire_log.raw_sent (first::tail)) ==
    B.length before.cs_wire_log.raw_received + FStar.SizeT.v output.written);
  Transport.prefix_transitive (CH.received received steps)
    (HT.sent first.before.cs_wire_log.raw_sent (first::tail))
    (B.append before.cs_wire_log.raw_received (Wire.packet hello));
  Client.short_stream hello before after history final_history received steps fuel last

let no_hello (identity secret:B.bytes) (server_before:CS.connection_state{Production.profile server_before})
  (server_after:CS.connection_state) (server_steps:list HT.step)
  (server_fuel:nat) (server_last:Workflow.handshake_status)
  (before:CS.connection_state{Client.pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows identity secret server_before server_after server_steps /\
        Workflow.replay_status server_fuel server_after server_steps == Some server_last /\
        (match server_steps with
         | first::_ ->
           (match first.action with
            | HT.Flight result _ _ -> result <> BH.ServerFlightOk /\ result <> BH.ServerFlightTransportFailed
            | _ -> True)
         | [] -> True) /\
        before.cs_wire_log.raw_received == server_before.cs_wire_log.raw_sent /\
        CH.follows before after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (CH.received received steps)
          (HT.sent server_before.cs_wire_log.raw_sent server_steps))
      (ensures HT.sent server_before.cs_wire_log.raw_sent server_steps == server_before.cs_wire_log.raw_sent /\
        after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted)
  =
  Prefix.extract identity secret server_before server_after server_steps server_fuel server_last;
  (if server_fuel > 0 then
    match server_steps with
    | first::tail ->
      (match first.action with
       | HT.Flight _ _ _ | HT.StoppedRefresh _ _ ->
         assert (tail == []);
         assert (HT.sent server_before.cs_wire_log.raw_sent server_steps == server_before.cs_wire_log.raw_sent)
       | _ -> false_elim ())
    | [] -> false_elim ());
  Client.empty_stream before after history final_history received steps fuel last

let stopped (identity secret:B.bytes) (server_before:CS.connection_state{Production.profile server_before})
  (server_after:CS.connection_state) (server_steps:list HT.step)
  (server_fuel:nat) (server_last:Workflow.handshake_status)
  (before:CS.connection_state{Client.pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows identity secret server_before server_after server_steps /\
        Workflow.replay_status server_fuel server_after server_steps == Some server_last /\
        (match server_steps with
         | first::_ ->
           (match first.action with | HT.Flight result _ _ -> result <> BH.ServerFlightOk | _ -> True)
         | [] -> True) /\
        before.cs_wire_log.raw_received == server_before.cs_wire_log.raw_sent /\
        CH.follows before after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (CH.received received steps)
          (HT.sent server_before.cs_wire_log.raw_sent server_steps))
      (ensures after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted /\
        Prefix.receipt identity secret server_before server_after server_steps server_fuel server_last)
  =
  Prefix.extract identity secret server_before server_after server_steps server_fuel server_last;
  match server_steps with
  | first::rest ->
    (match first.action with
     | HT.Flight BH.ServerFlightTransportFailed material output ->
       assert (server_fuel > 0);
       partial identity secret first material output server_after rest server_fuel server_last
         before after history final_history received steps fuel last
     | _ ->
       no_hello identity secret server_before server_after server_steps server_fuel server_last
         before after history final_history received steps fuel last)
  | [] ->
    no_hello identity secret server_before server_after server_steps server_fuel server_last
      before after history final_history received steps fuel last
