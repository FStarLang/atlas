module Atlas.KeySchedule.PeerPostHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module CH = TLS13.Impl.Client.HandshakeTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module CW = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Server = Atlas.KeySchedule.ServerPostHello
module Client = Atlas.KeySchedule.ClientPostHello
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Await = Atlas.KeySchedule.ServerAwaitFinished
module Flight = Atlas.KeySchedule.ClientFlight
module Peer = Atlas.KeySchedule.ClientFlightPeer
module Stream = Atlas.KeySchedule.ClientFlightStream
module Transport = Atlas.KeySchedule.ClientFlightTransport
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module History = Common.TCP.History
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription
module Reach = TLS13.Spec.StateMachine.Reachability
module Reachable = Atlas.KeySchedule.Reachable
module Selected = Atlas.KeySchedule.SelectedX25519
module X = Atlas.KeySchedule.X25519
module CHello = TLS13.Wire.Generated.ClientHello
module SHello = TLS13.Wire.Generated.ServerHello

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let traffic (before:CS.connection_state{Prefix.pending before}) : GTot C.secret =
  (Prefix.handshake_install before CS.TrafficRead).install_material.traffic_secret

let matched_entries (f:X.functions{X.realizes f})
  (client:CS.connection_state{Prefix.pending client}) (server:CS.connection_state)
  (start:CS.handshake_start) (selection:CS.server_handshake_selection)
  (ch:CHello.clientHello) (sh:SHello.serverHello) (client_seed server_seed:C.x25519_private)
  (server_public:C.x25519_public) (client_shared server_shared:C.secret)
  : Lemma
      (requires Reach.connection_state_consistent client /\ Reach.connection_state_consistent server /\
        Selected.client_snapshot client start ch sh client_seed client_shared /\
        Selected.server_snapshot server selection ch sh server_seed server_shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, server_public |) /\
        client.cs_model.model_handshake.hs_transcript == server.cs_model.model_handshake.hs_transcript)
      (ensures client_shared == server_shared /\
        client.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
          server.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        client.cs_model.model_handshake.hs_keys.ks_master_secret ==
          server.cs_model.model_handshake.hs_keys.ks_master_secret /\
        CS.negotiated_aead_alg client.cs_model.model_handshake ==
          CS.negotiated_aead_alg server.cs_model.model_handshake /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint server.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some (traffic client))
  =
  Selected.matched f client server start selection ch sh client_seed server_seed
    server_public client_shared server_shared;
  Reachable.base_secrets client client_shared;
  Reachable.base_secrets server server_shared

let observed_prefix (flight:Flight.server_flight) (signer:Signing.functions)
  (alg:C.aead_alg) (traffic:C.secret)
  (f:Sampling.family{Sampling.realizes flight.certificate_chain signer alg 0 f})
  (fuel:nat) (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  (sample:option Signing.nonce)
  : Lemma
      (requires Peer.signing_matches flight signer 4096 sample traffic)
      (ensures History.bytes_exact_prefix
        (E.to_bytes (Server.observed f fuel write index initial
          (E.from_bytes flight.hello) (E.encode traffic) sample).output.sent)
        (B.append (E.to_bytes initial) (Stream.wire_prefix flight alg traffic 4)))
  =
  let full = B.append (E.to_bytes initial) (Stream.wire_prefix flight alg traffic 4) in
  if fuel <= 2 then (
    Seq.lemma_eq_intro (E.to_bytes initial) (Seq.slice full 0 (B.length (E.to_bytes initial)))
  ) else (
    E.bytes_inverse flight.hello;
    E.decode_encode traffic;
    Sampling.prepared flight.certificate_chain signer alg 0 f (Server.protected_budget fuel)
      write (index+2) initial (E.from_bytes flight.hello) (E.encode traffic) sample;
    let commands = Replay.commands flight.certificate_chain signer 4096 sample alg 0 flight.hello traffic in
    let ready = Replay.ready_at (f sample).gates (E.from_bytes flight.hello) (index+2) in
    Write.written_prefix (Server.protected_budget fuel) ready write (index+2) initial commands;
    Peer.commands_prefix flight signer 4096 sample alg traffic;
    Transport.prefix_prepend (E.to_bytes initial) (Write.wire commands) (Stream.wire_prefix flight alg traffic 4);
    match Sampling.prepare f (Server.protected_budget fuel) write (index+2) initial
        (E.from_bytes flight.hello) (E.encode traffic) with
    | Sampling.Stopped _ ->
      Transport.prefix_transitive
        (E.to_bytes (Server.observed f fuel write index initial
          (E.from_bytes flight.hello) (E.encode traffic) sample).output.sent)
        (B.append (E.to_bytes initial) (Write.wire commands)) full
    | Sampling.Signing _ ->
      Transport.prefix_transitive
        (E.to_bytes (Server.observed f fuel write index initial
          (E.from_bytes flight.hello) (E.encode traffic) sample).output.sent)
        (B.append (E.to_bytes initial) (Write.wire commands)) full
  )

let actual (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (server_fuel:nat) (server_last:Workflow.handshake_status)
  (server_before server_after:CS.connection_state) (server_steps:list HT.step) (server_received:B.bytes)
  (f:Sampling.family{Sampling.realizes template.certificate_chain signer alg 0 f})
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  (before:CS.connection_state{Prefix.pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status) (capacity:nat{58 <= capacity})
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Install.pending server_before /\
        server_before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == template.certificate_chain /\
        server_before.cs_model.model_handshake.hs_transcript == template.hello /\
        CS.negotiated_aead_alg server_before.cs_model.model_handshake == alg /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint server_before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some traffic /\
        HT.follows identity secret server_before server_after server_steps /\ HT.ordered server_steps /\
        HT.reads_from server_received server_steps /\
        Workflow.replay_status server_fuel server_after server_steps == Some server_last /\
        E.to_bytes initial == server_before.cs_wire_log.raw_sent /\
        Write.server_policy write (index+2) initial (Server.cut server_fuel server_before server_steps).flight.local_steps /\
        before.cs_model.model_handshake.hs_client_finished == None /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        before.cs_model.model_handshake.hs_transcript == template.hello /\
        CS.negotiated_aead_alg before.cs_model.model_handshake == alg /\
        (Prefix.handshake_install before CS.TrafficRead).install_material.traffic_secret == traffic /\
        before.cs_wire_log.raw_received == E.to_bytes initial /\
        CH.follows before after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\ CH.output_capacity capacity steps /\
        History.bytes_exact_prefix (CH.received received steps)
          (HT.sent (E.to_bytes initial) server_steps))
      (ensures exists sample.
        let flight = Peer.sampled_flight template signer 4096 sample traffic in
        E.to_bytes (Server.observed f server_fuel write index initial
          (E.from_bytes template.hello) (E.encode traffic) sample).output.sent ==
          HT.sent (E.to_bytes initial) server_steps /\
        (Server.observed_application f server_fuel write index initial
          (E.from_bytes template.hello) (E.encode traffic) sample).draws == HT.draws server_steps /\
        Client.receipt flight before after history final_history steps fuel last)
  =
  let result = Server.actual_application template.certificate_chain identity secret signer template.hello alg traffic config
    server_fuel server_last server_before server_after server_steps f write index initial in
  let app = Server.application_cut server_fuel server_before server_steps in
  Server.application_partition identity secret server_fuel server_before server_after server_steps;
  Server.application_reads server_fuel server_before server_steps server_received;
  if result.output.status = Write.Finished then
    Await.silent identity secret (server_fuel-8) server_last app.middle server_after app.remaining
      server_received (E.to_bytes result.output.sent);
  HT.sent_append (E.to_bytes initial) (Server.application_front server_fuel server_before server_steps) app.remaining;
  Server.draws_append (Server.application_front server_fuel server_before server_steps) app.remaining;
  FStar.List.Tot.Properties.append_l_nil result.draws;
  assert (E.to_bytes result.output.sent == HT.sent (E.to_bytes initial) server_steps /\
    result.draws == HT.draws server_steps);
  let sample = ID.indefinite_description_ghost (option Signing.nonce)
    (fun sample -> result == Server.observed_application f server_fuel write index initial
      (E.from_bytes template.hello) (E.encode traffic) sample) in
  let observed = Server.observed f server_fuel write index initial
    (E.from_bytes template.hello) (E.encode traffic) sample in
  (if observed.output.status = Write.Finished then
     (if server_fuel <= 7 then () else ()) else ());
  assert (result.output.sent == observed.output.sent);
  let flight = Peer.sampled_flight template signer 4096 sample traffic in
  observed_prefix flight signer alg traffic f server_fuel write index initial sample;
  Transport.prefix_transitive (CH.received received steps) (E.to_bytes result.output.sent)
    (B.append (E.to_bytes initial) (Stream.wire_prefix flight alg traffic 4));
  Client.from_stream flight before after history final_history received steps fuel last capacity alg traffic;
  FStar.Classical.exists_intro
    (fun sample ->
      let flight = Peer.sampled_flight template signer 4096 sample traffic in
      E.to_bytes (Server.observed f server_fuel write index initial
        (E.from_bytes template.hello) (E.encode traffic) sample).output.sent ==
        HT.sent (E.to_bytes initial) server_steps /\
      (Server.observed_application f server_fuel write index initial
        (E.from_bytes template.hello) (E.encode traffic) sample).draws == HT.draws server_steps /\
      Client.receipt flight before after history final_history steps fuel last) sample

let matched (x:X.functions{X.realizes x}) (template:Flight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (server_fuel:nat) (server_last:Workflow.handshake_status)
  (server_before server_after:CS.connection_state) (server_steps:list HT.step) (server_received:B.bytes)
  (before:CS.connection_state{Prefix.pending before}) (after:CS.connection_state)
  (start:CS.handshake_start) (selection:CS.server_handshake_selection)
  (ch:CHello.clientHello) (sh:SHello.serverHello) (client_seed server_seed:C.x25519_private)
  (server_public:C.x25519_public) (client_shared server_shared:C.secret)
  (f:Sampling.family{Sampling.realizes template.certificate_chain signer
    (CS.negotiated_aead_alg before.cs_model.model_handshake) 0 f})
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  (history final_history:RT.trace) (received:B.bytes) (steps:list CH.step)
  (fuel:nat) (last:DS.driver_workflow_status) (capacity:nat{58 <= capacity})
  : Lemma
      (requires Reach.connection_state_consistent before /\ Reach.connection_state_consistent server_before /\
        Selected.client_snapshot before start ch sh client_seed client_shared /\
        Selected.server_snapshot server_before selection ch sh server_seed server_shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, server_public |) /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Install.pending server_before /\
        server_before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == template.certificate_chain /\
        server_before.cs_model.model_handshake.hs_transcript == template.hello /\
        HT.follows identity secret server_before server_after server_steps /\ HT.ordered server_steps /\
        HT.reads_from server_received server_steps /\
        Workflow.replay_status server_fuel server_after server_steps == Some server_last /\
        E.to_bytes initial == server_before.cs_wire_log.raw_sent /\
        Write.server_policy write (index+2) initial (Server.cut server_fuel server_before server_steps).flight.local_steps /\
        before.cs_model.model_handshake.hs_client_finished == None /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        before.cs_model.model_handshake.hs_transcript == template.hello /\
        before.cs_wire_log.raw_received == E.to_bytes initial /\
        CH.follows before after history final_history steps /\ CH.reads_from received steps /\
        CW.replay_status fuel after steps == Some last /\ CH.output_capacity capacity steps /\
        History.bytes_exact_prefix (CH.received received steps) (HT.sent (E.to_bytes initial) server_steps))
      (ensures exists sample.
        let flight = Peer.sampled_flight template signer 4096 sample (traffic before) in
        E.to_bytes (Server.observed f server_fuel write index initial
          (E.from_bytes template.hello) (E.encode (traffic before)) sample).output.sent ==
          HT.sent (E.to_bytes initial) server_steps /\
        (Server.observed_application f server_fuel write index initial
          (E.from_bytes template.hello) (E.encode (traffic before)) sample).draws == HT.draws server_steps /\
        Client.receipt flight before after history final_history steps fuel last)
  =
  matched_entries x before server_before start selection ch sh client_seed server_seed
    server_public client_shared server_shared;
  actual template identity secret signer (CS.negotiated_aead_alg before.cs_model.model_handshake)
    (traffic before) config server_fuel server_last server_before server_after server_steps server_received
    f write index initial before after history final_history received steps fuel last capacity
