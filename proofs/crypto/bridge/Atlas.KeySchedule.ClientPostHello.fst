module Atlas.KeySchedule.ClientPostHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Flight = Atlas.KeySchedule.ClientFlight
module Stream = Atlas.KeySchedule.ClientFlightStream
module Peer = Atlas.KeySchedule.ClientFlightPeer
module F = Atlas.KeySchedule.ClientFinished
module Signing = Atlas.KeySchedule.Signing
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module Transport = Atlas.KeySchedule.ClientFlightTransport
module History = Common.TCP.History
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let cut (fuel:nat) (steps:list HT.step) : list HT.step & list HT.step =
  L.splitAt (2 * Prefix.rounds 0 fuel) steps

let remaining (fuel:nat) (steps:list HT.step) : list HT.step =
  snd (cut fuel steps)

let receipt (flight:Flight.server_flight) (origin:CS.connection_state{Prefix.pending origin})
  (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) : GTot prop =
  Prefix.receipt origin 0 fuel last after history final_history steps /\
  (if fuel < 2 then True
   else exists middle.
     Flight.completion_receipt flight (Prefix.state origin 2) after history final_history
       (remaining fuel steps) (fuel-2) last middle)

private let rec room_append (left right:list HT.step)
  : Lemma
      (requires F.network_room (L.append left right))
      (ensures F.network_room right)
      (decreases left)
  =
  match left with
  | [] -> ()
  | _::rest -> room_append rest right

let from_stream (flight:Flight.server_flight) (origin:CS.connection_state{Prefix.pending origin})
  (after:CS.connection_state) (history final_history:RT.trace)
  (received:B.bytes) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  (capacity:nat{58 <= capacity}) (alg:C.aead_alg) (traffic:C.secret)
  : Lemma
      (requires origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        origin.cs_model.model_handshake.hs_transcript == flight.hello /\
        CS.negotiated_aead_alg origin.cs_model.model_handshake == alg /\
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret == traffic /\
        HT.follows origin after history final_history steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.output_capacity capacity steps /\
        (2 <= fuel ==>
          History.bytes_exact_prefix (HT.received received steps)
            (B.append origin.cs_wire_log.raw_received (Stream.wire_prefix flight alg traffic 4))))
      (ensures receipt flight origin after history final_history steps fuel last)
  =
  Prefix.extract origin fuel last after history final_history steps;
  let count = Prefix.rounds 0 fuel in
  if fuel >= 2 then (
    assert (count == 2);
    assert (Prefix.receipt origin 0 fuel last after history final_history steps);
    let front, rest = cut fuel steps in
    assert (steps == L.append front rest /\
      Prefix.local_only front /\
      HT.follows (Prefix.state origin 2) after history final_history rest /\
      Workflow.replay_status (fuel-2) after rest == Some last);
    Prefix.reads_unchanged received front;
    HT.reads_append received front rest;
    F.capacity_room capacity steps;
    room_append front rest;
    Prefix.state_frame origin 2;
    Stream.installed_state flight origin;
    Peer.causal_from_received flight alg traffic origin.cs_wire_log.raw_received received rest;
    Stream.receive_workflow flight alg traffic origin.cs_wire_log.raw_received
      (Prefix.state origin 2) after history final_history rest (fuel-2) last;
    assert (remaining fuel steps == rest)
  )

let actual (flight:Flight.server_flight) (origin:CS.connection_state{Prefix.pending origin})
  (after:CS.connection_state) (history final_history:RT.trace)
  (received:B.bytes) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  (capacity:nat{58 <= capacity}) (signer:Signing.functions) (sample:option Signing.nonce)
  (alg:C.aead_alg) (traffic:C.secret) (server_fuel:nat)
  (ready:Write.gate) (write:Write.writer) (index:nat) (server_steps:list LT.step) (terminal:Write.status)
  : Lemma
      (requires origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        origin.cs_model.model_handshake.hs_transcript == flight.hello /\
        CS.negotiated_aead_alg origin.cs_model.model_handshake == alg /\
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret == traffic /\
        HT.follows origin after history final_history steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.output_capacity capacity steps /\
        (2 <= fuel ==>
          Peer.signing_matches flight signer 4096 sample traffic /\
          Write.server_checked_commands server_fuel ready write index (E.from_bytes origin.cs_wire_log.raw_received)
            (Replay.commands flight.certificate_chain signer 4096 sample alg 0 flight.hello traffic)
            server_steps terminal /\
          History.bytes_exact_prefix (HT.received received steps) (LT.sent origin.cs_wire_log.raw_received server_steps)))
      (ensures receipt flight origin after history final_history steps fuel last)
  =
  if fuel >= 2 then (
    let initial = origin.cs_wire_log.raw_received in
    let commands = Replay.commands flight.certificate_chain signer 4096 sample alg 0 flight.hello traffic in
    let full = B.append initial (Stream.wire_prefix flight alg traffic 4) in
    E.bytes_inverse initial;
    Transport.server_prefix server_fuel ready write index (E.from_bytes initial) commands server_steps terminal;
    Peer.commands_prefix flight signer 4096 sample alg traffic;
    Transport.prefix_prepend initial (Write.wire commands) (Stream.wire_prefix flight alg traffic 4);
    Transport.prefix_transitive (LT.sent initial server_steps) (B.append initial (Write.wire commands)) full;
    Transport.prefix_transitive (HT.received received steps) (LT.sent initial server_steps) full
  );
  from_stream flight origin after history final_history received steps fuel last capacity alg traffic
