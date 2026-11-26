module Atlas.KeySchedule.ServerHelloPostHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module K = TLS13.Keys
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Production = Atlas.KeySchedule.ServerHelloProduction
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Server = Atlas.KeySchedule.ServerPostHello
module Flight = Atlas.KeySchedule.ServerFlight
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module RT = TLS13.Crypto.RandomTrace
module ID = FStar.IndefiniteDescription
module ClientFlight = Atlas.KeySchedule.ClientFlight
module Peer = Atlas.KeySchedule.ClientFlightPeer
module Paired = Atlas.KeySchedule.PeerPostHello
module Stream = Atlas.KeySchedule.ClientFlightStream
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type families (chain:Flight.chain) (signer:Signing.functions) =
  alg:C.aead_alg -> GTot (f:Sampling.family{Sampling.realizes chain signer alg 0 f})

let traffic (before:CS.connection_state{Install.pending before}) : GTot C.secret =
  K.server_handshake_traffic_secret
    (Some?.v before.cs_model.model_handshake.hs_keys.ks_handshake_secret)
    (C.sha256 before.cs_model.model_handshake.hs_transcript)

let observed (chain:Flight.chain) (signer:Signing.functions) (f:families chain signer)
  (fuel:nat) (write:Write.writer) (index:nat)
  (before:CS.connection_state{Install.pending before}) (sample:option Signing.nonce)
  : GTot Sampling.outcome =
  Server.observed_application (f (CS.negotiated_aead_alg before.cs_model.model_handshake))
    fuel write index (E.from_bytes before.cs_wire_log.raw_sent)
    (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode (traffic before)) sample

let write_policy (fuel:nat) (steps:list HT.step) (write:Write.writer) (index:nat) : GTot prop =
  if fuel = 0 then True
  else match steps with
  | first::tail ->
    (match first.action with
     | HT.Flight BH.ServerFlightOk _ _ ->
       Write.server_policy write (index+3) (E.from_bytes first.after.cs_wire_log.raw_sent)
         (Server.cut (fuel-1) first.after tail).flight.local_steps
     | _ -> True)
  | [] -> True

let receipt (chain:Flight.chain) (identity secret:B.bytes) (signer:Signing.functions)
  (f:families chain signer) (write:Write.writer) (index:nat)
  (before after:CS.connection_state) (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status)
  : GTot prop =
  Prefix.receipt identity secret before after steps fuel last /\
  (if fuel = 0 then True
   else match steps with
   | first::tail ->
     (match first.action with
      | HT.Flight BH.ServerFlightOk material _ ->
        Production.snapshot before first.after material /\ Install.pending first.after /\
        (exists sample.
          let result = observed chain signer f (fuel-1) write (index+1) first.after sample in
          E.to_bytes result.output.sent == HT.sent before.cs_wire_log.raw_sent steps /\
          HT.draws steps == {RT.width=128; RT.value=Some material}::result.draws /\
          result.output.status <> Write.NotReady /\
          (result.output.status == Write.TransportFailed ==> last == Workflow.HandshakeTransportFailed) /\
          (result.output.status == Write.ProtocolFailed ==> last == Workflow.HandshakeStepFailed) /\
          (result.output.status == Write.FuelExhausted ==> last == Workflow.HandshakeExhausted))
      | _ -> True)
   | [] -> False)

let actual (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer}) (config:CS.server_config)
  (f:families chain signer) (write:Write.writer) (index:nat)
  (before:CS.connection_state{Production.profile before}) (after:CS.connection_state)
  (steps:list HT.step) (received:B.bytes) (fuel:nat) (last:Workflow.handshake_status)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        before.cs_model.model_config.config_server == Some config /\ config.server_certificate_chain == chain /\
        B.length before.cs_model.model_handshake.hs_transcript <= 16640 /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\ write_policy fuel steps write index)
      (ensures receipt chain identity secret signer f write index before after steps fuel last)
  =
  Prefix.extract identity secret before after steps fuel last;
  if fuel > 0 then (
    Prefix.reads_unchanged identity secret received before after steps fuel last;
    match steps with
    | first::tail ->
      (match first.action with
       | HT.Flight BH.ServerFlightOk material _ ->
         Production.state before first.after material BH.ServerFlightOk;
         HT.step_sent_complete identity secret first;
         assert (HT.sent before.cs_wire_log.raw_sent steps == HT.sent first.after.cs_wire_log.raw_sent tail);
         E.bytes_inverse first.after.cs_wire_log.raw_sent;
         let alg = CS.negotiated_aead_alg first.after.cs_model.model_handshake in
         let result = Server.actual_observation chain identity secret signer
           first.after.cs_model.model_handshake.hs_transcript alg (traffic first.after) config
           (fuel-1) last first.after after tail received (f alg) write (index+1)
           (E.from_bytes first.after.cs_wire_log.raw_sent) in
         let sample = ID.indefinite_description_ghost (option Signing.nonce)
           (fun sample -> result == observed chain signer f (fuel-1) write (index+1) first.after sample) in
         assert (HT.draws steps == {RT.width=128; RT.value=Some material}::result.draws);
         FStar.Classical.exists_intro
           (fun sample ->
             let output = observed chain signer f (fuel-1) write (index+1) first.after sample in
             E.to_bytes output.output.sent == HT.sent before.cs_wire_log.raw_sent steps /\
             HT.draws steps == {RT.width=128; RT.value=Some material}::output.draws /\
             output.output.status <> Write.NotReady /\
             (output.output.status == Write.TransportFailed ==> last == Workflow.HandshakeTransportFailed) /\
             (output.output.status == Write.ProtocolFailed ==> last == Workflow.HandshakeStepFailed) /\
             (output.output.status == Write.FuelExhausted ==> last == Workflow.HandshakeExhausted)) sample
       | _ -> ())
    | [] -> false_elim ()
  )

let wire_prefix (template:ClientFlight.server_flight) (identity secret:B.bytes)
  (signer:Signing.functions) (f:families template.certificate_chain signer)
  (first:HT.step{Install.pending first.after})
  (fuel:nat) (write:Write.writer) (index:nat) (sample:option Signing.nonce)
  : Lemma
      (requires HT.valid identity secret first /\ Production.profile first.before /\
        template.hello == first.after.cs_model.model_handshake.hs_transcript /\
        (match first.action with | HT.Flight BH.ServerFlightOk _ _ -> True | _ -> False))
      (ensures
        (match first.action with
         | HT.Flight BH.ServerFlightOk material _ ->
           let alg = CS.negotiated_aead_alg first.after.cs_model.model_handshake in
           let flight = Peer.sampled_flight template signer 4096 sample (traffic first.after) in
           History.bytes_exact_prefix
             (E.to_bytes (observed template.certificate_chain signer f fuel write index first.after sample).output.sent)
             (B.append first.before.cs_wire_log.raw_sent
               (B.append (Wire.packet (Production.message first.before material))
                 (Stream.wire_prefix flight alg (traffic first.after) 4)))
         | _ -> False))
  =
  match first.action with
  | HT.Flight BH.ServerFlightOk material _ ->
    Production.state first.before first.after material BH.ServerFlightOk;
    let alg = CS.negotiated_aead_alg first.after.cs_model.model_handshake in
    let initial = E.from_bytes first.after.cs_wire_log.raw_sent in
    let flight = Peer.sampled_flight template signer 4096 sample (traffic first.after) in
    let output = Server.observed (f alg) fuel write index initial
      (E.from_bytes template.hello) (E.encode (traffic first.after)) sample in
    let same () : Lemma ((Server.with_application fuel output).output.sent == output.output.sent) =
      if output.output.status = Write.Finished then (if fuel <= 7 then () else ()) else () in
    same ();
    assert ((observed template.certificate_chain signer f fuel write index first.after sample).output.sent ==
      output.output.sent);
    Paired.observed_prefix flight signer alg (traffic first.after) (f alg)
      fuel write index initial sample;
    E.bytes_inverse first.after.cs_wire_log.raw_sent;
    let packet = Wire.packet (Production.message first.before material) in
    let protected = Stream.wire_prefix flight alg (traffic first.after) 4 in
    assert (History.bytes_exact_prefix (E.to_bytes output.output.sent)
      (B.append (B.append first.before.cs_wire_log.raw_sent packet) protected));
    Seq.append_assoc first.before.cs_wire_log.raw_sent packet protected;
    Seq.lemma_eq_elim (B.append (B.append first.before.cs_wire_log.raw_sent packet) protected)
      (B.append first.before.cs_wire_log.raw_sent (B.append packet protected))
  | _ -> false_elim ()
