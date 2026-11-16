module Atlas.KeySchedule.ServerPostHello

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module HT = TLS13.Impl.Server.HandshakeTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Prefix = Atlas.KeySchedule.ServerLocalPrefix
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Flight = Atlas.KeySchedule.ServerFlight
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Signing = Atlas.KeySchedule.Signing
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module D = SSProve.Distribution
module L = FStar.List.Tot

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let protected_budget (fuel:nat) : n:nat{n <= 5} =
  if fuel <= 2 then 0 else if fuel - 2 < 5 then fuel - 2 else 5

noeq type slice = {
  installations: Prefix.slice;
  flight: Prefix.slice
}

let cut (fuel:nat) (before:CS.connection_state) (steps:list HT.step) : slice =
  let installations = Prefix.cut (if fuel < 2 then fuel else 2) before steps in
  { installations;
    flight = Prefix.cut (protected_budget fuel) installations.middle installations.remaining }

let front (part:slice) : list HT.step =
  L.append part.installations.front part.flight.front

let with_installations (used:nat) (result:Sampling.outcome) : Sampling.outcome =
  {result with output={result.output with attempted=used+result.output.attempted}}

let stopped (fuel:nat) (initial:TLS.Types.bytes) : Sampling.outcome =
  {output={Write.sent=initial; Write.attempted=fuel; Write.status=Write.FuelExhausted}; draws=[]}

let observed (f:Sampling.family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) (sample:option Signing.nonce)
  : Sampling.outcome =
  if fuel <= 2 then stopped fuel initial
  else with_installations 2
    (Sampling.observed f (protected_budget fuel) write (index+2) initial hello traffic sample)

let run (rng:Random.source) (history:RT.trace)
  (f:Sampling.family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : D.dist Sampling.outcome =
  if fuel <= 2 then D.Return (stopped fuel initial)
  else D.map (with_installations 2)
    (Sampling.run rng history f (protected_budget fuel) write (index+2) initial hello traffic)

val actual (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step)
  (f:Sampling.family{Sampling.realizes chain signer alg 0 f})
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  : Ghost Sampling.outcome
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Install.pending before /\
        before.cs_model.model_config.config_server == Some config /\ config.server_certificate_chain == chain /\
        before.cs_model.model_handshake.hs_transcript == hello /\
        CS.negotiated_aead_alg before.cs_model.model_handshake == alg /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some traffic /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        Workflow.replay_status fuel after steps == Some last /\
        E.to_bytes initial == before.cs_wire_log.raw_sent /\
        Write.server_policy write (index+2) initial (cut fuel before steps).flight.local_steps)
      (ensures (fun result ->
        let part = cut fuel before steps in
        E.to_bytes result.output.sent == HT.sent (E.to_bytes initial) (front part) /\
        result.output.attempted == L.length part.installations.local_steps + L.length part.flight.local_steps /\
        result.draws == HT.draws (front part) /\
        result.output.status <> Write.NotReady /\
        (result.output.status == Write.TransportFailed ==>
          part.flight.remaining == [] /\ last == Workflow.HandshakeTransportFailed) /\
        (result.output.status == Write.ProtocolFailed ==>
          part.flight.remaining == [] /\ last == Workflow.HandshakeStepFailed) /\
        (result.output.status == Write.FuelExhausted ==>
          part.flight.remaining == [] /\ last == Workflow.HandshakeExhausted) /\
        (result.output.status == Write.Finished ==>
          fuel >= 7 /\ result.output.attempted == 7 /\
          Install.application_pending part.flight.middle /\
          part.flight.middle.cs_model.model_handshake.hs_keys.ks_master_secret ==
            before.cs_model.model_handshake.hs_keys.ks_master_secret /\
          HT.follows identity secret part.flight.middle after part.flight.remaining /\
          HT.ordered part.flight.remaining /\
          (if fuel >= 7 then Workflow.replay_status (fuel-7) after part.flight.remaining == Some last else False)) /\
        (fuel <= 2 ==> last == Workflow.HandshakeExhausted /\ part.flight.remaining == []) /\
        (exists sample.
          result == observed f fuel write index initial (E.from_bytes hello) (E.encode traffic) sample /\
          (fuel > 2 ==>
            Replay.prefix_inputs sample part.flight.local_steps /\
            result.output.status == Replay.prefix_status (protected_budget fuel)
              (L.length (Replay.commands chain signer 4096 sample alg 0 hello traffic)) part.flight.local_steps /\
            (result.output.status == Write.Finished ==>
              exists signature. Flight.signing_result chain signer 4096 sample hello == Some signature /\
                Replay.completed_state chain hello signature (CS.traffic_record_epoch CS.TrafficHandshake)
                  alg 0 traffic part.installations.middle part.flight.middle)))))

val run_refines (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (f:Sampling.family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (run rng history f fuel write index initial hello traffic)
        (run (Random.ideal_source policy) history f fuel write index initial hello traffic))

val run_normalized (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (f:Sampling.family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run rng history f fuel write index initial hello traffic) == 1.0R)
