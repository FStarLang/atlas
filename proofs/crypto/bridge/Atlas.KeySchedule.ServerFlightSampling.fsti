module Atlas.KeySchedule.ServerFlightSampling

module Replay = Atlas.KeySchedule.ServerFlightReplay
module Write = Atlas.KeySchedule.WriteReplay
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module L = FStar.List.Tot
module LT = TLS13.Impl.Server.LocalTrace
module Local = TLS13.Impl.Server.Driver.BufferedLocal
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Records = Atlas.KeySchedule.Records
module Record = TLS13.Record.Spec

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type callbacks = {
  packets: Replay.builder;
  gates: Replay.readiness_builder
}

type family = option Signing.nonce -> callbacks

let realizes (chain:Flight.chain) (signer:Signing.functions)
  (alg:C.aead_alg) (sequence:nat) (f:family) : prop =
  forall sample.
    Replay.realizes chain signer 4096 sample alg sequence (f sample).packets /\
    Replay.realizes_readiness chain signer sample sequence (f sample).gates

val concrete (chain:Flight.chain) (signer:Signing.functions) (alg:C.aead_alg) (sequence:nat)
  : GTot (f:family{realizes chain signer alg sequence f})

noeq type preparation (fuel:nat) =
  | Stopped : Write.result -> preparation fuel
  | Signing : first:Write.result{first.attempted < fuel} -> preparation fuel

let prepare (f:family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : preparation fuel =
  let ready = Replay.ready_at (f None).gates hello index in
  let commands = Write.prefix 2 ((f None).packets hello traffic) in
  let first = Write.run_checked fuel ready write index initial commands in
  Write.checked_bound fuel ready write index initial commands;
  if first.status <> Write.Finished then Stopped first
  else if first.attempted = fuel then Stopped {first with status=Write.FuelExhausted}
  else if not (ready (index+first.attempted)) then Stopped {first with status=Write.NotReady}
  else Signing first

let finish (f:family) (fuel:nat) (write:Write.writer) (index:nat)
  (hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (first:Write.result{first.attempted < fuel}) (sample:option Signing.nonce) : Write.result =
  let rest = Write.run_checked (fuel-first.attempted)
    (Replay.ready_at (f sample).gates hello index) write (index+first.attempted) first.sent
    (snd (L.splitAt 2 ((f sample).packets hello traffic))) in
  {rest with attempted=first.attempted+rest.attempted}

type outcome = {
  output: Write.result;
  draws: RT.trace
}

let signed (f:family) (fuel:nat) (write:Write.writer) (index:nat)
  (hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (first:Write.result{first.attempted < fuel}) (sample:option Signing.nonce) : outcome =
  {output=finish f fuel write index hello traffic first sample;
   draws=[{RT.width=32; RT.value=sample}]}

let sample_after (rng:Random.source) (history:RT.trace) (f:family) (fuel:nat)
  (write:Write.writer) (index:nat) (hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (first:Write.result{first.attempted < fuel}) : D.dist outcome =
  D.map (signed f fuel write index hello traffic first) (rng history 32)

let run (rng:Random.source) (history:RT.trace) (f:family) (fuel:nat)
  (write:Write.writer) (index:nat) (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : D.dist outcome =
  match prepare f fuel write index initial hello traffic with
  | Stopped output -> D.Return {output; draws=[]}
  | Signing first ->
    sample_after rng history f fuel write index hello traffic first

let observed (f:family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) (sample:option Signing.nonce)
  : outcome =
  match prepare f fuel write index initial hello traffic with
  | Stopped output -> {output; draws=[]}
  | Signing first -> signed f fuel write index hello traffic first sample

val prepared (chain:Flight.chain) (signer:Signing.functions) (alg:C.aead_alg) (sequence:nat)
  (f:family{realizes chain signer alg sequence f})
  (fuel:nat) (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  (hello:TLS.Types.bytes{L.length hello <= 16762}) (traffic:SSProve.Word.word 256)
  (sample:option Signing.nonce)
  : Lemma
      (ensures
        (let expected = Replay.run_checked (f sample).packets (f sample).gates
           fuel write index initial hello traffic in
         match prepare f fuel write index initial hello traffic with
         | Stopped output -> output == expected /\ output.attempted <= 2
         | Signing first -> first.attempted == 2 /\
           (signed f fuel write index hello traffic first sample).output == expected /\
           3 <= expected.attempted))

val exhausted (chain:Flight.chain) (signer:Signing.functions) (alg:C.aead_alg) (sequence:nat)
  (f:family{realizes chain signer alg sequence f})
  (fuel:nat) (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  (hello:TLS.Types.bytes{L.length hello <= 16762}) (traffic:SSProve.Word.word 256)
  (sample:option Signing.nonce)
  : Lemma
      ((observed f fuel write index initial hello traffic sample).output.status == Write.FuelExhausted ==>
        fuel < 5 /\ (observed f fuel write index initial hello traffic sample).output.attempted == fuel)

val journal (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (sample:option Signing.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state) (steps:list LT.step)
  (f:family{realizes chain signer alg sequence f})
  (fuel:nat{fuel <= 5}) (last:Local.local_status)
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Local.execution before after identity secret fuel last steps /\
        Replay.prefix_inputs sample steps /\ Replay.at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello /\
        Write.server_policy write index initial steps)
      (ensures
        (let result = observed f fuel write index initial (E.from_bytes hello) (E.encode traffic) sample in
         E.to_bytes result.output.sent == LT.sent (E.to_bytes initial) steps /\
         result.output.attempted == L.length steps /\
         result.draws == LT.draws steps /\
         result.output.status == Replay.prefix_status fuel
           (L.length (Replay.commands chain signer 4096 sample alg sequence hello traffic)) steps))

val recorded_journal (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state)
  (f:family{realizes chain signer alg sequence f})
  (fuel:nat{fuel <= 5}) (last:Local.local_status)
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  (steps:list LT.step{
    C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
    Local.execution before after identity secret fuel last steps /\ Replay.at_phase 0 before /\
    before.cs_model.model_config.config_server == Some config /\
    config.server_certificate_chain == chain /\
    before.cs_model.model_record.record_write == Records.traffic_state epoch alg sequence traffic /\
    before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
      Some (CS.traffic_key_material_for_secret alg traffic) /\
    before.cs_model.model_handshake.hs_transcript == hello /\
    Write.server_policy write index initial steps})
  : GTot (result:outcome{
      E.to_bytes result.output.sent == LT.sent (E.to_bytes initial) steps /\
      result.output.attempted == L.length steps /\
      result.draws == LT.draws steps /\
      (exists sample.
        Replay.prefix_inputs sample steps /\
        result == observed f fuel write index initial (E.from_bytes hello) (E.encode traffic) sample /\
        result.output.status == Replay.prefix_status fuel
          (L.length (Replay.commands chain signer 4096 sample alg sequence hello traffic)) steps /\
        (result.output.status == Write.Finished ==>
          L.length steps == 5 /\
          (exists signature. Flight.signing_result chain signer 4096 sample hello == Some signature /\
            Replay.completed_state chain hello signature epoch alg sequence traffic before after)))})

val run_refines (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (f:family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent
        (run rng history f fuel write index initial hello traffic)
        (run (Random.ideal_source policy) history f fuel write index initial hello traffic))

val run_normalized (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (f:family) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run rng history f fuel write index initial hello traffic) == 1.0R)
