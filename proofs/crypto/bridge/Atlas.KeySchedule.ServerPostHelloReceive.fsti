module Atlas.KeySchedule.ServerPostHelloReceive

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module DS = TLS13.Impl.Server.Driver.State
module Post = Atlas.KeySchedule.ServerPostHello
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Flight = Atlas.KeySchedule.ServerFlight
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module Read = Atlas.KeySchedule.ReadReplay
module Decode = Atlas.KeySchedule.RecordRead
module Finished = Atlas.KeySchedule.Finished
module Receive = Atlas.KeySchedule.ServerReceive
module Input = Atlas.KeySchedule.ServerInput
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module SZ = FStar.SizeT
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module D = SSProve.Distribution

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let transcript_bound : nat = 16762 + Flight.suffix_bound + 36

let transcript (suffix:Flight.samples) (finished:Finished.builder)
  (hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) (sample:option Signing.nonce)
  : option TLS.Types.bytes =
  match suffix sample hello with
  | None -> None
  | Some bytes ->
    Some (finished (E.from_bytes (B.append (E.to_bytes hello) (E.to_bytes bytes))) traffic)

type result = {
  flight: Sampling.outcome;
  input: Receive.result
}

let observed (f:Sampling.family) (suffix:Flight.samples) (finished:Finished.builder)
  (fuel read_fuel:nat) (write:Write.writer) (write_index:nat)
  (more:Read.classifier) (read:Read.reader) (read_index:nat) (decode:Decode.message_decoder)
  (finished_seen:bool) (sent hello received pending:TLS.Types.bytes)
  (server client:TLS.Secrets.secret) (sample:option Signing.nonce) : result =
  let flight = Post.observed_application f fuel write write_index sent hello server sample in
  let stop status =
    {flight; input={Receive.status=status; Receive.received=received; Receive.pending=pending; Receive.reads=[]}} in
  match flight.output.status with
  | Write.TransportFailed -> stop Workflow.HandshakeTransportFailed
  | Write.FuelExhausted -> stop Workflow.HandshakeExhausted
  | Write.Finished ->
    if fuel < 8 then stop Workflow.HandshakeStepFailed
    else
      (match transcript suffix finished hello server sample with
       | None -> stop Workflow.HandshakeStepFailed
       | Some transcript ->
         let state = {Input.finished_seen; Input.master_present=true; Input.application_present=true} in
         {flight; input=Receive.run (fuel-8) read_fuel more read read_index decode finished
           state 0 transcript client received pending})
  | _ -> stop Workflow.HandshakeStepFailed

let needs_draw (f:Sampling.family) (fuel:nat) (write:Write.writer) (index:nat)
  (sent hello:TLS.Types.bytes) (server:TLS.Secrets.secret) : bool =
  fuel > 2 && Sampling.Signing? (Sampling.prepare f (Post.protected_budget fuel)
    write (index+2) sent hello server)

let run (rng:Random.source) (history:RT.trace)
  (f:Sampling.family) (suffix:Flight.samples) (finished:Finished.builder)
  (fuel read_fuel:nat) (write:Write.writer) (write_index:nat)
  (more:Read.classifier) (read:Read.reader) (read_index:nat) (decode:Decode.message_decoder)
  (finished_seen:bool) (sent hello received pending:TLS.Types.bytes)
  (server client:TLS.Secrets.secret) : D.dist result =
  let observe = observed f suffix finished fuel read_fuel write write_index more read read_index
    decode finished_seen sent hello received pending server client in
  if needs_draw f fuel write write_index sent hello server
  then D.map observe (rng history 32)
  else D.Return (observe None)

val unsampled (f:Sampling.family) (suffix:Flight.samples) (finished:Finished.builder)
  (fuel read_fuel:nat) (write:Write.writer) (write_index:nat)
  (more:Read.classifier) (read:Read.reader) (read_index:nat) (decode:Decode.message_decoder)
  (finished_seen:bool) (sent hello received pending:TLS.Types.bytes)
  (server client:TLS.Secrets.secret) (sample:option Signing.nonce)
  : Lemma
      (requires not (needs_draw f fuel write write_index sent hello server))
      (ensures observed f suffix finished fuel read_fuel write write_index more read read_index
        decode finished_seen sent hello received pending server client sample ==
        observed f suffix finished fuel read_fuel write write_index more read read_index
          decode finished_seen sent hello received pending server client None)

val transcript_correspondence (chain:Flight.chain) (signer:Signing.functions)
  (suffix:Flight.samples{Flight.sample_realizes chain signer 4096 suffix})
  (limit:nat{transcript_bound <= limit}) (finished:Finished.builder{Finished.realizes limit finished})
  (hello:B.bytes{B.length hello <= 16762}) (traffic:C.secret)
  (sample:option Signing.nonce) (signature:Flight.signature)
  : Lemma
      (requires Flight.signing_result chain signer 4096 sample hello == Some signature)
      (ensures
        transcript suffix finished (E.from_bytes hello) (E.encode traffic) sample ==
          Some (E.from_bytes (Finished.append (B.append hello (Flight.suffix chain signature)) traffic)) /\
        B.length (Finished.append (B.append hello (Flight.suffix chain signature)) traffic) <= transcript_bound)

val actual (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (alg:C.aead_alg) (server client:C.secret)
  (config:CS.server_config) (fuel read_fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step)
  (f:Sampling.family{Sampling.realizes chain signer alg 0 f})
  (suffix:Flight.samples{Flight.sample_realizes chain signer 4096 suffix})
  (input_limit:nat{SZ.v DS.driver_rx_capacity <= input_limit})
  (transcript_limit:nat{transcript_bound <= transcript_limit})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (write:Write.writer) (write_index:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (read_index:nat)
  (decode:Decode.message_decoder{Decode.message_realizes input_limit alg 0 decode})
  (sent received pending:TLS.Types.bytes)
  : Ghost result
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Install.pending before /\
        before.cs_model.model_config.config_server == Some config /\ config.server_certificate_chain == chain /\
        before.cs_model.model_handshake.hs_transcript == hello /\
        CS.negotiated_aead_alg before.cs_model.model_handshake == alg /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some server /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficRead == Some client /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        HT.reads_from (E.to_bytes received) steps /\
        Workflow.replay_status fuel after steps == Some last /\ Workflow.read_budget read_fuel steps /\
        E.to_bytes sent == before.cs_wire_log.raw_sent /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes pending) /\
        Write.server_policy write (write_index+2) sent (Post.cut fuel before steps).flight.local_steps /\
        Receive.policy read read_index steps)
      (ensures (fun result ->
        result.input.status == last /\
        E.to_bytes result.flight.output.sent == HT.sent (E.to_bytes sent) steps /\
        E.to_bytes result.input.received == HT.received (E.to_bytes received) steps /\
        result.input.reads == Receive.observations steps /\
        result.flight.draws == HT.draws steps /\
        (exists sample. result == observed f suffix finished fuel read_fuel write write_index
          more read read_index decode (Some? before.cs_model.model_handshake.hs_client_finished)
          sent (E.from_bytes hello) received pending (E.encode server) (E.encode client) sample)))

val run_refines (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (f:Sampling.family) (suffix:Flight.samples) (finished:Finished.builder)
  (fuel read_fuel:nat) (write:Write.writer) (write_index:nat)
  (more:Read.classifier) (read:Read.reader) (read_index:nat) (decode:Decode.message_decoder)
  (finished_seen:bool) (sent hello received pending:TLS.Types.bytes)
  (server client:TLS.Secrets.secret)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent
        (run rng history f suffix finished fuel read_fuel write write_index more read read_index
          decode finished_seen sent hello received pending server client)
        (run (Random.ideal_source policy) history f suffix finished fuel read_fuel write write_index
          more read read_index decode finished_seen sent hello received pending server client))

val run_normalized (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (f:Sampling.family) (suffix:Flight.samples) (finished:Finished.builder)
  (fuel read_fuel:nat) (write:Write.writer) (write_index:nat)
  (more:Read.classifier) (read:Read.reader) (read_index:nat) (decode:Decode.message_decoder)
  (finished_seen:bool) (sent hello received pending:TLS.Types.bytes)
  (server client:TLS.Secrets.secret)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run rng history f suffix finished fuel read_fuel write write_index
        more read read_index decode finished_seen sent hello received pending server client) == 1.0R)
