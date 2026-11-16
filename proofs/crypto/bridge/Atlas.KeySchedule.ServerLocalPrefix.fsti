module Atlas.KeySchedule.ServerLocalPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module Local = TLS13.Impl.Server.Driver.BufferedLocal
module Schedule = TLS13.Impl.Server.Schedule
module Replay = Atlas.KeySchedule.ServerFlightReplay
module L = FStar.List.Tot
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Records = Atlas.KeySchedule.Records
module Record = TLS13.Record.Spec
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module Write = Atlas.KeySchedule.WriteReplay
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type slice = {
  front:list HT.step;
  local_steps:list LT.step;
  remaining:list HT.step;
  middle:CS.connection_state;
  last:Local.local_status
}

let empty (before:CS.connection_state) (steps:list HT.step) : slice =
  {front=[]; local_steps=[]; remaining=steps; middle=before; last=Local.LocalProcessed}

let rec cut (budget:nat) (before:CS.connection_state) (steps:list HT.step)
  : Tot slice (decreases budget) =
  if budget = 0 then empty before steps
  else match steps with
  | [] -> empty before steps
  | step::rest ->
    match step.action with
    | HT.Local status local_steps ->
      if status = Local.LocalProcessed then
        let tail = cut (budget-1) step.after rest in
        {tail with front=step::tail.front; local_steps=L.append local_steps tail.local_steps}
      else
        {front=[step]; local_steps; remaining=rest; middle=step.after; last=status}
    | _ -> empty before steps

val cut_correct (budget:nat) (identity secret:B.bytes)
  (before after:CS.connection_state) (steps:list HT.step) (initial_sent initial_received:B.bytes)
  : Lemma
      (requires HT.follows identity secret before after steps /\ HT.ordered steps)
      (ensures
        (let part = cut budget before steps in
         steps == L.append part.front part.remaining /\
         L.length part.front <= budget /\
         Local.execution before part.middle identity secret (L.length part.front) part.last part.local_steps /\
         HT.follows identity secret part.middle after part.remaining /\ HT.ordered part.remaining /\
         HT.draws part.front == LT.draws part.local_steps /\
         HT.sent initial_sent part.front == LT.sent initial_sent part.local_steps /\
         HT.received initial_received part.front == initial_received /\
         (part.last == Local.LocalProcessed /\ L.length part.front < budget ==>
           (match part.remaining with | [] -> True | next::_ -> not (HT.Local? next.action)))))
      (decreases budget)

val cut_reads (budget:nat) (before:CS.connection_state) (steps:list HT.step) (received:B.bytes)
  : Lemma
      (requires HT.reads_from received steps)
      (ensures HT.reads_from received (cut budget before steps).remaining)
      (decreases budget)

val ready_action (position:Replay.phase) (identity secret:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid identity secret step /\ Replay.at_phase position step.before /\
        Schedule.flight_available step.before)
      (ensures
        (match step.action with
         | HT.Local status _ -> status <> Local.LocalNotReady
         | _ -> False))

let entry (chain:Flight.chain) (hello:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config) (before:CS.connection_state) : prop =
  Replay.at_phase 0 before /\
  before.cs_model.model_config.config_server == Some config /\
  config.server_certificate_chain == chain /\
  before.cs_model.model_record.record_write == Records.traffic_state epoch alg 0 traffic /\
  before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
    Some (CS.traffic_key_material_for_secret alg traffic) /\
  before.cs_model.model_handshake.hs_transcript == hello

val maximal (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (epoch:Record.epoch)
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (budget:nat{budget <= 5}) (before after:CS.connection_state) (steps:list HT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        entry chain hello epoch alg traffic config before)
      (ensures
        (let part = cut budget before steps in
         part.last == Local.LocalProcessed /\ L.length part.front < budget ==> part.remaining == []))

val execution (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (epoch:Record.epoch)
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (fuel:nat) (last:Workflow.handshake_status) (budget:nat{budget <= 5 /\ budget <= fuel})
  (before after:CS.connection_state) (steps:list HT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        Workflow.replay_status fuel after steps == Some last /\
        entry chain hello epoch alg traffic config before)
      (ensures
        (let part = cut budget before steps in
         part.last <> Local.LocalNotReady /\
         Local.execution before part.middle identity secret budget part.last part.local_steps))

val terminal (fuel:nat) (budget:nat{budget <= fuel}) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step)
  : Lemma
      (requires HT.ordered steps /\ Workflow.replay_status fuel after steps == Some last)
      (ensures
        (let part = cut budget before steps in
         part.last <> Local.LocalProcessed /\ part.last <> Local.LocalNotReady ==>
           part.remaining == [] /\
           last == (if part.last == Local.LocalTransportFailed
             then Workflow.HandshakeTransportFailed else Workflow.HandshakeStepFailed)))
      (decreases budget)

val observed_prefix (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (epoch:Record.epoch)
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (fuel:nat) (last:Workflow.handshake_status) (budget:nat{budget <= 5 /\ budget <= fuel})
  (before after:CS.connection_state) (steps:list HT.step)
  (f:Sampling.family{Sampling.realizes chain signer alg 0 f})
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  : Ghost Sampling.outcome
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        Workflow.replay_status fuel after steps == Some last /\
        entry chain hello epoch alg traffic config before /\
        Write.server_policy write index initial (cut budget before steps).local_steps)
      (ensures (fun result ->
        let part = cut budget before steps in
        E.to_bytes result.output.sent == HT.sent (E.to_bytes initial) part.front /\
        result.output.attempted == L.length part.local_steps /\
        result.draws == HT.draws part.front /\
        result.output.status <> Write.NotReady /\
        (result.output.status == Write.TransportFailed ==>
          part.remaining == [] /\ last == Workflow.HandshakeTransportFailed) /\
        (result.output.status == Write.ProtocolFailed ==>
          part.remaining == [] /\ last == Workflow.HandshakeStepFailed) /\
        (result.output.status == Write.FuelExhausted ==>
          budget < 5 /\ (budget == fuel ==> part.remaining == [] /\ last == Workflow.HandshakeExhausted)) /\
        (result.output.status == Write.Finished ==>
          budget == 5 /\ L.length part.local_steps == 5 /\ L.length part.front == 5 /\
          part.last == Local.LocalProcessed /\
          HT.follows identity secret part.middle after part.remaining /\ HT.ordered part.remaining /\
          Workflow.replay_status (fuel-budget) after part.remaining == Some last) /\
        (exists sample.
          Replay.prefix_inputs sample part.local_steps /\
          result == Sampling.observed f budget write index initial
            (E.from_bytes hello) (E.encode traffic) sample /\
          result.output.status == Replay.prefix_status budget
            (L.length (Replay.commands chain signer 4096 sample alg 0 hello traffic)) part.local_steps /\
          (result.output.status == Write.Finished ==>
            exists signature. Flight.signing_result chain signer 4096 sample hello == Some signature /\
              Replay.completed_state chain hello signature epoch alg 0 traffic before part.middle))))
