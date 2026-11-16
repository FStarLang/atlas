module Atlas.KeySchedule.ServerLocalPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module Local = TLS13.Impl.Server.Driver.BufferedLocal
module Schedule = TLS13.Impl.Server.Schedule
module Replay = Atlas.KeySchedule.ServerFlightReplay
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module E = Atlas.KeySchedule.Encoding
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module C = TLS13.Crypto.Spec
module Record = TLS13.Record.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec cut_correct budget identity secret before after steps initial_sent initial_received =
  if budget > 0 then
    match steps with
    | [] -> ()
    | step::rest ->
      match step.HT.action with
      | HT.Local status local_steps ->
        assert (HT.step_draws step.HT.action == LT.draws local_steps);
        if status = Local.LocalProcessed then (
          let tail = cut (budget-1) step.HT.after rest in
          cut_correct (budget-1) identity secret step.HT.after after rest
            (LT.sent initial_sent local_steps) initial_received;
          Local.append_execution before step.HT.after tail.middle identity secret
            1 (L.length tail.front) tail.last local_steps tail.local_steps;
          LT.sent_append initial_sent local_steps tail.local_steps;
          assert (HT.draws (step::tail.front) ==
            L.append (LT.draws local_steps) (HT.draws tail.front))
        ) else LP.append_l_nil (LT.draws local_steps)
      | _ -> ()

let ready_action position identity secret step =
  match step.HT.action with
  | HT.StartServer -> ()
  | HT.Local _ _ -> ()
  | HT.Flight _ _ _ -> ()
  | HT.Network _ _ _ _ _ -> ()
  | HT.StoppedRefresh _ _ -> ()

let maximal chain identity secret signer hello epoch alg traffic config budget before after steps =
  cut_correct budget identity secret before after steps B.empty B.empty;
  let part = cut budget before steps in
  if part.last = Local.LocalProcessed && L.length part.front < budget then (
    Replay.prefix_available chain identity secret signer hello epoch alg traffic config
      before part.middle part.local_steps;
    match part.remaining with
    | [] -> ()
    | step::_ -> ready_action (L.length part.local_steps) identity secret step
  )

let rec processed (steps:list HT.step) : prop =
  match steps with
  | [] -> True
  | step::rest ->
    (match step.HT.action with | HT.Local Local.LocalProcessed _ -> processed rest | _ -> False)

let rec cut_processed (budget:nat) (before:CS.connection_state) (steps:list HT.step)
  : Lemma
      (ensures (let part = cut budget before steps in
        part.last == Local.LocalProcessed ==> processed part.front))
      (decreases budget)
  =
  if budget > 0 then match steps with
  | [] -> ()
  | step::rest ->
    (match step.HT.action with
     | HT.Local Local.LocalProcessed _ -> cut_processed (budget-1) step.after rest
     | _ -> ())

let rec replay_processed (fuel:nat) (after:CS.connection_state) (front rest:list HT.step)
  : Lemma
      (requires processed front /\ L.length front <= fuel)
      (ensures Workflow.replay_status fuel after (L.append front rest) ==
        Workflow.replay_status (fuel - L.length front) after rest)
      (decreases front)
  =
  match front with
  | [] -> ()
  | step::tail ->
    match step.HT.action with
    | HT.Local Local.LocalProcessed _ -> replay_processed (fuel-1) after tail rest
    | _ -> ()

let rec cut_ready (chain:Flight.chain) (identity secret:B.bytes)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (epoch:Record.epoch)
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (origin before after:CS.connection_state) (prefix:list LT.step)
  (budget:nat) (steps:list HT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        entry chain hello epoch alg traffic config origin /\
        LT.follows identity secret origin before prefix /\ LT.ordered prefix /\ LT.successful prefix /\
        L.length prefix + budget <= 5 /\
        HT.follows identity secret before after steps /\ HT.ordered steps)
      (ensures (cut budget before steps).last <> Local.LocalNotReady)
      (decreases budget)
  =
  if budget > 0 then (
    Replay.prefix_available chain identity secret signer hello epoch alg traffic config
      origin before prefix;
    match steps with
    | [] -> ()
    | step::rest ->
      ready_action (L.length prefix) identity secret step;
      match step.HT.action with
      | HT.Local Local.LocalProcessed local_steps ->
        LT.append identity secret origin before step.after prefix local_steps;
        LP.append_length prefix local_steps;
        cut_ready chain identity secret signer hello epoch alg traffic config
          origin step.after after (L.append prefix local_steps) (budget-1) rest
      | _ -> ()
  )

let execution chain identity secret signer hello epoch alg traffic config fuel last budget before after steps =
  cut_correct budget identity secret before after steps B.empty B.empty;
  cut_ready chain identity secret signer hello epoch alg traffic config before before after [] budget steps;
  let part = cut budget before steps in
  if part.last = Local.LocalProcessed && L.length part.front < budget then (
    maximal chain identity secret signer hello epoch alg traffic config budget before after steps;
    cut_processed budget before steps;
    replay_processed fuel after part.front part.remaining;
    Replay.prefix_available chain identity secret signer hello epoch alg traffic config
      before part.middle part.local_steps;
    assert (Workflow.replay_status (fuel - L.length part.front) after [] == None)
  )

let observed_prefix chain identity secret signer hello epoch alg traffic config fuel last budget before after steps
    f write index initial =
  execution chain identity secret signer hello epoch alg traffic config fuel last budget before after steps;
  cut_correct budget identity secret before after steps (E.to_bytes initial) B.empty;
  let part = cut budget before steps in
  Sampling.recorded_journal chain identity secret signer hello epoch alg 0 traffic config
    before part.middle f budget part.last write index initial part.local_steps
