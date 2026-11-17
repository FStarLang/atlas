module Atlas.KeySchedule.ServerPostHello

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Prefix = Atlas.KeySchedule.ServerLocalPrefix
module InstallPrefix = Atlas.KeySchedule.ServerInstallationPrefix
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Random = Atlas.KeySchedule.RandomTrace
module E = Atlas.KeySchedule.Encoding
module D = SSProve.Distribution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Flight = Atlas.KeySchedule.ServerFlight
module Write = Atlas.KeySchedule.WriteReplay
module ID = FStar.IndefiniteDescription
module K = TLS13.Keys
module C = TLS13.Crypto.Spec
module Await = Atlas.KeySchedule.ServerAwaitFinished

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let zero_fuel (after:CS.connection_state) (steps:list HT.step) (last:Workflow.handshake_status)
  : Lemma
      (requires Workflow.replay_status 0 after steps == Some last)
      (ensures steps == [] /\ last == Workflow.HandshakeExhausted)
  = match steps with | [] -> () | _ -> ()

let rec draws_append (left right:list HT.step)
  : Lemma (HT.draws (L.append left right) == L.append (HT.draws left) (HT.draws right))
      (decreases left)
  =
  match left with
  | [] -> ()
  | step::rest ->
    draws_append rest right;
    LP.append_assoc (HT.step_draws step.action) (HT.draws rest) (HT.draws right)

let reader_frame (origin before after:CS.connection_state)
  : Lemma
      (requires Install.handshake_reader origin before /\
        after.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
        after.cs_model.model_record.record_read == before.cs_model.model_record.record_read)
      (ensures Install.handshake_reader origin after)
  = ()

let actual chain identity secret signer hello alg traffic config fuel last before after steps
    f write index initial =
  InstallPrefix.extract identity secret traffic fuel last before after steps;
  let part = cut fuel before steps in
  HT.sent_append (E.to_bytes initial) part.installations.front part.flight.front;
  draws_append part.installations.front part.flight.front;
  if fuel <= 2 then (
    zero_fuel after part.installations.remaining last;
    stopped fuel initial
  ) else (
    assert (Prefix.entry chain hello (CS.traffic_record_epoch CS.TrafficHandshake) alg traffic config
      part.installations.middle);
    let result = Prefix.observed_prefix chain identity secret signer hello
      (CS.traffic_record_epoch CS.TrafficHandshake) alg traffic config
      (fuel-2) last (protected_budget fuel) part.installations.middle after part.installations.remaining
      f write (index+2) initial in
    if result.output.status = Write.Finished then (
      let signature = ID.indefinite_description_ghost Flight.signature
        (fun signature -> Replay.completed_state chain hello signature
          (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 traffic
          part.installations.middle part.flight.middle) in
      Install.completed_pending chain hello signature (CS.traffic_record_epoch CS.TrafficHandshake)
        alg 0 traffic part.installations.middle part.flight.middle;
      reader_frame before part.installations.middle part.flight.middle
    );
    with_installations 2 result
  )

let run_refines rng policy history f fuel write index initial hello traffic =
  if fuel > 2 then (
    Sampling.run_refines rng policy history f (protected_budget fuel) write (index+2) initial hello traffic;
    let actual = Sampling.run rng history f (protected_budget fuel) write (index+2) initial hello traffic in
    let ideal = Sampling.run (Random.ideal_source policy) history f (protected_budget fuel)
      write (index+2) initial hello traffic in
    let law (test:Sampling.outcome -> Tot real)
      : Lemma (D.expect (run rng history f fuel write index initial hello traffic) test ==
          D.expect (run (Random.ideal_source policy) history f fuel write index initial hello traffic) test) =
      let observe (result:Sampling.outcome) : Tot real = test (with_installations 2 result) in
      D.expect_map_as actual (with_installations 2) test observe;
      D.expect_map_as ideal (with_installations 2) test observe in
    FStar.Classical.forall_intro law
  )

let run_normalized rng policy history f fuel write index initial hello traffic =
  if fuel > 2 then (
    Sampling.run_normalized rng policy history f (protected_budget fuel) write (index+2) initial hello traffic;
    D.expect_map_as
      (Sampling.run rng history f (protected_budget fuel) write (index+2) initial hello traffic)
      (with_installations 2) (fun _ -> 1.0R) (fun _ -> 1.0R)
  )

let actual_application chain identity secret signer hello alg traffic config fuel last before after steps
    f write index initial =
  let result = actual chain identity secret signer hello alg traffic config fuel last before after steps
    f write index initial in
  let part = cut fuel before steps in
  let app = application_cut fuel before steps in
  HT.sent_append (E.to_bytes initial) (front part) app.front;
  draws_append (front part) app.front;
  if result.output.status = Write.Finished then (
    let remaining_fuel = if fuel <= 7 then 0 else fuel-7 in
    let application = K.server_application_traffic_secret
      (Some?.v before.cs_model.model_handshake.hs_keys.ks_master_secret)
      (C.sha256 part.flight.middle.cs_model.model_handshake.hs_transcript) in
    InstallPrefix.application identity secret application remaining_fuel last part.flight.middle after
      part.flight.remaining (E.to_bytes result.output.sent);
    reader_frame before part.flight.middle app.middle
  ) else (
    assert (part.flight.remaining == []);
    assert (app.front == [] /\ app.local_steps == [] /\ app.remaining == [])
  );
  with_application fuel result

let run_application_refines rng policy history f fuel write index initial hello traffic =
  run_refines rng policy history f fuel write index initial hello traffic;
  let concrete = run rng history f fuel write index initial hello traffic in
  let ideal = run (Random.ideal_source policy) history f fuel write index initial hello traffic in
  let law (test:Sampling.outcome -> Tot real)
    : Lemma (D.expect (run_application rng history f fuel write index initial hello traffic) test ==
        D.expect (run_application (Random.ideal_source policy) history f fuel write index initial hello traffic) test) =
    let observe (result:Sampling.outcome) : Tot real = test (with_application fuel result) in
    D.expect_map_as concrete (with_application fuel) test observe;
    D.expect_map_as ideal (with_application fuel) test observe in
  FStar.Classical.forall_intro law

let run_application_normalized rng policy history f fuel write index initial hello traffic =
  run_normalized rng policy history f fuel write index initial hello traffic;
  D.expect_map_as
    (run rng history f fuel write index initial hello traffic)
    (with_application fuel) (fun _ -> 1.0R) (fun _ -> 1.0R)

let application_reads fuel before steps received =
  let part = cut fuel before steps in
  Prefix.cut_reads (if fuel < 2 then fuel else 2) before steps received;
  Prefix.cut_reads (protected_budget fuel) part.installations.middle part.installations.remaining received;
  Prefix.cut_reads (if fuel <= 7 then 0 else 1) part.flight.middle part.flight.remaining received

let application_partition (identity secret:B.bytes) (fuel:nat)
  (before after:CS.connection_state) (steps:list HT.step)
  : Lemma
      (requires HT.follows identity secret before after steps /\ HT.ordered steps)
      (ensures steps == L.append (application_front fuel before steps)
        (application_cut fuel before steps).remaining)
  =
  let part = cut fuel before steps in
  let app = application_cut fuel before steps in
  Prefix.cut_correct (if fuel < 2 then fuel else 2) identity secret before after steps B.empty B.empty;
  Prefix.cut_correct (protected_budget fuel) identity secret part.installations.middle after
    part.installations.remaining B.empty B.empty;
  Prefix.cut_correct (if fuel <= 7 then 0 else 1) identity secret part.flight.middle after
    part.flight.remaining B.empty B.empty;
  LP.append_assoc part.installations.front part.flight.front (L.append app.front app.remaining);
  LP.append_assoc (front part) app.front app.remaining

let actual_observation chain identity secret signer hello alg traffic config fuel last before after steps received
    f write index initial =
  let result = actual_application chain identity secret signer hello alg traffic config
    fuel last before after steps f write index initial in
  let app = application_cut fuel before steps in
  application_partition identity secret fuel before after steps;
  application_reads fuel before steps received;
  if result.output.status = Write.Finished then
    Await.silent identity secret (fuel-8) last app.middle after app.remaining
      received (E.to_bytes result.output.sent);
  HT.sent_append (E.to_bytes initial) (application_front fuel before steps) app.remaining;
  draws_append (application_front fuel before steps) app.remaining;
  LP.append_l_nil result.draws;
  result

let completed chain identity secret signer hello alg traffic config fuel before after steps received
    f write index initial =
  let result = actual_application chain identity secret signer hello alg traffic config
    fuel Workflow.HandshakeOk before after steps f write index initial in
  match result.output.status with
  | Write.Finished ->
    let app = application_cut fuel before steps in
    application_reads fuel before steps received;
    let fin = Await.completed identity secret (fuel-8) app.middle after app.remaining received in
    assert (fuel >= 10);
    application_partition identity secret fuel before after steps;
    draws_append (application_front fuel before steps) app.remaining;
    LP.append_l_nil (HT.draws (application_front fuel before steps));
    result, fin
  | _ -> false_elim ()
