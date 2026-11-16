module Atlas.KeySchedule.ServerPostHelloReceive

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Local = TLS13.Impl.Server.Driver.BufferedLocal
module Prefix = Atlas.KeySchedule.ServerLocalPrefix
module Post = Atlas.KeySchedule.ServerPostHello
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Receive = Atlas.KeySchedule.ServerReceive
module Input = Atlas.KeySchedule.ServerInput
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module Finished = Atlas.KeySchedule.Finished
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription
module Random = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module Entropy = Atlas.KeySchedule.Entropy
module RT = TLS13.Crypto.RandomTrace

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let stopped_status (f:Sampling.family) (fuel:nat) (write:Write.writer) (index:nat)
  (sent hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma
      (match Sampling.prepare f fuel write index sent hello traffic with
       | Sampling.Stopped output -> output.status <> Write.Finished
       | _ -> True)
  = ()

let unsampled f suffix finished fuel read_fuel write write_index more read read_index decode
    finished_seen sent hello received pending server client sample =
  if fuel > 2 then
    stopped_status f (Post.protected_budget fuel) write (write_index+2) sent hello server

let transcript_correspondence chain signer suffix limit finished hello traffic sample signature =
  E.bytes_inverse hello;
  Flight.length chain signature;
  let signed = B.append hello (Flight.suffix chain signature) in
  assert (Flight.evaluate chain signer 4096 sample hello == Some (Flight.suffix chain signature));
  assert (Some? (suffix sample (E.from_bytes hello)));
  let bytes = Some?.v (suffix sample (E.from_bytes hello)) in
  assert (E.to_bytes bytes == Flight.suffix chain signature);
  Finished.correspondence limit finished signed traffic;
  Finished.length signed traffic;
  E.bytes_roundtrip (finished (E.from_bytes signed) (E.encode traffic))

let rec cut_inputs (budget:nat) (before:CS.connection_state) (steps:list HT.step)
  (read_fuel:nat) (read:Read.reader) (index:nat) (received:B.bytes)
  : Lemma
      (let part = Prefix.cut budget before steps in
       (Workflow.read_budget read_fuel steps ==> Workflow.read_budget read_fuel part.remaining) /\
       (Receive.policy read index steps ==> Receive.policy read index part.remaining) /\
       Receive.observations steps == Receive.observations part.remaining /\
       HT.received received steps == HT.received received part.remaining)
      (decreases budget)
  =
  if budget > 0 then (
    match steps with
    | [] -> ()
    | step::rest ->
      match step.action with
      | HT.Local status _ ->
        if status = Local.LocalProcessed then
          cut_inputs (budget-1) step.after rest read_fuel read index received
      | _ -> ()
  )

let application_inputs (fuel:nat) (before:CS.connection_state) (steps:list HT.step)
  (read_fuel:nat) (read:Read.reader) (index:nat) (received:B.bytes)
  : Lemma
      (let remaining = (Post.application_cut fuel before steps).remaining in
       (Workflow.read_budget read_fuel steps ==> Workflow.read_budget read_fuel remaining) /\
       (Receive.policy read index steps ==> Receive.policy read index remaining) /\
       Receive.observations steps == Receive.observations remaining /\
       HT.received received steps == HT.received received remaining)
  =
  let part = Post.cut fuel before steps in
  cut_inputs (if fuel < 2 then fuel else 2) before steps read_fuel read index received;
  cut_inputs (Post.protected_budget fuel) part.installations.middle part.installations.remaining
    read_fuel read index received;
  cut_inputs (if fuel <= 7 then 0 else 1) part.flight.middle part.flight.remaining
    read_fuel read index received

let actual chain identity secret signer hello alg server client config fuel read_fuel last before after steps
    f suffix input_limit transcript_limit finished write write_index more read read_index decode
    sent received pending =
  let flight = Post.actual_application chain identity secret signer hello alg server config fuel last
    before after steps f write write_index sent in
  let part = Post.cut fuel before steps in
  let app = Post.application_cut fuel before steps in
  let sample = ID.indefinite_description_ghost (option Signing.nonce)
    (fun sample ->
      flight == Post.observed_application f fuel write write_index sent (E.from_bytes hello) (E.encode server) sample /\
      (flight.output.status == Write.Finished ==>
        exists signature. Flight.signing_result chain signer 4096 sample hello == Some signature /\
          Replay.completed_state chain hello signature (CS.traffic_record_epoch CS.TrafficHandshake)
            alg 0 server part.installations.middle part.flight.middle)) in
  let result = observed f suffix finished fuel read_fuel write write_index more read read_index decode
    (Some? before.cs_model.model_handshake.hs_client_finished) sent (E.from_bytes hello) received pending
    (E.encode server) (E.encode client) sample in
  application_inputs fuel before steps read_fuel read read_index (E.to_bytes received);
  Post.application_partition identity secret fuel before after steps;
  Post.draws_append (Post.application_front fuel before steps) app.remaining;
  HT.sent_append (E.to_bytes sent) (Post.application_front fuel before steps) app.remaining;
  if flight.output.status = Write.Finished then (
    let signature = ID.indefinite_description_ghost Flight.signature
      (fun signature -> Flight.signing_result chain signer 4096 sample hello == Some signature /\
        Replay.completed_state chain hello signature (CS.traffic_record_epoch CS.TrafficHandshake)
          alg 0 server part.installations.middle part.flight.middle) in
    transcript_correspondence chain signer suffix transcript_limit finished hello server sample signature;
    reveal_opaque (`%Replay.completed_state) Replay.completed_state;
    assert (transcript suffix finished (E.from_bytes hello) (E.encode server) sample ==
      Some (E.from_bytes app.middle.cs_model.model_handshake.hs_transcript));
    assert (Input.reading app.middle alg 0 client);
    assert (Input.structural app.middle ==
      {Input.finished_seen=Some? before.cs_model.model_handshake.hs_client_finished;
       Input.master_present=true; Input.application_present=true});
    Post.application_reads fuel before steps (E.to_bytes received);
    Receive.actual input_limit transcript_limit alg 0 more read read_index decode finished client
      identity secret (fuel-8) read_fuel last app.middle after app.remaining received pending
  );
  LP.append_l_nil (HT.draws (Post.application_front fuel before steps));
  result

let run_refines rng policy history f suffix finished fuel read_fuel write write_index
    more read read_index decode finished_seen sent hello received pending server client =
  if needs_draw f fuel write write_index sent hello server then (
    assert (D.equivalent (rng history 32) (Random.ideal_source policy history 32));
    let law (test:result -> Tot real)
      : Lemma
          (D.expect (run rng history f suffix finished fuel read_fuel write write_index more read read_index
            decode finished_seen sent hello received pending server client) test ==
           D.expect (run (Random.ideal_source policy) history f suffix finished fuel read_fuel write write_index
            more read read_index decode finished_seen sent hello received pending server client) test) =
      let sample_test (sample:option Signing.nonce) : Tot real =
        test (observed f suffix finished fuel read_fuel write write_index more read read_index
          decode finished_seen sent hello received pending server client sample) in
      D.expect_map_as (rng history 32)
        (observed f suffix finished fuel read_fuel write write_index more read read_index
          decode finished_seen sent hello received pending server client) test sample_test;
      D.expect_map_as (Random.ideal_source policy history 32)
        (observed f suffix finished fuel read_fuel write write_index more read read_index
          decode finished_seen sent hello received pending server client) test sample_test in
    FStar.Classical.forall_intro law
  )

let run_normalized rng policy history f suffix finished fuel read_fuel write write_index
    more read read_index decode finished_seen sent hello received pending server client =
  if needs_draw f fuel write write_index sent hello server then (
    Entropy.attempt_normalized 32 (policy (RT.public_history history) 32);
    assert (D.equivalent (rng history 32) (Random.ideal_source policy history 32));
    assert (D.mass (rng history 32) == 1.0R);
    D.expect_map_as (rng history 32)
      (observed f suffix finished fuel read_fuel write write_index more read read_index
        decode finished_seen sent hello received pending server client) (fun _ -> 1.0R) (fun _ -> 1.0R)
  )
