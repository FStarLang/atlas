module Atlas.KeySchedule.ClientInitialReplay

open FStar.Real

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Startup = Atlas.KeySchedule.ClientStartup
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Replay = Atlas.KeySchedule.ClientHelloSendReplay
module Serializer = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519
module Write = Atlas.KeySchedule.WriteReplay
module Random = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module L = FStar.List.Tot
module Program = Atlas.KeySchedule.EntropyProgram
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type config = config:CS.connection_config{
  config.config_role == CS.ClientEndpoint /\ not KEX.client_offers_hybrid}

let packet (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (sample:option Sampling.outcome) : TLS.Types.bytes =
  match sample with
  | Some startup ->
    if startup.successful && Metadata.metadata_ready config then
      let input,key = Metadata.sampled_start x p256 config startup.draws in
      serialize input key
    else []
  | None -> []

let observe (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (sample:option Sampling.outcome) : Replay.result =
  Replay.from_initial fuel sample (Metadata.metadata_ready config)
    (packet x p256 config serialize sample) write index

let after_startup (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (startup:Sampling.outcome) : Replay.result =
  observe x p256 config serialize fuel write index (Some startup)

let run (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (rng:Random.source) (history:RT.trace) : D.dist Replay.result =
  if fuel = 0 then D.Return (observe x p256 config serialize fuel write index None)
  else D.map (after_startup x p256 config serialize fuel write index)
    (Sampling.run rng history)

private let positive_run (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:pos) (write:Write.writer) (index:nat)
  (rng:Random.source) (history:RT.trace)
  : Lemma (run x p256 config serialize fuel write index rng history ==
      D.map (after_startup x p256 config serialize fuel write index) (Sampling.run rng history))
  =
  assert (run x p256 config serialize fuel write index rng history ==
    (if fuel = 0 then D.Return (observe x p256 config serialize fuel write index None)
     else D.map (after_startup x p256 config serialize fuel write index) (Sampling.run rng history)))
    by (FStar.Tactics.trefl ())

let refines (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (run x p256 config serialize fuel write index rng history)
        (run x p256 config serialize fuel write index (Random.ideal_source policy) history))
  =
  if fuel = 0 then ()
  else (
    Sampling.run_refines rng policy history;
    let project = after_startup x p256 config serialize fuel write index in
    positive_run x p256 config serialize fuel write index rng history;
    positive_run x p256 config serialize fuel write index (Random.ideal_source policy) history;
    let law (test:Replay.result -> Tot real)
      : Lemma (D.expect (run x p256 config serialize fuel write index rng history) test ==
          D.expect (run x p256 config serialize fuel write index (Random.ideal_source policy) history) test) =
      D.expect_map (Sampling.run rng history) (after_startup x p256 config serialize fuel write index) test;
      D.expect_map (Sampling.run (Random.ideal_source policy) history)
        (after_startup x p256 config serialize fuel write index) test;
      assert (D.expect (Sampling.run rng history) (fun startup -> test (project startup)) ==
        D.expect (Sampling.run (Random.ideal_source policy) history) (fun startup -> test (project startup))) in
    FStar.Classical.forall_intro law
  )

let normalized (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run x p256 config serialize fuel write index rng history) == 1.0R)
  =
  if fuel = 0 then ()
  else (
    Sampling.run_normalized rng policy history;
    positive_run x p256 config serialize fuel write index rng history;
    D.expect_map (Sampling.run rng history)
      (after_startup x p256 config serialize fuel write index) (fun _ -> 1.0R)
  )

let program (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  : Program.code Replay.result =
  if fuel = 0 then O.Ret (observe x p256 config serialize fuel write index None)
  else Sampling.with_samples (after_startup x p256 config serialize fuel write index)

let entropy (sample:option Sampling.outcome) : RT.trace =
  match sample with | None -> [] | Some startup -> startup.draws

let program_trace (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (sample:option Sampling.outcome{None? sample <==> fuel == 0})
  : Lemma (Program.executes (program x p256 config serialize fuel write index) (entropy sample)
      (observe x p256 config serialize fuel write index sample))
  =
  match sample with
  | None -> ()
  | Some startup ->
    Sampling.with_samples_trace (after_startup x p256 config serialize fuel write index) startup

let program_law (x:X.functions) (p256:Metadata.p256_public_function) (config:config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (rng:Random.source) (history:RT.trace)
  : Lemma (
      Program.sequential (program x p256 config serialize fuel write index) /\
      D.equivalent (Program.run (program x p256 config serialize fuel write index) rng history)
        (run x p256 config serialize fuel write index rng history))
  =
  if fuel = 0 then ()
  else (
    Sampling.with_samples_sequential (after_startup x p256 config serialize fuel write index);
    positive_run x p256 config serialize fuel write index rng history;
    let law (test:Replay.result -> Tot real)
      : Lemma (D.expect (Program.run (program x p256 config serialize fuel write index) rng history) test ==
          D.expect (run x p256 config serialize fuel write index rng history) test) =
      Sampling.with_samples_expectation (after_startup x p256 config serialize fuel write index) rng history test;
      D.expect_map (Sampling.run rng history) (after_startup x p256 config serialize fuel write index) test in
    FStar.Classical.forall_intro law
  )

let packet_actual (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256}) (config:config)
  (serialize:Serializer.client_serializer{Serializer.client_agrees config serialize})
  (before:CS.connection_state) (startup:Sampling.outcome)
  : Lemma
      (requires Startup.selected (CS.initial config) before startup.draws)
      (ensures Replay.packet_matches (packet x p256 config serialize (Some startup)) before)
  =
  Startup.selected_frame (CS.initial config) before startup.draws;
  let start = Some?.v before.cs_model.model_handshake.hs_start in
  if CM.valid_start start then (
    Metadata.actual (CS.initial config) before startup.draws start;
    Metadata.sampled_start_realizes x p256 config startup.draws;
    let input,key = Metadata.sampled_start x p256 config startup.draws in
    let _,_,_ = Metadata.seeds startup.draws in
    assert (Serializer.client_canonical config input);
    assert (Serializer.client_realizes serialize input key);
    TLS13.Wire.Spec.lemma_serialize_tls_message_handshake
      (TLS13.Messages.ClientHello (CM.client_hello_of_start start))
  )

let actual (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256}) (config:config)
  (serialize:Serializer.client_serializer{Serializer.client_agrees config serialize})
  (after:CS.connection_state) (history final_history:RT.trace)
  (capacity:nat{1766 <= capacity}) (fuel:nat) (steps:list HT.step) (last:DS.driver_workflow_status)
  (write:Write.writer) (index:nat)
  : Ghost (option Sampling.outcome)
      (requires HT.follows (CS.initial config) after history final_history steps /\
        HT.output_capacity capacity steps /\ Workflow.replay_status fuel after steps == Some last /\
        Replay.policy write index (snd (L.splitAt 2 steps)))
      (ensures (fun sample ->
        (None? sample <==> fuel == 0) /\
        Program.executes (program x p256 config serialize fuel write index) (entropy sample)
          (observe x p256 config serialize fuel write index sample) /\
        Replay.receipt (observe x p256 config serialize fuel write index sample)
          after (Replay.startup_history history sample) final_history (Replay.startup_tail sample steps) last /\
        Replay.configuration config (observe x p256 config serialize fuel write index sample)
          (Replay.startup_tail sample steps) /\
        Replay.source config (entropy sample) (observe x p256 config serialize fuel write index sample)
          (Replay.startup_tail sample steps) /\
        (HT.reads_from B.empty steps ==> HT.reads_from B.empty (Replay.startup_tail sample steps)) /\
        HT.sent B.empty steps == HT.sent B.empty (Replay.startup_tail sample steps) /\
        HT.received B.empty steps == HT.received B.empty (Replay.startup_tail sample steps) /\
        (match sample,steps with
         | Some startup,first::_ -> first.HT.final_history == L.append history startup.Sampling.draws
         | None,[] -> True
         | _ -> False)))
  =
  Initial.initial config;
  Initial.extract capacity (CS.initial config) after history final_history steps fuel last;
  if fuel = 0 then (
    let sample = Replay.initial_actual config after history final_history capacity fuel steps last [] write index in
    program_trace x p256 config serialize fuel write index sample;
    sample
  )
  else match steps with
  | first::_ ->
    let startup = Sampling.actual first in
    if startup.successful then packet_actual x p256 config serialize first.after startup;
    let wire = packet x p256 config serialize (Some startup) in
    assert (Replay.startup_packet_matches wire steps);
    let sample = Replay.initial_actual config after history final_history capacity fuel steps last wire write index in
    let other = Some?.v sample in
    FStar.List.Tot.Properties.append_injective history history startup.draws other.draws;
    assert (other == startup);
    program_trace x p256 config serialize fuel write index sample;
    sample
  | [] -> false_elim ()
