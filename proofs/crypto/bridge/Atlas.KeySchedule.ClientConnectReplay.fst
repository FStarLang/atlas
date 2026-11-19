module Atlas.KeySchedule.ClientConnectReplay

open FStar.Real

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Connect = TLS13.Impl.Client.Driver.Connect
module RT = TLS13.Crypto.RandomTrace
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Replay = Atlas.KeySchedule.ClientHelloSendReplay
module Serializer = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519
module Write = Atlas.KeySchedule.WriteReplay
module Random = Atlas.KeySchedule.RandomTrace
module Program = Atlas.KeySchedule.EntropyProgram
module E = Atlas.KeySchedule.Encoding
module D = SSProve.Distribution
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let observe (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (connected:bool) (sample:option Sampling.outcome) : Replay.result =
  if connected then Initial.observe x p256 config serialize fuel write index sample
  else Replay.Stopped [] DS.DriverWorkflowStepFailed

let program (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (connected:bool) : Program.code Replay.result =
  if connected then Initial.program x p256 config serialize fuel write index
  else O.Ret (Replay.Stopped [] DS.DriverWorkflowStepFailed)

let run (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (connected:bool) (rng:Random.source) (history:RT.trace) : D.dist Replay.result =
  if connected then Initial.run x p256 config serialize fuel write index rng history
  else D.Return (Replay.Stopped [] DS.DriverWorkflowStepFailed)

let normalized (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serializer.client_serializer) (fuel:nat) (write:Write.writer) (index:nat)
  (connected:bool) (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run x p256 config serialize fuel write index connected rng history) == 1.0R /\
        Program.sequential (program x p256 config serialize fuel write index connected) /\
        D.equivalent (Program.run (program x p256 config serialize fuel write index connected) rng history)
          (run x p256 config serialize fuel write index connected rng history))
  =
  if connected then (
    Initial.normalized x p256 config serialize fuel write index rng policy history;
    Initial.program_law x p256 config serialize fuel write index rng history
  )

private let stopped (fuel:nat) (sample:option Sampling.outcome) (ready:bool)
  (wire:TLS.Types.bytes) (write:Write.writer) (index:nat)
  : Lemma (match Replay.from_initial fuel sample ready wire write index with
      | Replay.Stopped _ status -> status <> DS.DriverWorkflowOk
      | Replay.Sent _ _ -> True)
  =
  if fuel = 0 then ()
  else match sample with
  | None -> ()
  | Some startup ->
    if startup.successful then (
      if fuel = 1 then ()
      else if not ready then ()
      else ()
    )

let actual (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256}) (config:Initial.config)
  (serialize:Serializer.client_serializer{Serializer.client_agrees config serialize})
  (after:CS.connection_state) (history final_history:RT.trace) (fuel:nat)
  (steps:list HT.step) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  (write:Write.writer) (index:nat)
  : Ghost (option Sampling.outcome)
      (requires HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps /\
        Replay.policy write index (snd (L.splitAt 2 steps)))
      (ensures (fun sample ->
        (None? sample <==> None? last \/ fuel == 0) /\
        Program.executes (program x p256 config serialize fuel write index (Some? last)) (Initial.entropy sample)
          (observe x p256 config serialize fuel write index (Some? last) sample) /\
        Replay.receipt (observe x p256 config serialize fuel write index (Some? last) sample)
          after (Replay.startup_history history sample) final_history (Replay.startup_tail sample steps)
          (match last with | None -> status | Some inner -> inner) /\
        Replay.configuration config (observe x p256 config serialize fuel write index (Some? last) sample)
          (Replay.startup_tail sample steps) /\
        Replay.source config (Initial.entropy sample)
          (observe x p256 config serialize fuel write index (Some? last) sample) (Replay.startup_tail sample steps) /\
        (HT.reads_from B.empty steps ==> HT.reads_from B.empty (Replay.startup_tail sample steps)) /\
        HT.sent B.empty steps == HT.sent B.empty (Replay.startup_tail sample steps) /\
        HT.received B.empty steps == HT.received B.empty (Replay.startup_tail sample steps) /\
        (match sample,steps with
         | Some startup,first::_ -> first.HT.final_history == L.append history startup.Sampling.draws
         | None,_ -> True
         | _ -> False) /\
        HT.output_capacity 20000 steps /\ HT.certificate_checks 16384 steps /\
        (match observe x p256 config serialize fuel write index (Some? last) sample with
         | Replay.Stopped _ stopped -> stopped == status
         | Replay.Sent _ _ -> True)))
  =
  assert_norm (FStar.SizeT.v DS.driver_network_out_capacity == 20000);
  assert_norm (FStar.SizeT.v DS.driver_public_key_payload_capacity == 16384);
  match last with
  | None ->
    E.bytes_inverse B.empty;
    None
  | Some inner ->
    let sample = Initial.actual x p256 config serialize after history final_history 20000 fuel steps inner write index in
    stopped fuel sample (Metadata.metadata_ready config) (Initial.packet x p256 config serialize sample) write index;
    sample

let rec suffix_capacities (count:nat) (steps:list HT.step)
  : Lemma
      (requires HT.output_capacity 20000 steps /\ HT.certificate_checks 16384 steps)
      (ensures HT.output_capacity 20000 (snd (L.splitAt count steps)) /\
        HT.certificate_checks 16384 (snd (L.splitAt count steps)))
      (decreases count)
  =
  if count = 0 then (
    assert (L.splitAt 0 steps == ([],steps)) by (FStar.Tactics.trefl ())
  ) else match steps with
  | [] -> ()
  | _::rest -> suffix_capacities (count-1) rest
