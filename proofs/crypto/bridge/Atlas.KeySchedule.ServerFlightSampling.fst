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
module Finite = Atlas.KeySchedule.Finite
module E = Atlas.KeySchedule.Encoding
module Entropy = Atlas.KeySchedule.Entropy

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete chain signer alg sequence =
  let make (sample:option Signing.nonce)
    : GTot (c:callbacks{
        Replay.realizes chain signer 4096 sample alg sequence c.packets /\
        Replay.realizes_readiness chain signer sample sequence c.gates}) =
    {packets=Replay.concrete chain signer 4096 sample alg sequence;
     gates=Replay.concrete_readiness chain signer sample sequence} in
  let failed = make None in
  let table = Finite.tabulate #callbacks 32
    (fun nonce -> if L.length nonce = 32 then make (Some (E.to_bytes nonce)) else failed)
    failed in
  let f (sample:option Signing.nonce) : callbacks =
    match sample with
    | None -> failed
    | Some nonce -> table (E.from_bytes nonce) in
  let law (sample:option Signing.nonce)
    : Lemma (Replay.realizes chain signer 4096 sample alg sequence (f sample).packets /\
        Replay.realizes_readiness chain signer sample sequence (f sample).gates) =
    match sample with
    | None -> ()
    | Some nonce -> E.bytes_inverse nonce in
  FStar.Classical.forall_intro law;
  f

private let two_parts (commands:list Write.command{3 <= L.length commands})
  : Lemma
      (L.length (Write.prefix 2 commands) == 2 /\
       commands == L.append (Write.prefix 2 commands) (snd (L.splitAt 2 commands)) /\
       snd (L.splitAt 2 commands) <> [])
=
  Write.prefix_length 2 commands;
  match commands with
  | a::b::rest ->
    assert (L.splitAt 0 rest == ([], rest));
    assert (L.splitAt 1 (b::rest) == ([b], rest));
    assert (L.splitAt 2 commands == ([a;b], rest));
    assert (L.append [] rest == rest);
    assert (L.append [b] rest == b::rest);
    assert (L.append [a;b] rest == commands)
  | _ -> ()

private let early_gate (chain:Flight.chain) (signer:Signing.functions) (sequence:nat)
  (sample:option Signing.nonce)
  (left:Replay.readiness_builder{Replay.realizes_readiness chain signer sample sequence left})
  (right:Replay.readiness_builder{Replay.realizes_readiness chain signer None sequence right})
  (hello:TLS.Types.bytes{L.length hello <= 16762}) (position:nat{position < 3})
  : Lemma (left hello position == right hello position /\ (position == 2 ==> left hello position))
=
  match position with
  | 0 -> ()
  | 1 -> ()
  | _ -> assert (position == 2)

#push-options "--fuel 6"
private let common_prefix (chain:Flight.chain) (signer:Signing.functions) (alg:C.aead_alg) (sequence:nat)
  (f:family{realizes chain signer alg sequence f})
  (hello:TLS.Types.bytes{L.length hello <= 16762}) (traffic:SSProve.Word.word 256)
  (sample:option Signing.nonce) (index:nat)
  : Lemma
      (ensures
        3 <= L.length ((f sample).packets hello traffic) /\
        Write.prefix 2 ((f sample).packets hello traffic) ==
          Write.prefix 2 ((f None).packets hello traffic) /\
        (forall i. index <= i /\ i < index+3 ==>
          Replay.ready_at (f sample).gates hello index i ==
            Replay.ready_at (f None).gates hello index i) /\
        Replay.ready_at (f sample).gates hello index (index+2))
=
  assert (Replay.realizes_readiness chain signer sample sequence (f sample).gates);
  assert (Replay.realizes_readiness chain signer None sequence (f None).gates);
  Replay.command_count chain signer 4096 sample alg sequence (E.to_bytes hello) (E.decode traffic);
  let gate_law (i:nat)
    : Lemma (index <= i /\ i < index+3 ==>
        Replay.ready_at (f sample).gates hello index i ==
          Replay.ready_at (f None).gates hello index i) =
    if index <= i && i < index+3 then
      early_gate chain signer sequence sample (f sample).gates (f None).gates hello (i-index) in
  FStar.Classical.forall_intro gate_law;
  early_gate chain signer sequence sample (f sample).gates (f None).gates hello 2
#pop-options

let prepared chain signer alg sequence f fuel write index initial hello traffic sample =
  common_prefix chain signer alg sequence f hello traffic sample index;
  common_prefix chain signer alg sequence f hello traffic None index;
  let commands = (f sample).packets hello traffic in
  let left = Write.prefix 2 commands in
  let right = snd (L.splitAt 2 commands) in
  let ready = Replay.ready_at (f sample).gates hello index in
  let before = Replay.ready_at (f None).gates hello index in
  two_parts commands;
  Write.checked_bound fuel ready write index initial left;
  Write.checked_gates fuel ready before write index initial left;
  Write.checked_finished fuel ready write index initial left;
  Write.checked_split fuel ready write index initial left right;
  let first = Write.run_checked fuel ready write index initial left in
  if first.status = Write.Finished then (
    assert (first.attempted == 2);
    match right with
    | [] -> ()
    | _::_ -> ()
  )

let exhausted chain signer alg sequence f fuel write index initial hello traffic sample =
  Write.checked_exhausted fuel (Replay.ready_at (f sample).gates hello index)
    write index initial ((f sample).packets hello traffic);
  prepared chain signer alg sequence f fuel write index initial hello traffic sample;
  match prepare f fuel write index initial hello traffic with
  | Stopped _ -> ()
  | Signing _ -> ()

let journal chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps f fuel last write index initial =
  Replay.checked_prefix_journal chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps (f sample).packets (f sample).gates fuel last write index initial;
  prepared chain signer alg sequence f fuel write index initial (E.from_bytes hello) (E.encode traffic) sample;
  match prepare f fuel write index initial (E.from_bytes hello) (E.encode traffic) with
  | Stopped _ -> ()
  | Signing _ -> ()

let recorded_journal chain identity secret signer hello epoch alg sequence traffic
    config before after f fuel last write index initial steps =
  let sample = Replay.recorded_sample 0 identity secret before after steps in
  journal chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps f fuel last write index initial;
  let result = observed f fuel write index initial (E.from_bytes hello) (E.encode traffic) sample in
  if result.output.status = Write.Finished then
    Replay.completed_journal chain identity secret signer hello sample epoch alg sequence traffic config
      before after steps;
  result

let run_refines rng policy history f fuel write index initial hello traffic =
  match prepare f fuel write index initial hello traffic with
  | Stopped _ -> ()
  | Signing first ->
    assert (D.equivalent (rng history 32) (Random.ideal_source policy history 32));
    assert (run rng history f fuel write index initial hello traffic ==
      sample_after rng history f fuel write index hello traffic first);
    assert (run (Random.ideal_source policy) history f fuel write index initial hello traffic ==
      sample_after (Random.ideal_source policy) history f fuel write index hello traffic first);
    let law (test:outcome -> Tot real)
      : Lemma (D.expect (run rng history f fuel write index initial hello traffic) test ==
          D.expect (run (Random.ideal_source policy) history f fuel write index initial hello traffic) test) =
      let observe (sample:option Signing.nonce) : Tot real =
        test (signed f fuel write index hello traffic first sample) in
      D.expect_map_as (rng history 32) (signed f fuel write index hello traffic first) test observe;
      D.expect_map_as (Random.ideal_source policy history 32)
        (signed f fuel write index hello traffic first) test observe;
      assert (D.expect (rng history 32) observe ==
        D.expect (Random.ideal_source policy history 32) observe) in
    FStar.Classical.forall_intro law

let run_normalized rng policy history f fuel write index initial hello traffic =
  run_refines rng policy history f fuel write index initial hello traffic;
  match prepare f fuel write index initial hello traffic with
  | Stopped _ -> ()
  | Signing first ->
    D.expect_map (Random.ideal_source policy history 32)
      (signed f fuel write index hello traffic first) (fun _ -> 1.0R);
    Entropy.attempt_normalized 32 (policy (RT.public_history history) 32)
