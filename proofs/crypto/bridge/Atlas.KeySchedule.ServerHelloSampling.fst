module Atlas.KeySchedule.ServerHelloSampling

module HT = TLS13.Impl.Server.HandshakeTrace
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module B = TLS13.Bytes
module Partition = Atlas.KeySchedule.EntropyPartition
module Seq = FStar.Seq

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let actual identity secret first ready =
  let event = Prefix.selected_draw identity secret first in
  let result = observed ready event.value in
  (match first.action with
   | HT.Flight _ _ _ -> ()
   | HT.StoppedRefresh reason _ ->
     (match reason with
      | HT.RefreshRandomFailed -> ()
      | HT.RefreshSelectionNotReady -> ()
      | HT.RefreshSentinelCollision -> ())
   | _ -> false_elim ());
  result

let run_refines rng policy history ready =
  assert (D.equivalent (rng history 128) (Random.ideal_source policy history 128));
  let law (test:outcome -> Tot real)
    : Lemma (D.expect (run rng history ready) test ==
        D.expect (run (Random.ideal_source policy) history ready) test) =
    let observe sample = test (observed ready sample) in
    D.expect_map_as (rng history 128) (observed ready) test observe;
    D.expect_map_as (Random.ideal_source policy history 128) (observed ready) test observe;
    assert (D.expect (rng history 128) observe ==
      D.expect (Random.ideal_source policy history 128) observe) in
  FStar.Classical.forall_intro law

let run_normalized rng policy history ready =
  run_refines rng policy history ready;
  D.expect_map (Random.ideal_source policy history 128) (observed ready) (fun _ -> 1.0R);
  Entropy.attempt_normalized 128 (policy (RT.public_history history) 128)

let partitioned_expectation rng policy history ready test =
  run_refines rng policy history ready;
  let failure = policy (RT.public_history history) 128 in
  let success (random seed:B.bytes_of_len 32) (tail:B.bytes_of_len 64) =
    test (observed ready (Some (B.append random (B.append seed tail)))) in
  let observe (sample:option (B.bytes_of_len 128)) =
    match sample with
    | None -> test (observed ready None)
    | Some material ->
      success (Seq.slice material 0 32) (Seq.slice material 32 64) (Seq.slice material 64 128) in
  let same (sample:option (B.bytes_of_len 128))
    : Lemma (test (observed ready sample) == observe sample) =
    match sample with
    | None -> ()
    | Some material ->
      let joined = B.append (Seq.slice material 0 32)
        (B.append (Seq.slice material 32 64) (Seq.slice material 64 128)) in
      Seq.lemma_eq_intro joined material;
      Seq.lemma_eq_elim joined material in
  FStar.Classical.forall_intro same;
  D.expect_map_as (Random.ideal_source policy history 128) (observed ready) test observe;
  Partition.server_attempt failure (test (observed ready None)) success;
  assert (D.expect (run rng history ready) test ==
    D.weight_value failure *. test (observed ready None) +.
    (1.0R -. D.weight_value failure) *.
      D.expect (Entropy.sample 32) (fun random ->
        D.expect (Entropy.sample 32) (fun seed ->
          D.expect (Entropy.sample 64) (success random seed))));
  let inner (random:B.bytes_of_len 32)
    : Lemma
        (D.expect (Entropy.sample 32) (fun seed ->
           D.expect (Entropy.sample 64) (success random seed)) ==
         D.expect (Entropy.sample 32) (fun seed ->
           D.expect (Entropy.sample 64) (fun tail ->
             test (observed ready (Some (B.append random (B.append seed tail))))))) =
    let last (seed:B.bytes_of_len 32)
      : Lemma
          (D.expect (Entropy.sample 64) (success random seed) ==
           D.expect (Entropy.sample 64) (fun tail ->
             test (observed ready (Some (B.append random (B.append seed tail)))))) =
      D.expect_ext (Entropy.sample 64) (success random seed)
        (fun tail -> test (observed ready (Some (B.append random (B.append seed tail))))) in
    FStar.Classical.forall_intro last;
    D.expect_ext (Entropy.sample 32)
      (fun seed -> D.expect (Entropy.sample 64) (success random seed))
      (fun seed -> D.expect (Entropy.sample 64) (fun tail ->
        test (observed ready (Some (B.append random (B.append seed tail)))))) in
  FStar.Classical.forall_intro inner;
  D.expect_ext (Entropy.sample 32)
    (fun random -> D.expect (Entropy.sample 32) (fun seed ->
      D.expect (Entropy.sample 64) (success random seed)))
    (fun random -> D.expect (Entropy.sample 32) (fun seed ->
      D.expect (Entropy.sample 64) (fun tail ->
        test (observed ready (Some (B.append random (B.append seed tail)))))))
