module Atlas.KeySchedule.ServerHelloFactor

open FStar.Real

module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let success (ready:bool) (seed:B.bytes_of_len 32) : D.dist Refresh.outcome =
  D.bind (Entropy.sample 32) (fun random ->
    D.map #(B.bytes_of_len 64) #Refresh.outcome
      (fun tail -> Refresh.observed ready (Some (B.append random (B.append seed tail))))
      (Entropy.sample 64))

let with_seed (failure:D.weight) (ready:bool) (seed:B.bytes_of_len 32) : D.dist Refresh.outcome =
  D.Weighted failure (D.Return (Refresh.observed ready None)) (success ready seed)

let model (policy:Random.failure_policy) (history:RT.trace) (ready:bool) : D.dist Refresh.outcome =
  D.bind (Entropy.sample 32) (with_seed (policy (RT.public_history history) 128) ready)

private let success_expectation (ready:bool) (seed:B.bytes_of_len 32) (test:Refresh.outcome -> Tot real)
  : Lemma (
      D.expect (success ready seed) test ==
      D.expect (Entropy.sample 32) (fun random ->
        D.expect (Entropy.sample 64) (fun tail ->
          test (Refresh.observed ready (Some (B.append random (B.append seed tail)))))))
  =
  D.expect_bind (Entropy.sample 32)
    (fun random -> D.map #(B.bytes_of_len 64) #Refresh.outcome
      (fun tail -> Refresh.observed ready (Some (B.append random (B.append seed tail))))
      (Entropy.sample 64)) test;
  let one (random:B.bytes_of_len 32)
    : Lemma (
        D.expect (D.map #(B.bytes_of_len 64) #Refresh.outcome
          (fun tail -> Refresh.observed ready (Some (B.append random (B.append seed tail))))
          (Entropy.sample 64)) test ==
        D.expect (Entropy.sample 64) (fun tail ->
          test (Refresh.observed ready (Some (B.append random (B.append seed tail)))))) =
    D.expect_map_as #(B.bytes_of_len 64) #Refresh.outcome (Entropy.sample 64)
      (fun tail -> Refresh.observed ready (Some (B.append random (B.append seed tail)))) test
      (fun tail -> test (Refresh.observed ready (Some (B.append random (B.append seed tail))))) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun random -> D.expect (D.map #(B.bytes_of_len 64) #Refresh.outcome
      (fun tail -> Refresh.observed ready (Some (B.append random (B.append seed tail))))
      (Entropy.sample 64)) test)
    (fun random -> D.expect (Entropy.sample 64) (fun tail ->
      test (Refresh.observed ready (Some (B.append random (B.append seed tail))))))

let expectation (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (ready:bool) (test:Refresh.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Refresh.run rng history ready) test ==
        D.expect (Entropy.sample 32) (fun seed ->
          D.expect (with_seed (policy (RT.public_history history) 128) ready seed) test))
  =
  Refresh.partitioned_expectation rng policy history ready test;
  let failure = policy (RT.public_history history) 128 in
  let w = D.weight_value failure in
  Factor.exchange (Entropy.sample 32) (Entropy.sample 32) (fun random seed ->
    D.expect (Entropy.sample 64) (fun tail ->
      test (Refresh.observed ready (Some (B.append random (B.append seed tail))))));
  FStar.Classical.forall_intro (fun seed -> success_expectation ready seed test);
  D.expect_ext (Entropy.sample 32)
    (fun seed -> D.expect (Entropy.sample 32) (fun random ->
      D.expect (Entropy.sample 64) (fun tail ->
        test (Refresh.observed ready (Some (B.append random (B.append seed tail)))))))
    (fun seed -> D.expect (success ready seed) test);
  Entropy.normalized 32;
  Factor.constant (Entropy.sample 32) (w *. test (Refresh.observed ready None));
  D.expect_scale (Entropy.sample 32) (1.0R -. w) (fun seed -> D.expect (success ready seed) test);
  D.expect_add (Entropy.sample 32) (fun _ -> w *. test (Refresh.observed ready None))
    (fun seed -> (1.0R -. w) *. D.expect (success ready seed) test);
  D.expect_ext (Entropy.sample 32)
    (fun seed -> w *. test (Refresh.observed ready None) +.
      (1.0R -. w) *. D.expect (success ready seed) test)
    (fun seed -> D.expect (with_seed (policy (RT.public_history history) 128) ready seed) test)

let equivalent (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace) (ready:bool)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (Refresh.run rng history ready) (model policy history ready))
  =
  let law (test:Refresh.outcome -> Tot real)
    : Lemma (D.expect (Refresh.run rng history ready) test == D.expect (model policy history ready) test) =
    expectation rng policy history ready test;
    D.expect_bind (Entropy.sample 32) (with_seed (policy (RT.public_history history) 128) ready) test in
  FStar.Classical.forall_intro law
