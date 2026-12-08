module Atlas.KeySchedule.ClientStartupOfferFactor

(* The hybrid-offer counterpart of [ClientStartupFactor]: with
   [KEX.client_offers_hybrid], the four startup draws [32;32;32;96] factor
   through two presampled secrets, the X25519 exponent (32 bytes) and the
   X25519MLKEM768 initiator seed (96 bytes).  The latter is Core's group-28
   exponent; [model_split] splits it into independent ML-KEM (64) and
   X25519 (32) seeds. *)

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module Split = Atlas.KeySchedule.EntropySplit
module Startup = Atlas.KeySchedule.ClientStartupSampling
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type history = h:RT.trace{KEX.client_offers_hybrid}
unfold type draw = option (B.bytes_of_len 32)

unfold let after (h:RT.trace) (value:draw) : RT.trace = Startup.after_classical_draw h value

let failure (policy:Random.failure_policy) (h:RT.trace) (n:nat) : D.weight =
  policy (RT.public_history h) n

(* Distributions: the presampled model. *)

let tail (policy:Random.failure_policy) (h:history) (r o a:draw) (hs:B.bytes_of_len 96)
  : D.dist Startup.outcome =
  D.map #(option (B.bytes_of_len 96)) #Startup.outcome
    (fun hy -> Startup.observed (Startup.hybrid_samples r o a hy))
    (Factor.attempted 96 (failure policy (after (after (after h r) o) a) 96) hs)

let auxiliary (policy:Random.failure_policy) (h:history) (r o:draw) (hs:B.bytes_of_len 96)
  : D.dist Startup.outcome =
  D.bind (Random.ideal_source policy (after (after h r) o) 32) (fun a -> tail policy h r o a hs)

let selected (policy:Random.failure_policy) (h:history) (r:draw) (s:B.bytes_of_len 32)
  (hs:B.bytes_of_len 96) : D.dist Startup.outcome =
  D.bind (Factor.attempted 32 (failure policy (after h r) 32) s) (fun o -> auxiliary policy h r o hs)

let with_seeds (policy:Random.failure_policy) (h:history) (s:B.bytes_of_len 32)
  (hs:B.bytes_of_len 96) : D.dist Startup.outcome =
  D.bind (Random.ideal_source policy h 32) (fun r -> selected policy h r s hs)

let model (policy:Random.failure_policy) (h:history) : D.dist Startup.outcome =
  D.bind (Entropy.sample 32) (fun s -> D.bind (Entropy.sample 96) (with_seeds policy h s))

(* Their expectations, level by level. *)

let leaf (h:history) (test:Startup.outcome -> Tot real) (r o a:draw) (hy:option (B.bytes_of_len 96)) : real =
  test (Startup.observed (Startup.hybrid_samples r o a hy))

let q4 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (r o a:draw) (hs:B.bytes_of_len 96) : real =
  D.expect (Factor.attempted 96 (failure policy (after (after (after h r) o) a) 96) hs) (leaf h test r o a)

let q3 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (r o:draw) (hs:B.bytes_of_len 96) : real =
  D.expect (Random.ideal_source policy (after (after h r) o) 32) (fun a -> q4 policy h test r o a hs)

let q2 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (s:B.bytes_of_len 32) (r:draw) (hs:B.bytes_of_len 96) : real =
  D.expect (Factor.attempted 32 (failure policy (after h r) 32) s) (fun o -> q3 policy h test r o hs)

let q1 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96) : real =
  D.expect (Random.ideal_source policy h 32) (fun r -> q2 policy h test s r hs)

private let l4 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real) (r o a:draw)
  : Lemma (D.expect (Random.ideal_source policy (after (after (after h r) o) a) 96)
        (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o a hybrid))) ==
      D.expect (Entropy.sample 96) (q4 policy h test r o a))
  =
  let w = failure policy (after (after (after h r) o) a) 96 in
  D.expect_ext (Random.ideal_source policy (after (after (after h r) o) a) 96)
    (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o a hybrid))) (leaf h test r o a);
  Factor.attempt_expectation 96 w (leaf h test r o a);
  D.expect_ext (Entropy.sample 96)
    (fun seed -> D.expect (Factor.attempted 96 w seed) (leaf h test r o a)) (q4 policy h test r o a)

private let l3 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real) (r o:draw)
  : Lemma (D.expect (Random.ideal_source policy (after (after h r) o) 32) (fun auxiliary ->
        D.expect (Random.ideal_source policy (after (after (after h r) o) auxiliary) 96)
          (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o auxiliary hybrid)))) ==
      D.expect (Entropy.sample 96) (q3 policy h test r o))
  =
  FStar.Classical.forall_intro (l4 policy h test r o);
  D.expect_ext (Random.ideal_source policy (after (after h r) o) 32)
    (fun auxiliary -> D.expect (Random.ideal_source policy (after (after (after h r) o) auxiliary) 96)
      (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o auxiliary hybrid))))
    (fun a -> D.expect (Entropy.sample 96) (q4 policy h test r o a));
  Factor.exchange (Random.ideal_source policy (after (after h r) o) 32) (Entropy.sample 96)
    (q4 policy h test r o);
  D.expect_ext (Entropy.sample 96)
    (fun y -> D.expect (Random.ideal_source policy (after (after h r) o) 32) (fun x -> q4 policy h test r o x y))
    (q3 policy h test r o)

private let l2 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real) (r:draw)
  : Lemma (D.expect (Random.ideal_source policy (after h r) 32) (fun own ->
        D.expect (Random.ideal_source policy (after (after h r) own) 32) (fun auxiliary ->
          D.expect (Random.ideal_source policy (after (after (after h r) own) auxiliary) 96)
            (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r own auxiliary hybrid))))) ==
      D.expect (Entropy.sample 32) (fun s -> D.expect (Entropy.sample 96) (q2 policy h test s r)))
  =
  FStar.Classical.forall_intro (l3 policy h test r);
  D.expect_ext (Random.ideal_source policy (after h r) 32)
    (fun own -> D.expect (Random.ideal_source policy (after (after h r) own) 32) (fun auxiliary ->
      D.expect (Random.ideal_source policy (after (after (after h r) own) auxiliary) 96)
        (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r own auxiliary hybrid)))))
    (fun o -> D.expect (Entropy.sample 96) (q3 policy h test r o));
  let w = failure policy (after h r) 32 in
  Factor.attempt_expectation 32 w (fun o -> D.expect (Entropy.sample 96) (q3 policy h test r o));
  let one (s:B.bytes_of_len 32)
    : Lemma (D.expect (Factor.attempted 32 w s) (fun o -> D.expect (Entropy.sample 96) (q3 policy h test r o)) ==
        D.expect (Entropy.sample 96) (q2 policy h test s r)) =
    Factor.exchange (Factor.attempted 32 w s) (Entropy.sample 96) (q3 policy h test r);
    D.expect_ext (Entropy.sample 96)
      (fun y -> D.expect (Factor.attempted 32 w s) (fun x -> q3 policy h test r x y))
      (q2 policy h test s r) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun seed -> D.expect (Factor.attempted 32 w seed) (fun o -> D.expect (Entropy.sample 96) (q3 policy h test r o)))
    (fun s -> D.expect (Entropy.sample 96) (q2 policy h test s r))

let ideal_expectation (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  : Lemma (D.expect (Startup.run (Random.ideal_source policy) h) test ==
      D.expect (Entropy.sample 32) (fun s -> D.expect (Entropy.sample 96) (q1 policy h test s)))
  =
  Startup.hybrid_expectation (Random.ideal_source policy) h test;
  FStar.Classical.forall_intro (l2 policy h test);
  D.expect_ext (Random.ideal_source policy h 32)
    (fun random -> D.expect (Random.ideal_source policy (after h random) 32) (fun own ->
      D.expect (Random.ideal_source policy (after (after h random) own) 32) (fun auxiliary ->
        D.expect (Random.ideal_source policy (after (after (after h random) own) auxiliary) 96)
          (fun hybrid -> test (Startup.observed (Startup.hybrid_samples random own auxiliary hybrid))))))
    (fun r -> D.expect (Entropy.sample 32) (fun s -> D.expect (Entropy.sample 96) (q2 policy h test s r)));
  Factor.exchange (Random.ideal_source policy h 32) (Entropy.sample 32)
    (fun r s -> D.expect (Entropy.sample 96) (q2 policy h test s r));
  let one (s:B.bytes_of_len 32)
    : Lemma (D.expect (Random.ideal_source policy h 32) (fun r -> D.expect (Entropy.sample 96) (q2 policy h test s r)) ==
        D.expect (Entropy.sample 96) (q1 policy h test s)) =
    Factor.exchange (Random.ideal_source policy h 32) (Entropy.sample 96) (q2 policy h test s);
    D.expect_ext (Entropy.sample 96)
      (fun y -> D.expect (Random.ideal_source policy h 32) (fun x -> q2 policy h test s x y))
      (q1 policy h test s) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun y -> D.expect (Random.ideal_source policy h 32) (fun x -> D.expect (Entropy.sample 96) (q2 policy h test y x)))
    (fun s -> D.expect (Entropy.sample 96) (q1 policy h test s))

private let e4 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (r o a:draw) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (tail policy h r o a hs) test == q4 policy h test r o a hs)
  = D.expect_map_as #(option (B.bytes_of_len 96)) #Startup.outcome
      (Factor.attempted 96 (failure policy (after (after (after h r) o) a) 96) hs)
      (fun hy -> Startup.observed (Startup.hybrid_samples r o a hy)) test (leaf h test r o a)

private let e3 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (r o:draw) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (auxiliary policy h r o hs) test == q3 policy h test r o hs)
  = D.expect_bind (Random.ideal_source policy (after (after h r) o) 32) (fun a -> tail policy h r o a hs) test;
    FStar.Classical.forall_intro (fun a -> e4 policy h test r o a hs);
    D.expect_ext (Random.ideal_source policy (after (after h r) o) 32)
      (fun a -> D.expect (tail policy h r o a hs) test) (fun a -> q4 policy h test r o a hs)

private let e2 (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (s:B.bytes_of_len 32) (r:draw) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (selected policy h r s hs) test == q2 policy h test s r hs)
  = D.expect_bind (Factor.attempted 32 (failure policy (after h r) 32) s) (fun o -> auxiliary policy h r o hs) test;
    FStar.Classical.forall_intro (fun o -> e3 policy h test r o hs);
    D.expect_ext (Factor.attempted 32 (failure policy (after h r) 32) s)
      (fun o -> D.expect (auxiliary policy h r o hs) test) (fun o -> q3 policy h test r o hs)

let with_seeds_expectation (policy:Random.failure_policy) (h:history) (test:Startup.outcome -> Tot real)
  (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (with_seeds policy h s hs) test == q1 policy h test s hs)
  = D.expect_bind (Random.ideal_source policy h 32) (fun r -> selected policy h r s hs) test;
    FStar.Classical.forall_intro (fun r -> e2 policy h test s r hs);
    D.expect_ext (Random.ideal_source policy h 32)
      (fun r -> D.expect (selected policy h r s hs) test) (fun r -> q2 policy h test s r hs)

(* The startup of a hybrid-offering client: the X25519 exponent and the
   hybrid initiator seed are presampled uniformly. *)
let expectation (rng:Random.source) (policy:Random.failure_policy) (h:history)
  (test:Startup.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Startup.run rng h) test ==
        D.expect (Entropy.sample 32) (fun s -> D.expect (Entropy.sample 96) (fun hs ->
          D.expect (with_seeds policy h s hs) test)))
  =
  Startup.run_refines rng policy h;
  ideal_expectation policy h test;
  let one (s:B.bytes_of_len 32)
    : Lemma (D.expect (Entropy.sample 96) (q1 policy h test s) ==
        D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test)) =
    FStar.Classical.forall_intro (with_seeds_expectation policy h test s);
    D.expect_ext (Entropy.sample 96) (q1 policy h test s)
      (fun hs -> D.expect (with_seeds policy h s hs) test) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun s -> D.expect (Entropy.sample 96) (q1 policy h test s))
    (fun s -> D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test))

let equivalent (rng:Random.source) (policy:Random.failure_policy) (h:history)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (Startup.run rng h) (model policy h))
  =
  let law (test:Startup.outcome -> Tot real)
    : Lemma (D.expect (Startup.run rng h) test == D.expect (model policy h) test) =
    expectation rng policy h test;
    D.expect_bind (Entropy.sample 32) (fun s -> D.bind (Entropy.sample 96) (with_seeds policy h s)) test;
    let one (s:B.bytes_of_len 32)
      : Lemma (D.expect (D.bind (Entropy.sample 96) (with_seeds policy h s)) test ==
          D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test)) =
      D.expect_bind (Entropy.sample 96) (with_seeds policy h s) test in
    FStar.Classical.forall_intro one;
    D.expect_ext (Entropy.sample 32)
      (fun s -> D.expect (D.bind (Entropy.sample 96) (with_seeds policy h s)) test)
      (fun s -> D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test)) in
  FStar.Classical.forall_intro law

(* The 96-byte seed as independent ML-KEM (d||z) and X25519 seeds. *)
let expectation_split (rng:Random.source) (policy:Random.failure_policy) (h:history)
  (test:Startup.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Startup.run rng h) test ==
        D.expect (Entropy.sample 32) (fun s -> D.expect (Entropy.independent 64 32) (fun pair ->
          D.expect (with_seeds policy h s (Split.join #64 #32 pair)) test)))
  =
  expectation rng policy h test;
  let one (s:B.bytes_of_len 32)
    : Lemma (D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test) ==
        D.expect (Entropy.independent 64 32) (fun pair ->
          D.expect (with_seeds policy h s (Split.join #64 #32 pair)) test)) =
    Split.hybrid_initiator_seed (fun hs -> D.expect (with_seeds policy h s hs) test) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun s -> D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test))
    (fun s -> D.expect (Entropy.independent 64 32) (fun pair ->
      D.expect (with_seeds policy h s (Split.join #64 #32 pair)) test))
