module Atlas.KeySchedule.ClientStartupFactor

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module Startup = Atlas.KeySchedule.ClientStartupSampling
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let after (history:RT.trace) (value:option (B.bytes_of_len 32)) : RT.trace =
  Startup.after_classical_draw history value

let auxiliary (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (own:option (B.bytes_of_len 32){not KEX.client_offers_hybrid})
  : D.dist Startup.outcome =
  D.map #(option (B.bytes_of_len 32)) #Startup.outcome
    (fun value -> Startup.observed (Startup.classical_samples random own value))
    (Random.ideal_source policy (after (after history random) own) 32)

let selected (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid})
  : D.dist Startup.outcome =
  D.bind (Factor.attempted 32 (policy (RT.public_history (after history random)) 32) seed)
    (auxiliary policy history random)

let with_seed (policy:Random.failure_policy) (history:RT.trace)
  (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid}) : D.dist Startup.outcome =
  D.bind (Random.ideal_source policy history 32) (fun random -> selected policy history random seed)

let model (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  : D.dist Startup.outcome =
  D.bind (Entropy.sample 32) (with_seed policy history)

private let selected_expectation (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid})
  (test:Startup.outcome -> Tot real)
  : Lemma (
      D.expect (selected policy history random seed) test ==
      D.expect (Factor.attempted 32 (policy (RT.public_history (after history random)) 32) seed)
        (fun own -> D.expect (Random.ideal_source policy (after (after history random) own) 32)
          (fun value -> test (Startup.observed (Startup.classical_samples random own value)))))
  =
  D.expect_bind (Factor.attempted 32 (policy (RT.public_history (after history random)) 32) seed)
    (auxiliary policy history random) test;
  let one (own:option (B.bytes_of_len 32))
    : Lemma (
        D.expect (auxiliary policy history random own) test ==
        D.expect (Random.ideal_source policy (after (after history random) own) 32)
          (fun value -> test (Startup.observed (Startup.classical_samples random own value)))) =
    assert (auxiliary policy history random own ==
      D.map #(option (B.bytes_of_len 32)) #Startup.outcome
        (fun value -> Startup.observed (Startup.classical_samples random own value))
        (Random.ideal_source policy (after (after history random) own) 32))
      by (FStar.Tactics.trefl ());
    D.expect_map_as #(option (B.bytes_of_len 32)) #Startup.outcome
      (Random.ideal_source policy (after (after history random) own) 32)
      (fun value -> Startup.observed (Startup.classical_samples random own value)) test
      (fun value -> test (Startup.observed (Startup.classical_samples random own value))) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Factor.attempted 32 (policy (RT.public_history (after history random)) 32) seed)
    (fun own -> D.expect (auxiliary policy history random own) test)
    (fun own -> D.expect (Random.ideal_source policy (after (after history random) own) 32)
      (fun value -> test (Startup.observed (Startup.classical_samples random own value))))

let expectation (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace{not KEX.client_offers_hybrid}) (test:Startup.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Startup.run rng history) test ==
        D.expect (Entropy.sample 32) (fun seed -> D.expect (with_seed policy history seed) test))
  =
  Startup.run_refines rng policy history;
  Startup.classical_expectation (Random.ideal_source policy) history test;
  let one (random:option (B.bytes_of_len 32))
    : Lemma (
        D.expect (Random.ideal_source policy (after history random) 32)
          (fun own -> D.expect (Random.ideal_source policy (after (after history random) own) 32)
            (fun value -> test (Startup.observed (Startup.classical_samples random own value)))) ==
        D.expect (Entropy.sample 32) (fun seed -> D.expect (selected policy history random seed) test)) =
    Factor.attempt_expectation 32 (policy (RT.public_history (after history random)) 32)
      (fun own -> D.expect (Random.ideal_source policy (after (after history random) own) 32)
        (fun value -> test (Startup.observed (Startup.classical_samples random own value))));
    FStar.Classical.forall_intro (fun seed -> selected_expectation policy history random seed test);
    D.expect_ext (Entropy.sample 32)
      (fun seed -> D.expect (Factor.attempted 32 (policy (RT.public_history (after history random)) 32) seed)
        (fun own -> D.expect (Random.ideal_source policy (after (after history random) own) 32)
          (fun value -> test (Startup.observed (Startup.classical_samples random own value)))))
      (fun seed -> D.expect (selected policy history random seed) test) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Random.ideal_source policy history 32)
    (fun random -> D.expect (Random.ideal_source policy (Startup.after_classical_draw history random) 32)
      (fun own -> D.expect (Random.ideal_source policy
        (Startup.after_classical_draw (Startup.after_classical_draw history random) own) 32)
        (fun value -> test (Startup.observed (Startup.classical_samples random own value)))))
    (fun random -> D.expect (Entropy.sample 32) (fun seed -> D.expect (selected policy history random seed) test));
  Factor.exchange (Random.ideal_source policy history 32) (Entropy.sample 32)
    (fun random seed -> D.expect (selected policy history random seed) test);
  let last (seed:B.bytes_of_len 32)
    : Lemma (
        D.expect (with_seed policy history seed) test ==
        D.expect (Random.ideal_source policy history 32)
          (fun random -> D.expect (selected policy history random seed) test)) =
    D.expect_bind (Random.ideal_source policy history 32) (fun random -> selected policy history random seed) test in
  FStar.Classical.forall_intro last;
  D.expect_ext (Entropy.sample 32)
    (fun seed -> D.expect (Random.ideal_source policy history 32)
      (fun random -> D.expect (selected policy history random seed) test))
    (fun seed -> D.expect (with_seed policy history seed) test)

let equivalent (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace{not KEX.client_offers_hybrid})
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (Startup.run rng history) (model policy history))
  =
  let law (test:Startup.outcome -> Tot real)
    : Lemma (D.expect (Startup.run rng history) test == D.expect (model policy history) test) =
    expectation rng policy history test;
    D.expect_bind (Entropy.sample 32) (with_seed policy history) test in
  FStar.Classical.forall_intro law
