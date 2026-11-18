module Atlas.KeySchedule.ClientStartupAuxiliary

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Public = Atlas.KeySchedule.EntropyPublic
module Factor = Atlas.KeySchedule.EntropyFactor
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Client = Atlas.KeySchedule.ClientStartupFactor
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type sample = {
  random: option (B.bytes_of_len 32);
  selected: bool;
  auxiliary: option (B.bytes_of_len 32)
}

unfold let after = Startup.after_classical_draw

let observed (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid}) (value:sample) : Startup.outcome =
  Startup.observed (Startup.classical_samples value.random (Public.mask 32 value.selected seed) value.auxiliary)

let after_selected (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (selected:bool) : D.dist sample =
  D.map #(option (B.bytes_of_len 32)) #sample (fun auxiliary -> {random; selected; auxiliary})
    (Random.ideal_source policy (after (after history random) (Public.mask 32 selected (B.zeros 32))) 32)

let after_random (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) : D.dist sample =
  D.bind (Public.gate (policy (RT.public_history (after history random)) 32))
    (after_selected policy history random)

let run (policy:Random.failure_policy) (history:RT.trace) : D.dist sample =
  D.bind (Random.ideal_source policy history 32) (after_random policy history)

private let auxiliary (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (selected:bool)
  (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid}) (test:Startup.outcome -> Tot real)
  : Lemma (
      D.expect (Client.auxiliary policy history random (Public.mask 32 selected seed)) test ==
      D.expect (after_selected policy history random selected) (fun value -> test (observed seed value)))
  =
  Public.extension (after history random) (after history random) 32 selected seed (B.zeros 32);
  Public.source policy (after (after history random) (Public.mask 32 selected seed))
    (after (after history random) (Public.mask 32 selected (B.zeros 32))) 32;
  assert (Client.auxiliary policy history random (Public.mask 32 selected seed) ==
    D.map #(option (B.bytes_of_len 32)) #Startup.outcome
      (fun value -> Startup.observed (Startup.classical_samples random (Public.mask 32 selected seed) value))
      (Random.ideal_source policy (after (after history random) (Public.mask 32 selected seed)) 32))
    by (FStar.Tactics.trefl ());
  assert (after_selected policy history random selected ==
    D.map #(option (B.bytes_of_len 32)) #sample (fun auxiliary -> {random; selected; auxiliary})
      (Random.ideal_source policy (after (after history random) (Public.mask 32 selected (B.zeros 32))) 32))
    by (FStar.Tactics.trefl ());
  D.expect_map_as #(option (B.bytes_of_len 32)) #Startup.outcome
    (Random.ideal_source policy (after (after history random) (Public.mask 32 selected seed)) 32)
    (fun value -> Startup.observed (Startup.classical_samples random (Public.mask 32 selected seed) value))
    test (fun value -> test (Startup.observed (Startup.classical_samples random (Public.mask 32 selected seed) value)));
  D.expect_map_as #(option (B.bytes_of_len 32)) #sample (Random.ideal_source policy
    (after (after history random) (Public.mask 32 selected (B.zeros 32))) 32)
    (fun auxiliary -> {random; selected; auxiliary}) (fun value -> test (observed seed value))
    (fun value -> test (Startup.observed (Startup.classical_samples random (Public.mask 32 selected seed) value)))

private let selected (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid})
  (test:Startup.outcome -> Tot real)
  : Lemma (
      D.expect (Client.selected policy history random seed) test ==
      D.expect (after_random policy history random) (fun value -> test (observed seed value)))
  =
  let failure = policy (RT.public_history (after history random)) 32 in
  auxiliary policy history random false seed test;
  auxiliary policy history random true seed test;
  D.expect_bind (Factor.attempted 32 failure seed) (Client.auxiliary policy history random) test;
  D.expect_bind (Public.gate failure) (after_selected policy history random)
    (fun value -> test (observed seed value))

let expectation (policy:Random.failure_policy) (history:RT.trace)
  (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid}) (test:Startup.outcome -> Tot real)
  : Lemma (
      D.expect (Client.with_seed policy history seed) test ==
      D.expect (run policy history) (fun value -> test (observed seed value)))
  =
  D.expect_bind (Random.ideal_source policy history 32) (fun random -> Client.selected policy history random seed) test;
  D.expect_bind (Random.ideal_source policy history 32) (after_random policy history)
    (fun value -> test (observed seed value));
  FStar.Classical.forall_intro (fun random -> selected policy history random seed test);
  D.expect_ext (Random.ideal_source policy history 32)
    (fun random -> D.expect ((fun random -> Client.selected policy history random seed) random) test)
    (fun random -> D.expect (after_random policy history random) (fun value -> test (observed seed value)))

let equivalent (policy:Random.failure_policy) (history:RT.trace)
  (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid})
  : Lemma (D.equivalent (Client.with_seed policy history seed) (D.map (observed seed) (run policy history)))
  =
  let law (test:Startup.outcome -> Tot real)
    : Lemma (
        D.expect (Client.with_seed policy history seed) test ==
        D.expect (D.map (observed seed) (run policy history)) test) =
    expectation policy history seed test;
    D.expect_map (run policy history) (observed seed) test in
  FStar.Classical.forall_intro law

let public_history (history:RT.trace) (one two:B.bytes_of_len 32{not KEX.client_offers_hybrid})
  (value:sample)
  : Lemma (
      RT.public_history (FStar.List.Tot.append history (observed one value).draws) ==
      RT.public_history (FStar.List.Tot.append history (observed two value).draws))
  =
  assert (RT.public_history (observed one value).draws == RT.public_history (observed two value).draws)
    by (FStar.Tactics.norm [delta_only [`%observed; `%Startup.observed; `%Startup.classical_samples;
      `%Public.mask; `%RT.public_history; `%FStar.List.Tot.map]; iota; zeta]; FStar.Tactics.smt ());
  Public.append history history (observed one value).draws (observed two value).draws

private let selected_normalized (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32)) (selected:bool)
  : Lemma (D.mass (after_selected policy history random selected) == 1.0R)
  =
  let next = after (after history random) (Public.mask 32 selected (B.zeros 32)) in
  Entropy.attempt_normalized 32 (policy (RT.public_history next) 32);
  D.expect_map #(option (B.bytes_of_len 32)) #sample
    (Random.ideal_source policy next 32) (fun auxiliary -> {random; selected; auxiliary}) (fun _ -> 1.0R)

private let random_normalized (policy:Random.failure_policy) (history:RT.trace)
  (random:option (B.bytes_of_len 32))
  : Lemma (D.mass (after_random policy history random) == 1.0R)
  =
  let failure = policy (RT.public_history (after history random)) 32 in
  FStar.Classical.forall_intro (selected_normalized policy history random);
  D.expect_bind (Public.gate failure) (after_selected policy history random) (fun _ -> 1.0R);
  D.expect_ext (Public.gate failure)
    (fun selected -> D.mass (after_selected policy history random selected)) (fun _ -> 1.0R)

let normalized (policy:Random.failure_policy) (history:RT.trace)
  : Lemma (D.mass (run policy history) == 1.0R)
  =
  Entropy.attempt_normalized 32 (policy (RT.public_history history) 32);
  FStar.Classical.forall_intro (random_normalized policy history);
  D.expect_bind (Random.ideal_source policy history 32) (after_random policy history) (fun _ -> 1.0R);
  D.expect_ext (Random.ideal_source policy history 32)
    (fun random -> D.mass (after_random policy history random)) (fun _ -> 1.0R)
