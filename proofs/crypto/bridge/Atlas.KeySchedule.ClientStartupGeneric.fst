module Atlas.KeySchedule.ClientStartupGeneric

(* The client-startup presampling factorization for both builds.

   Both builds presample a 32-byte X25519 exponent [s] and a 96-byte hybrid
   initiator seed [hs]; the classical build ignores [hs]. Given the seeds,
   the startup is a public sample ([run], law independent of the seeds)
   observed through [observed s hs]. In the classical build each statement
   is the corresponding one of [ClientStartupFactor]/[ClientStartupAuxiliary]
   (through [lift]/[lower]); in the hybrid build, of
   [ClientStartupOfferFactor]/[ClientStartupOfferAuxiliary]. *)

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module Startup = Atlas.KeySchedule.ClientStartupSampling
module CF = Atlas.KeySchedule.ClientStartupFactor
module CA = Atlas.KeySchedule.ClientStartupAuxiliary
module OF = Atlas.KeySchedule.ClientStartupOfferFactor
module OA = Atlas.KeySchedule.ClientStartupOfferAuxiliary
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold type sample = OA.sample

let lift (v:CA.sample) : sample =
  {OA.random=v.CA.random; OA.selected=v.CA.selected; OA.auxiliary=v.CA.auxiliary; OA.hselected=false}

let lower (v:sample) : CA.sample =
  {CA.random=v.OA.random; CA.selected=v.OA.selected; CA.auxiliary=v.OA.auxiliary}

let lower_lift (v:CA.sample) : Lemma (lower (lift v) == v) = ()

let run (policy:Random.failure_policy) (h:RT.trace) : D.dist sample =
  if KEX.client_offers_hybrid then OA.run policy h else D.map lift (CA.run policy h)

let observed (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (v:sample) : Startup.outcome =
  if KEX.client_offers_hybrid then OA.observed s hs v else CA.observed s (lower v)

let with_seeds (policy:Random.failure_policy) (h:RT.trace) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  : D.dist Startup.outcome =
  if KEX.client_offers_hybrid then OF.with_seeds policy h s hs else CF.with_seed policy h s

let model (policy:Random.failure_policy) (h:RT.trace) : D.dist Startup.outcome =
  D.bind (Entropy.sample 32) (fun s -> D.bind (Entropy.sample 96) (with_seeds policy h s))

(* Presampling of the two secret seeds. *)
let factor_expectation (rng:Random.source) (policy:Random.failure_policy) (h:RT.trace)
  (test:Startup.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Startup.run rng h) test ==
        D.expect (Entropy.sample 32) (fun s -> D.expect (Entropy.sample 96) (fun hs ->
          D.expect (with_seeds policy h s hs) test)))
  =
  if KEX.client_offers_hybrid then (
    OF.expectation rng policy h test;
    let one (s:B.bytes_of_len 32)
      : Lemma (D.expect (Entropy.sample 96) (fun hs -> D.expect (OF.with_seeds policy h s hs) test) ==
          D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test)) =
      D.expect_ext (Entropy.sample 96) (fun hs -> D.expect (OF.with_seeds policy h s hs) test)
        (fun hs -> D.expect (with_seeds policy h s hs) test) in
    FStar.Classical.forall_intro one;
    D.expect_ext (Entropy.sample 32)
      (fun s -> D.expect (Entropy.sample 96) (fun hs -> D.expect (OF.with_seeds policy h s hs) test))
      (fun s -> D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test))
  ) else (
    CF.expectation rng policy h test;
    Entropy.normalized 96;
    let one (s:B.bytes_of_len 32)
      : Lemma (D.expect (CF.with_seed policy h s) test ==
          D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test)) =
      Factor.constant (Entropy.sample 96) (D.expect (CF.with_seed policy h s) test);
      D.expect_ext (Entropy.sample 96) (fun _ -> D.expect (CF.with_seed policy h s) test)
        (fun hs -> D.expect (with_seeds policy h s hs) test) in
    FStar.Classical.forall_intro one;
    D.expect_ext (Entropy.sample 32)
      (fun seed -> D.expect (CF.with_seed policy h seed) test)
      (fun s -> D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy h s hs) test))
  )

let factor_equivalent (rng:Random.source) (policy:Random.failure_policy) (h:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (Startup.run rng h) (model policy h))
  =
  let law (test:Startup.outcome -> Tot real)
    : Lemma (D.expect (Startup.run rng h) test == D.expect (model policy h) test) =
    factor_expectation rng policy h test;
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

(* Given the seeds: a public sample observed through the seeds. *)
let expectation (policy:Random.failure_policy) (h:RT.trace) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  (test:Startup.outcome -> Tot real)
  : Lemma (D.expect (with_seeds policy h s hs) test ==
      D.expect (run policy h) (fun v -> test (observed s hs v)))
  =
  if KEX.client_offers_hybrid then (
    OA.expectation policy h s hs test;
    D.expect_ext (OA.run policy h) (fun v -> test (OA.observed s hs v)) (fun (v:sample) -> test (observed s hs v));
    assert (with_seeds policy h s hs == OF.with_seeds policy h s hs);
    assert (run policy h == OA.run policy h);
    assert (D.expect (OF.with_seeds policy h s hs) test ==
      D.expect (OA.run policy h) (fun v -> test (OA.observed s hs v)))
  ) else (
    CA.expectation policy h s test;
    D.expect_map (CA.run policy h) lift (fun (v:sample) -> test (observed s hs v));
    FStar.Classical.forall_intro lower_lift;
    D.expect_ext (CA.run policy h) (fun value -> test (CA.observed s value))
      (fun v -> test (observed s hs (lift v)))
  )

let equivalent (policy:Random.failure_policy) (h:RT.trace) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  : Lemma (D.equivalent (with_seeds policy h s hs) (D.map (observed s hs) (run policy h)))
  =
  let law (test:Startup.outcome -> Tot real)
    : Lemma (D.expect (with_seeds policy h s hs) test ==
        D.expect (D.map (observed s hs) (run policy h)) test) =
    expectation policy h s hs test;
    D.expect_map (run policy h) (observed s hs) test in
  FStar.Classical.forall_intro law

(* The public part of the draws does not depend on the seeds. *)
let public_history (h:RT.trace) (s1 s2:B.bytes_of_len 32) (hs1 hs2:B.bytes_of_len 96) (v:sample)
  : Lemma (RT.public_history (L.append h (observed s1 hs1 v).draws) ==
      RT.public_history (L.append h (observed s2 hs2 v).draws))
  =
  if KEX.client_offers_hybrid then OA.public_history h s1 s2 hs1 hs2 v
  else CA.public_history h s1 s2 (lower v)

let normalized (policy:Random.failure_policy) (h:RT.trace)
  : Lemma (D.mass (run policy h) == 1.0R)
  =
  if KEX.client_offers_hybrid then OA.normalized policy h
  else (
    CA.normalized policy h;
    D.expect_map (CA.run policy h) lift (fun _ -> 1.0R)
  )

(* The startup draws seen through the seeds. *)
let observed_draws (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (v:sample)
  : Lemma ((observed s hs v).draws ==
      L.append [{RT.width=32; RT.value=v.OA.random};
        {RT.width=32; RT.value=Atlas.KeySchedule.EntropyPublic.mask 32 v.OA.selected s};
        {RT.width=32; RT.value=v.OA.auxiliary}]
        (if KEX.client_offers_hybrid then
          [{RT.width=96; RT.value=Atlas.KeySchedule.EntropyPublic.mask 96 v.OA.hselected hs}] else []))
  =
  let r = v.OA.random in
  let o = Atlas.KeySchedule.EntropyPublic.mask 32 v.OA.selected s in
  let a = v.OA.auxiliary in
  let hy = Atlas.KeySchedule.EntropyPublic.mask 96 v.OA.hselected hs in
  assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}]
    [{RT.width=96; RT.value=hy}] ==
    [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}; {RT.width=96; RT.value=hy}]);
  assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}] [] ==
    [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}])
