module Atlas.KeySchedule.PairedHandshakeMixture

open FStar.Real

module F = Atlas.KeySchedule.PairedHandshakeFrontend
module Mixture = Atlas.KeySchedule.PublicHandshakeMixture
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module A = Atlas.KeySchedule.PublicHandshakeAdversary
module Entropy = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module C = TLS13.Crypto.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let equivalent p x o policy history =
  let law (measure:bool -> Tot real)
    : Lemma (
        D.expect (D.map o.test (observations p x o policy history)) measure ==
        D.expect (model p x o policy history) measure) =
    let one (value:Aux.sample)
      : Lemma (
          D.expect (D.map (observation p x o value) (Entropy.independent 32 32))
            (fun result -> measure (o.test result)) ==
          D.expect (A.model p x (driver o value)) measure) =
      assert (A.model p x (driver o value) ==
        D.map (A.public_result p x (driver o value)) (Entropy.independent 32 32))
        by (FStar.Tactics.trefl ());
      FStar.Classical.forall_intro (fun (seeds:C.x25519_private & C.x25519_private) ->
        F.correspondence p x o.serialize (o.select value) value.rest.signing o.test (fst seeds) (snd seeds));
      D.expect_map_as (Entropy.independent 32 32) (observation p x o value)
        (fun result -> measure (o.test result))
        (fun seeds -> measure (A.public_result p x (driver o value) seeds));
      D.expect_map (Entropy.independent 32 32) (A.public_result p x (driver o value)) measure in
    FStar.Classical.forall_intro one;
    assert (observations p x o policy history ==
      D.bind (Aux.run policy history)
        (fun value -> D.map (observation p x o value) (Entropy.independent 32 32)))
      by (FStar.Tactics.trefl ());
    assert (model p x o policy history ==
      D.bind (Aux.run policy history) (fun value -> A.model p x (driver o value)))
      by (FStar.Tactics.trefl ());
    D.expect_map (observations p x o policy history) o.test measure;
    D.expect_bind (Aux.run policy history)
      (fun value -> D.map (observation p x o value) (Entropy.independent 32 32))
      (fun result -> measure (o.test result));
    D.expect_bind (Aux.run policy history) (fun value -> A.model p x (driver o value)) measure;
    D.expect_ext (Aux.run policy history)
      (fun value -> D.expect (D.map (observation p x o value) (Entropy.independent 32 32))
        (fun result -> measure (o.test result)))
      (fun value -> D.expect (A.model p x (driver o value)) measure) in
  FStar.Classical.forall_intro law

let normalized p x o policy history =
  Aux.normalized policy history;
  Entropy.normalized 32;
  Entropy.independent_expectation 32 32 (fun _ -> 1.0R) (fun _ -> 1.0R);
  let one (value:Aux.sample)
    : Lemma (D.mass (D.map (observation p x o value) (Entropy.independent 32 32)) == 1.0R) =
    D.expect_map (Entropy.independent 32 32) (observation p x o value) (fun _ -> 1.0R) in
  FStar.Classical.forall_intro one;
  assert (observations p x o policy history ==
    D.bind (Aux.run policy history)
      (fun value -> D.map (observation p x o value) (Entropy.independent 32 32)))
    by (FStar.Tactics.trefl ());
  D.expect_bind (Aux.run policy history)
    (fun value -> D.map (observation p x o value) (Entropy.independent 32 32)) (fun _ -> 1.0R);
  D.expect_ext (Aux.run policy history)
    (fun value -> D.expect (D.map (observation p x o value) (Entropy.independent 32 32)) (fun _ -> 1.0R))
    (fun _ -> 1.0R)

let security p parse x limit o on_win policy history preprocess
  entry sodh xtr xpd hash endpoint_hash early output_cost =
  FStar.Classical.forall_intro (fun (value:Aux.sample) ->
    F.compatible parse x o.serialize (o.select value) value.rest.signing o.test);
  Mixture.family_security p parse x limit (driver o) on_win policy history preprocess
    entry sodh xtr xpd hash endpoint_hash early output_cost

let observation_security p parse x limit o on_win policy history preprocess
  entry sodh xtr xpd hash endpoint_hash early output_cost =
  equivalent p x o policy history;
  normalized p x o policy history;
  security p parse x limit o on_win policy history preprocess
    entry sodh xtr xpd hash endpoint_hash early output_cost;
  D.expect_map (observations p x o policy history) o.test (D.indicator (fun b -> b))
