module Atlas.KeySchedule.PublicHandshakeMixture

open FStar.Real

module A = Atlas.KeySchedule.PublicHandshakeAdversary
module F = Atlas.KeySchedule.PublicHandshakeFrontend
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module DH = Atlas.KeySchedule.DH
module D = SSProve.Distribution
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let family_security p parse x limit family on_win policy history preprocess
  entry sodh xtr xpd hash endpoint_hash early output_cost =
  let bound = cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost in
  let one (value:Aux.sample)
    : Lemma (G.indistinguishable (A.model p x (family value))
        (TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (family value)) on_win)
        (fun b -> b) bound) =
    A.security p parse x limit (family value) on_win preprocess
      entry sodh xtr xpd hash endpoint_hash early output_cost in
  FStar.Classical.forall_intro one;
  Aux.normalized policy history;
  G.average_gap (Aux.run policy history)
    (fun value -> D.probability (A.model p x (family value)) (fun b -> b))
    (fun value -> D.probability
      (TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (family value)) on_win)
      (fun b -> b)) bound;
  D.expect_bind (Aux.run policy history) (fun value -> A.model p x (family value))
    (D.indicator (fun b -> b));
  D.expect_bind (Aux.run policy history)
    (fun value ->
      TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (family value)) on_win)
    (D.indicator (fun b -> b))

let security p parse x limit o on_win policy history preprocess
  entry sodh xtr xpd hash endpoint_hash early output_cost =
  FStar.Classical.forall_intro (fun (value:Aux.sample) ->
    F.compatible parse x o.serialize (o.select value) value.rest.signing o.test);
  assert (model p x o policy history == family_model p x (driver o) policy history)
    by (FStar.Tactics.trefl ());
  assert (ideal p parse x limit o on_win policy history ==
    family_ideal p parse x limit (driver o) on_win policy history)
    by (FStar.Tactics.trefl ());
  family_security p parse x limit (driver o) on_win policy history preprocess
    entry sodh xtr xpd hash endpoint_hash early output_cost
