module Atlas.KeySchedule.PublicHandshakeMixture

open FStar.Real

module A = Atlas.KeySchedule.PublicHandshakeAdversary
module F = Atlas.KeySchedule.PublicHandshakeFrontend
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module DH = Atlas.KeySchedule.DH
module D = SSProve.Distribution
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let security p parse x limit o on_win policy history preprocess
  entry sodh xtr xpd hash endpoint_hash early output_cost =
  let bound = cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost in
  let one (value:Aux.sample)
    : Lemma (G.indistinguishable (A.model p x (driver o value))
        (TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (driver o value)) on_win)
        (fun b -> b) bound) =
    F.compatible parse x o.serialize (o.select value) value.rest.signing o.test;
    A.security p parse x limit (driver o value) on_win preprocess
      entry sodh xtr xpd hash endpoint_hash early output_cost in
  FStar.Classical.forall_intro one;
  Aux.normalized policy history;
  G.average_gap (Aux.run policy history)
    (fun value -> D.probability (A.model p x (driver o value)) (fun b -> b))
    (fun value -> D.probability
      (TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (driver o value)) on_win)
      (fun b -> b)) bound;
  D.expect_bind (Aux.run policy history) (fun value -> A.model p x (driver o value))
    (D.indicator (fun b -> b));
  D.expect_bind (Aux.run policy history)
    (fun value ->
      TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (driver o value)) on_win)
    (D.indicator (fun b -> b))
