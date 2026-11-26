module Atlas.KeySchedule.ActiveClassicalRecordBound

open FStar.Real
module H = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module S = Atlas.KeySchedule.ActiveClassicalSampled
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module N = Atlas.KeySchedule.ActiveHandshake
module Key = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module M = Atlas.KeySchedule.ActiveRecordNomination
module R = Atlas.KeySchedule.ActiveRecordTrafficChannel
module Ch = Atlas.KeySchedule.ActiveRecordNominatedChannel
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module On = Atlas.KeySchedule.ActiveFinishedOnline
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Game = SSProve.Game
module C = TLS13.Crypto.Spec
module SZ = FStar.SizeT

let nominated (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> H.settings)
  (#t #u:Type0) (coins:N.law t) (o:N.public_setup -> t -> Ch.strategy) (r:Key.reductions E.local t u)
  (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l}) (h:P.hash{P.realizes h})
  (records:nat) (f:R.family a false) (g:R.family a true) (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (integrity:real{0.0R <=. integrity /\ I.int_ctxt a (D.Return ()) records integrity})
  (privacy:real{0.0R <=. privacy /\ V.privacy a (D.Return ()) records privacy}) :
  Lemma (requires (let adv = Ch.strategy_for x f o records in
    D.supported d (fun z -> H.configured z (cfg z) q /\ (forall rho. H.reductions z () (cfg z) q b (adv z.pub rho).act)) /\
    (forall j. j < b.actions ==> D.supported (S.setup () d) (Key.at_setup b coins adv r j))))
    (ensures (let setup = S.setup () d in let adv = Ch.strategy_for x f o records in
      let auth = G.expect d (fun z -> G.expect coins (fun rho -> S.cost_with_pair z () q.hash b (adv z.pub rho) (Sec.cost q))) in
      let app = auth +. Index.sum (Key.sampled_cost setup coins r) b.actions in
      Game.gap_le (On.bit (N.experiments b setup coins adv N.App0Real))
        (D.expect setup (M.at b coins (Ch.observers g o records)))
        ((app +. (prf +. prf)) +. 2.0R *. (of_int records *. integrity +. privacy)))) =
  let auth = G.expect d (fun z -> G.expect coins (fun rho ->
    S.cost_with_pair z () q.hash b (Ch.strategy_for x f o records z.pub rho) (Sec.cost q))) in
  H.computational_application p time fuel () q b d cfg coins (Ch.strategy_for x f o records) r;
  Ch.security a x h b (S.setup () d) coins o records f g auth
    (auth +. Index.sum (Key.sampled_cost (S.setup () d) coins r) b.actions) prf integrity privacy

let charged_nominated (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> H.settings)
  (#t #u #w:Type0) (coins:N.law t) (o:N.public_setup -> t -> Ch.strategy) (r:Key.reductions E.local t u)
  (v:Key.traces E.local t w)
  (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l}) (h:P.hash{P.realizes h})
  (records:nat) (f:R.family a false) (g:R.family a true) (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (integrity:real{0.0R <=. integrity /\ I.int_ctxt a (D.Return ()) records integrity})
  (privacy:real{0.0R <=. privacy /\ V.privacy a (D.Return ()) records privacy}) :
  Lemma (requires (let adv = Ch.strategy_for x f o records in
    D.supported d (fun z -> H.configured z (cfg z) q /\ (forall rho. H.reductions z () (cfg z) q b (adv z.pub rho).act)) /\
    (forall j. j < b.actions ==> D.supported (S.setup () d) (fun z -> D.supported coins (Key.coupled_at b adv r v j z)))))
    (ensures (let setup = S.setup () d in let adv = Ch.strategy_for x f o records in
      let auth = G.expect d (fun z -> G.expect coins (fun rho -> S.cost_with_pair z () q.hash b (adv z.pub rho) (Sec.cost q))) in
      let app = auth +. Index.sum (Key.sampled_charge setup coins r v) b.actions in
      Game.gap_le (On.bit (N.experiments b setup coins adv N.App0Real))
        (D.expect setup (M.at b coins (Ch.observers g o records)))
        ((app +. (prf +. prf)) +. 2.0R *. (of_int records *. integrity +. privacy)))) =
  let auth = G.expect d (fun z -> G.expect coins (fun rho ->
    S.cost_with_pair z () q.hash b (Ch.strategy_for x f o records z.pub rho) (Sec.cost q))) in
  H.charged_application p time fuel () q b d cfg coins (Ch.strategy_for x f o records) r v;
  Ch.security a x h b (S.setup () d) coins o records f g auth
    (auth +. Index.sum (Key.sampled_charge (S.setup () d) coins r v) b.actions) prf integrity privacy

let guarded_nominated (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters{H.primitive_cost q}) (b:N.limits{q.turns == Atlas.KeySchedule.ActivePairRoundFuel.reader b.actions})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> H.settings)
  (#t #u #w:Type0) (coins:N.law t) (o:N.public_setup -> t -> Ch.strategy) (r:Key.reductions E.local t u)
  (v:Key.traces E.local t w)
  (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l}) (h:P.hash{P.realizes h})
  (records:nat) (f:R.family a false) (g:R.family a true) (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (integrity:real{0.0R <=. integrity /\ I.int_ctxt a (D.Return ()) records integrity})
  (privacy:real{0.0R <=. privacy /\ V.privacy a (D.Return ()) records privacy}) :
  Lemma (requires (let adv = Ch.strategy_for x f o records in
    D.supported d (fun z -> H.configured z (cfg z) q /\ (forall rho. H.guarded_reductions z () (cfg z) q b (adv z.pub rho).act)) /\
    (forall j. j < b.actions ==> D.supported (S.setup () d) (fun z -> D.supported coins (Key.coupled_at b adv r v j z)))))
    (ensures (let setup = S.setup () d in let adv = Ch.strategy_for x f o records in
      let auth = G.expect d (fun z -> G.expect coins (fun rho -> S.cost_with_pair z () (Atlas.KeySchedule.ActiveCollisionReport.concrete ()) b (adv z.pub rho) (Sec.cost q))) in
      let app = auth +. Index.sum (Key.sampled_charge setup coins r v) b.actions in
      Game.gap_le (On.bit (N.experiments b setup coins adv N.App0Real))
        (D.expect setup (M.at b coins (Ch.observers g o records)))
        ((app +. (prf +. prf)) +. 2.0R *. (of_int records *. integrity +. privacy)))) =
  [@@FStar.Attributes.inline_let_vc] let adv = Ch.strategy_for x f o records in
  [@@FStar.Attributes.inline_let_vc] let auth = G.expect d (fun z -> G.expect coins (fun rho ->
    S.cost_with_pair z () (Atlas.KeySchedule.ActiveCollisionReport.concrete ()) b (adv z.pub rho) (Sec.cost q))) in
  H.guarded_application p time fuel () q b d cfg coins adv r v;
  Ch.security a x h b (S.setup () d) coins o records f g auth
    (auth +. Index.sum (Key.sampled_charge (S.setup () d) coins r v) b.actions) prf integrity privacy
