module Atlas.KeySchedule.ActiveExplicitRecordBound

// Nominated record security on top of the explicit sampled App0 theorem
// (`ActiveAppExplicitSecrecy.application`): the record channel of the
// nominated pair costs the explicit key-secrecy budget plus two PRF hops and
// twice the per-record INT-CTXT and the privacy advantages. Unlike
// `ActiveClassicalRecordBound`, no caller-supplied scheduler reduction or
// coupling certificate is assumed.

open FStar.Real
module S = Atlas.KeySchedule.ActiveClassicalSampled
module HB = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module N = Atlas.KeySchedule.ActiveHandshake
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
module Top = Atlas.KeySchedule.ActiveAppTopSecrecy
module X = Atlas.KeySchedule.ActiveAppExplicitSecrecy

let nominated (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:Top.secrecy)
  (#t:Type0) (coins:N.law t) (o:N.public_setup -> t -> Ch.strategy)
  (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l}) (h:P.hash{P.realizes h})
  (records:nat) (f:R.family a false) (g:R.family a true) (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (integrity:real{0.0R <=. integrity /\ I.int_ctxt a (D.Return ()) records integrity})
  (privacy:real{0.0R <=. privacy /\ V.privacy a (D.Return ()) records privacy}) :
  Lemma (requires D.supported d (X.premises () cfg sec q b (Ch.strategy_for x f o records)))
    (ensures (let setup = S.setup () d in let adv = Ch.strategy_for x f o records in
      let auth = G.expect d (fun z -> G.expect coins (fun rho -> S.cost_with_pair z () q.Sec.hash b (adv z.S.pub rho) (Sec.cost q))) in
      let app = auth +. Top.sum (X.explicit_charge () d cfg sec q b coins adv) b.N.actions in
      Game.gap_le (On.bit (N.experiments b setup coins adv N.App0Real))
        (D.expect setup (M.at b coins (Ch.observers g o records)))
        ((app +. (prf +. prf)) +. 2.0R *. (of_int records *. integrity +. privacy)))) =
  [@@FStar.Attributes.inline_let_vc] let adv = Ch.strategy_for x f o records in
  [@@FStar.Attributes.inline_let_vc] let auth = G.expect d (fun z -> G.expect coins (fun rho ->
    S.cost_with_pair z () q.Sec.hash b (adv z.S.pub rho) (Sec.cost q))) in
  X.application p time fuel () q b d cfg sec coins adv;
  Ch.security a x h b (S.setup () d) coins o records f g auth
    (auth +. Top.sum (X.explicit_charge () d cfg sec q b coins adv) b.N.actions) prf integrity privacy
