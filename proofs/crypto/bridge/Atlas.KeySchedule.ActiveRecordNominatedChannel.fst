module Atlas.KeySchedule.ActiveRecordNominatedChannel

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module M = Atlas.KeySchedule.ActiveRecordNomination
module X = Atlas.KeySchedule.ActiveRecordDuplex
module R = Atlas.KeySchedule.ActiveRecordTrafficChannel
module K = Atlas.KeySchedule.ActiveRecordKeys
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module C = TLS13.Crypto.Spec
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module On = Atlas.KeySchedule.ActiveFinishedOnline
module D = SSProve.Distribution
module Game = SSProve.Game

noeq type strategy = {
  prefix:N.strategy;
  nominate:N.history -> N.law N.sid;
  missing:N.history -> N.sid -> N.reveals -> N.law bool;
  records:N.history -> N.sid -> N.reveals -> X.adversary
}

let observer (#a:C.aead_alg) (f:C.aead_key a -> Tot X.machine) (s:strategy) (fuel:nat) : M.observer a =
  let observe (h:N.history) (i:N.sid) (rv:N.reveals) (pair:option (K.material a & K.material a)) : N.law bool =
    match pair with | None -> s.missing h i rv | Some (l,r) ->
      R.trial f (s.records h i rv) fuel l r in
  {act=s.prefix;nominate=s.nominate;observe}

private let joint (a:C.aead_alg) (f:C.aead_key a -> Tot X.machine) (o:strategy)
  (fuel:nat) (h:N.history) (i:N.sid) (rv:N.reveals) :
  Lemma (let d = K.ideal a in K.joint d d (M.trial (observer f o fuel).observe h i rv) ==
    K.joint d d (R.trial f (o.records h i rv) fuel)) =
  let d = K.ideal a in let l = M.trial (observer f o fuel).observe h i rv in let r = R.trial f (o.records h i rv) fuel in
  let each (c:K.material a) : Lemma (K.score (K.after_server d l) c == K.score (K.after_server d r) c) =
    let eq (s:K.material a) : Lemma (K.score (l c) s == K.score (r c) s) =
      let ck,iv = c in let sk,sv = s in () in
    FStar.Classical.forall_intro eq;
    D.expect_ext d (K.score (l c)) (K.score (r c)); K.server_score d l c; K.server_score d r c in
  FStar.Classical.forall_intro each; D.expect_ext d (K.score (K.after_server d l)) (K.score (K.after_server d r))

private let present (#s:Type0) (a:C.aead_alg) (dummy:bool) (f:R.family a dummy) (o:strategy)
  (fuel:nat) (w:N.world s) (i:N.sid{Some? (N.nominated_keys w i)}) :
  Lemma (M.ideal_answer (observer f o fuel).observe w i ==
    X.score a (o.records w.public_log i (N.revealed w i)) fuel dummy dummy) =
  let d = K.ideal a in let test = (observer f o fuel).observe in
  [@@FStar.Attributes.inline_let_vc] let rv = N.revealed w i in
  assert (M.ideal_answer test w i == K.joint d d (M.trial test w.public_log i rv));
  joint a f o fuel w.public_log i rv;
  R.exact a (K.ideal a) (o.records w.public_log i rv) fuel dummy f;
  R.independent a (o.records w.public_log i rv) fuel dummy

private let row (#s:Type0) (a:C.aead_alg) (f:R.family a false) (g:R.family a true)
  (o:strategy) (fuel:nat) (w:N.world s) (i:N.sid)
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Lemma (Game.gap_le (M.ideal_answer (observer f o fuel).observe w i)
    (M.ideal_answer (observer g o fuel).observe w i) (2.0R *. (of_int fuel *. auth +. priv))) =
  match N.nominated_keys w i with | None -> () | Some _ ->
    present a false f o fuel w i; present a true g o fuel w i;
    X.security a (o.records w.public_log i (N.revealed w i)) fuel auth priv

private let mean (#s:Type0) (d:N.law s) (f g:s -> Tot real) (loss:real)
  (h:(v:s -> Lemma (Game.gap_le (f v) (g v) loss))) :
  Lemma (Game.gap_le (D.expect d f) (D.expect d g) loss) =
  FStar.Classical.forall_intro h; Game.average_gap d f g loss

private let kernel (#s:Type0) (a:C.aead_alg) (f:R.family a false) (g:R.family a true)
  (o:strategy) (fuel:nat) (b:N.limits) (k:N.kernel s)
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Lemma (Game.gap_le (M.run b k (observer f o fuel)) (M.run b k (observer g o fuel))
    (2.0R *. (of_int fuel *. auth +. priv))) =
  let l = observer f o fuel in let r = observer g o fuel in let loss = 2.0R *. (of_int fuel *. auth +. priv) in
  let one (w:N.world s) : Lemma (Game.gap_le (M.terminal l w) (M.terminal r w) loss) =
    mean (o.nominate w.public_log) (M.ideal_answer l.observe w) (M.ideal_answer r.observe w) loss
      (fun i -> row a f g o fuel w i auth priv) in
  mean (N.real b k o.prefix) (M.terminal l) (M.terminal r) loss one

let observers (#t:Type0) (#a:C.aead_alg) (f:C.aead_key a -> Tot X.machine)
  (o:N.public_setup -> t -> strategy) (fuel:nat) (pub:N.public_setup) (rho:t) = observer f (o pub rho) fuel

unfold let strategy_for (#t:Type0) (#a:C.aead_alg) (x:T.expand a) (f:R.family a false)
  (o:N.public_setup -> t -> strategy) (fuel:nat) =
  fun pub rho -> M.adversary x (observers f o fuel pub rho)

let security (#s #t:Type0) (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (o:N.public_setup -> t -> strategy) (fuel:nat) (f:R.family a false) (g:R.family a true)
  (auth_key app:real) (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Lemma (requires N.meets_budget b setup coins (strategy_for x f o fuel) auth_key app)
    (ensures Game.gap_le
      (On.bit (N.experiments b setup coins (strategy_for x f o fuel) N.App0Real))
      (D.expect setup (M.at b coins (observers g o fuel)))
      ((app +. (prf +. prf)) +. 2.0R *. (of_int fuel *. auth +. priv))) =
  let l = observers f o fuel in let r = observers g o fuel in
  let loss = 2.0R *. (of_int fuel *. auth +. priv) in
  let one (z:N.setup s) : Lemma (Game.gap_le (M.at b coins l z) (M.at b coins r z) loss) =
    let (|pub,k|) = z in
    assert (M.at b coins l (|pub,k|) == D.expect coins (fun rho -> M.run b k (l pub rho))) by (FStar.Tactics.trefl ());
    assert (M.at b coins r (|pub,k|) == D.expect coins (fun rho -> M.run b k (r pub rho))) by (FStar.Tactics.trefl ());
    mean coins (fun rho -> M.run b k (l pub rho)) (fun rho -> M.run b k (r pub rho)) loss
      (fun rho -> kernel a f g (o pub rho) fuel b k auth priv) in
  M.security a x h b setup coins (observers f o fuel) auth_key app prf;
  mean setup (M.at b coins (observers f o fuel)) (M.at b coins (observers g o fuel)) loss one;
  Game.triangle (On.bit (N.experiments b setup coins (fun pub rho -> M.adversary x (observers f o fuel pub rho)) N.App0Real))
    (D.expect setup (M.at b coins (observers f o fuel))) (D.expect setup (M.at b coins (observers g o fuel)))
    (app +. (prf +. prf)) loss
