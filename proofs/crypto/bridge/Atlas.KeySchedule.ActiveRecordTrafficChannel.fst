module Atlas.KeySchedule.ActiveRecordTrafficChannel

open FStar.Real
module X = Atlas.KeySchedule.ActiveRecordDuplex
module K = Atlas.KeySchedule.ActiveRecordKeys
module F = Atlas.KeySchedule.Finite
module E = Atlas.KeySchedule.Encoding
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Game = SSProve.Game

// The PRF adversary needs a total continuation for *every* key returned
// by its oracle, not just an equality at two privately sampled keys.
type family (a:C.aead_alg) (dummy:bool) = f:(C.aead_key a -> Tot X.machine){
  forall (m:K.material a). f (fst m) == X.endpoint a m dummy}

let channel (a:C.aead_alg) (dummy:bool) : GTot (family a dummy) =
  let default (_:X.request) (log:list Atlas.KeySchedule.ActiveRecordOpening.entry) = None,log in
  let spec k = let key = E.to_bytes k in if B.length key = C.aead_key_len a
    then X.endpoint a (key,B.zeros 12) dummy else default in
  let table = F.tabulate (C.aead_key_len a) spec default in
  let f (key:C.aead_key a) = table (E.from_bytes key) in
  introduce forall (m:K.material a). f (fst m) == X.endpoint a m dummy with (
    let key,iv = m in E.bytes_inverse key);
  f

let trial (#a:C.aead_alg) (f:C.aead_key a -> Tot X.machine) (p:X.adversary) (fuel:nat) : K.joint_trial a =
  fun (lk,liv) (rk,riv) -> D.Return (X.run (X.machines (f lk) (f rk)) (p liv riv) X.empty_logs X.update fuel)

unfold let outcome (#a:C.aead_alg) (d:D.dist (K.material a)) (p:X.adversary) (fuel:nat) (dummy:bool) =
  G.expect d (fun l -> G.probability d (X.experiment a p fuel dummy dummy l))

private let agrees (#s:Type0) (d:D.dist s) (f:s -> GTot real) (g:s -> Tot real) :
  Lemma (requires forall v. f v == g v) (ensures G.expect d f == D.expect d g) =
  D.supported_all d (fun v -> f v == g v); G.agrees d f g

let exact (a:C.aead_alg) (d:D.dist (K.material a)) (p:X.adversary) (fuel:nat) (dummy:bool) (f:family a dummy) :
  Lemma (K.joint d d (trial f p fuel) == outcome d p fuel dummy) =
  let t = trial f p fuel in
  let row (l:K.material a) : Lemma (G.probability d (X.experiment a p fuel dummy dummy l) == K.score (K.after_server d t) l) =
    let one (r:K.material a) : Lemma (G.indicator (X.experiment a p fuel dummy dummy l) r == K.score (t l) r) =
      let lk,liv = l in let rk,riv = r in
      assert (f lk == X.endpoint a l dummy /\ f rk == X.endpoint a r dummy);
      if X.experiment a p fuel dummy dummy l r then () else () in
    FStar.Classical.forall_intro one;
    agrees d (G.indicator (X.experiment a p fuel dummy dummy l)) (K.score (t l));
    K.server_score d t l in
  FStar.Classical.forall_intro row;
  agrees d (fun l -> G.probability d (X.experiment a p fuel dummy dummy l)) (K.score (K.after_server d t))

let independent (a:C.aead_alg) (p:X.adversary) (fuel:nat) (dummy:bool) :
  Lemma (outcome (K.ideal a) p fuel dummy == X.score a p fuel dummy dummy) =
  let d = K.ideal a in
  let row (l:K.material a) : Lemma (G.probability d (X.experiment a p fuel dummy dummy l) ==
    X.conditional d (X.experiment a p fuel) true dummy dummy l) =
    X.ext d (G.indicator (X.experiment a p fuel dummy dummy l))
      (G.indicator (X.bit a p fuel true dummy dummy l)) in
  FStar.Classical.forall_intro row;
  X.ext d (fun l -> G.probability d (X.experiment a p fuel dummy dummy l))
    (X.conditional d (X.experiment a p fuel) true dummy dummy)

let security (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (p:X.adversary) (fuel:nat) (prf:real{P.prf h 2 prf})
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Lemma (Game.gap_le (outcome (K.real_keys x) p fuel false) (X.score a p fuel true true)
    ((prf +. prf) +. 2.0R *. (of_int fuel *. auth +. priv))) =
  let f = channel a false in let t = trial f p fuel in
  exact a (K.real_keys x) p fuel false f; exact a (K.ideal a) p fuel false f;
  K.joint_security a x h t prf; independent a p fuel false;
  X.security a p fuel auth priv;
  Game.triangle (outcome (K.real_keys x) p fuel false) (X.score a p fuel false false)
    (X.score a p fuel true true) (prf +. prf) (2.0R *. (of_int fuel *. auth +. priv))
