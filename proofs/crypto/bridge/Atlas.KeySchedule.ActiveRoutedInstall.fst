module Atlas.KeySchedule.ActiveRoutedInstall

open FStar.Real
module F = TLS.OutputFunctionality
module App = Atlas.KeySchedule.ActiveAppInstall
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module R = Atlas.KeySchedule.ActiveFinishedRouter
module S = Atlas.KeySchedule.ActiveOutputSlots
module M = Atlas.KeySchedule.ActiveFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module T = Atlas.KeySchedule.ActiveTrafficFinished
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.Encoding
module Sec = TLS.Secrets
module E = SSProve.Stopped
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.Entropy

type suffix (h:I.handle) (a:C.aead_alg) = C.aead_key a -> C.aead_nonce -> R.program h

let ctx (#h:I.handle) (#a:C.aead_alg) (p:suffix h a) (t:S.slots) : T.context a =
  fun k iv -> R.compile (p k iv) t

let local (#h:I.handle) (#a:C.aead_alg) (p:suffix h a) (x:T.expand a) (mac:M.mac) (s:F.state) (k:M.word) =
  R.run (p (x k T.RecordKey) (x k T.RecordIV)) F.step s (mac (x k T.Finished)) []

let observed (#h:I.handle) (#a:C.aead_alg) (p:suffix h a) (x:T.expand a) (mac:M.mac) (s:F.state) =
  I.read h (local p x mac s) s

let trial (#h:I.handle) (#a:C.aead_alg) (p:suffix h a) (x:T.expand a) (mac:M.mac) (s:F.state) =
  D.expect (F.step (F.Fresh h) s) (Loss.observe (observed p x mac))

let routed (h:I.handle) (a:C.aead_alg) (s:F.state{Atlas.KeySchedule.ActiveFirstIssuance.absent h s})
  (t:S.slots{S.agrees s t}) (p:suffix h a) (x:T.expand a) (mac:M.mac)
  : Lemma (trial p x mac s <=. I.generate h (I.success x mac (ctx p t)) s) =
  let d = Sec.uniform 256 in
  let f = I.success x mac (ctx p t) in
  let left = Loss.observe (observed p x mac) in let right = Loss.observe (I.read h f) in
  let out = Loss.outcome h s in
  let small k = D.expect (out k) left in let large k = D.expect (out k) right in
  let one (key:SSProve.Word.word 256) : Lemma (small key <=. large key) =
    let next = App.install h s key in let k = X.decode key in
    App.installed h s key; App.read h key next;
    S.inserted s t h true key;
    let t' = S.put t h true key in
    assert (S.agrees next t' /\ Atlas.KeySchedule.ActiveHiddenOutput.related h t' t);
    R.routed (p (x k T.RecordKey) (x k T.RecordIV)) next t' t (mac (x k T.Finished)) [];
    match TLS.Log.collision_action TLS.Log.F 0 true key (s TLS.Types.SHT).log.entries with
    | TLS.Log.Allow | TLS.Log.Win | TLS.Log.Abort -> () in
  FStar.Classical.forall_intro one;
  let bits = SSProve.Word.uniform 256 in
  assert (Sec.uniform 256 == D.map #(SSProve.Word.word 256) #Sec.secret (fun k -> k) (SSProve.Word.uniform 256))
    by (FStar.Tactics.trefl ());
  D.supported_all bits (fun k -> small k <=. large k);
  D.supported_map #(SSProve.Word.word 256) #Sec.secret bits (fun k -> k) (fun k -> small k <=. large k);
  D.expect_mono d small large;
  Loss.law h s;
  D.expect_bind d out left; D.expect_bind d out right;
  D.expect_ext d small (fun key -> D.expect (out key) left);
  D.expect_ext d large (fun key -> D.expect (out key) right)

let security (h:I.handle) (a:C.aead_alg) (s:F.state{Atlas.KeySchedule.ActiveFirstIssuance.absent h s})
  (t:S.slots{S.agrees s t}) (q:nat) (p:suffix h a{forall k iv. R.cost (p k iv) q})
  (x:T.expand a{forall k l. x k l == T.native a k l})
  (prf:P.hash{P.realizes prf}) (mac:M.mac{M.realizes mac}) (eps_label eps_mac:real)
  : Lemma (requires P.prf prf 3 eps_label /\ M.prf mac (q+1) eps_mac)
    (ensures trial p x mac s <=. eps_label +. of_int q *. (eps_mac +. M.point)) =
  routed h a s t p x mac;
  FStar.Classical.forall_intro (fun k -> FStar.Classical.forall_intro (fun iv -> R.bounded (p k iv) t q));
  I.security a h s x prf mac q (ctx p t) eps_label eps_mac
