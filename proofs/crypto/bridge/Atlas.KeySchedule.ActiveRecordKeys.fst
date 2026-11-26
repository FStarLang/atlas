module Atlas.KeySchedule.ActiveRecordKeys

open FStar.Real
module P = Atlas.KeySchedule.ActiveTrafficPRF
module T = Atlas.KeySchedule.ActiveTrafficFinished
module Block = Atlas.KeySchedule.TrafficExpandBlock
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module F = Atlas.KeySchedule.ActiveFinished
module On = Atlas.KeySchedule.ActiveFinishedOnline
module U = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module G = SSProve.Game

type material (a:C.aead_alg) = C.aead_key a & C.aead_nonce
type trial (a:C.aead_alg) = material a -> D.dist bool
let derived (#a:C.aead_alg) (x:T.expand a) (s:F.word) : material a = x s T.RecordKey,x s T.RecordIV
let truncate (a:C.aead_alg) (k v:F.word) : material a = B.take (C.aead_key_len a) k,B.take 12 v
unfold let ivs (a:C.aead_alg) (k:F.word) = D.map (truncate a k) (U.sample 32)
unfold let ideal (a:C.aead_alg) = D.bind (U.sample 32) (ivs a)
let real_keys (#a:C.aead_alg) (x:T.expand a) = D.map (derived x) (U.sample 32)
let score (#a:C.aead_alg) (e:trial a) (m:material a) = On.bit (e m)
let last (#a:C.aead_alg) (e:trial a) (k v:F.word) : P.code = O.sample (e (truncate a k v))
let middle (#a:C.aead_alg) (ms:P.inputs) (e:trial a) (k:F.word) : P.code = O.Call ms.iv (last e k)
let reduce (#a:C.aead_alg) (ms:P.inputs) (e:trial a) : P.code = O.Call ms.key (middle ms e)

let calls (#a:C.aead_alg) (ms:P.inputs) (e:trial a) : Lemma (Q.bounded (reduce ms e) 2) =
  let one (k:F.word) : Lemma (Q.bounded (middle ms e k) 1) =
    FStar.Classical.forall_intro (fun v -> T.no_calls #P.input #(fun _ -> F.word) (e (truncate a k v)));
    Q.call ms.iv (last e k) 0 in
  FStar.Classical.forall_intro one; Q.call ms.key (middle ms e) 1

private let real_run (#a:C.aead_alg) (ms:P.inputs) (h:P.hash) (s:F.word) (e:trial a) :
  Lemma (D.expect (O.run (reduce ms e) (fun m () -> D.Return (h s m,())) ()) F.hit ==
    score e (truncate a (h s ms.key) (h s ms.iv))) =
  let step m () = D.Return (h s m,()) in
  O.run_call ms.key (middle ms e) step () F.hit;
  O.run_call ms.iv (last e (h s ms.key)) step () F.hit;
  P.sample_bit (e (truncate a (h s ms.key) (h s ms.iv))) step ()

private let real_score (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (e:trial a) (ms:P.inputs{ms.key == Block.message a T.RecordKey /\ ms.iv == Block.message a T.RecordIV}) :
  Lemma (P.real_game h (reduce ms e) == D.expect (real_keys x) (score e)) =
  let p = reduce ms e in
  let real (s:F.word) = D.expect (O.run p (fun m () -> D.Return (h s m,())) ()) F.hit in
  let each (s:F.word) : Lemma (real s == score e (derived x s)) =
    real_run ms h s e;
    Block.block a T.RecordKey s; Block.block a T.RecordIV s in
  FStar.Classical.forall_intro each;
  D.expect_map_as (U.sample 32) (derived x) (score e) real;
  assert (P.real_game h p == D.expect (U.sample 32) (fun s ->
    D.expect (O.run p (fun m () -> D.Return (h s m,())) ()) F.hit)) by (FStar.Tactics.trefl ());
  D.expect_ext (U.sample 32) real (fun s -> D.expect (O.run p (fun m () -> D.Return (h s m,())) ()) F.hit)

private let mean_eq (f:F.word -> Tot real) : Lemma (P.mean f == D.expect (U.sample 32) f) = ()
private let leaf (#a:C.aead_alg) (e:trial a) (k v:F.word) = score e (truncate a k v)
private let ideal_score (a:C.aead_alg) (e:trial a) (ms:P.inputs{ms.key <> ms.iv}) :
  Lemma (P.ideal_game (reduce ms e) == D.expect (ideal a) (score e)) =
  let p = reduce ms e in
  let row (k:F.word) = P.mean (leaf e k) in
  let one (k:F.word) : Lemma (D.expect (O.run (middle ms e k) P.rf [(ms.key,k)]) F.hit == row k) =
    FStar.Classical.forall_intro (fun v -> P.sample_bit (e (truncate a k v)) P.rf [(ms.iv,v);(ms.key,k)]);
    P.fresh (middle ms e k) ms.iv (last e k) [(ms.key,k)] (leaf e k) in
  FStar.Classical.forall_intro one; P.fresh p ms.key (middle ms e) [] row;
  let inner (k:F.word) : Lemma (D.expect (ivs a k) (score e) == row k) =
    mean_eq (leaf e k); D.expect_map_as (U.sample 32) (truncate a k) (score e) (leaf e k) in
  FStar.Classical.forall_intro inner; D.expect_bind (U.sample 32) (ivs a) (score e);
  mean_eq row; D.expect_ext (U.sample 32) (fun k -> D.expect (ivs a k) (score e)) row

let security (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (e:trial a) (eps:real{P.prf h 2 eps}) :
  Lemma (G.gap_le (D.expect (real_keys x) (score e)) (D.expect (ideal a) (score e)) eps) =
  let ms = P.messages a in let p = reduce ms e in calls ms e;
  real_score a x h e ms; ideal_score a e ms;
  assert (G.gap_le (P.real_game h p) (P.ideal_game p) eps)

type joint_trial (a:C.aead_alg) = material a -> trial a
let after_server (#a:C.aead_alg) (server:D.dist (material a)) (e:joint_trial a) : trial a =
  fun c -> D.bind server (e c)
let joint (#a:C.aead_alg) (client server:D.dist (material a)) (e:joint_trial a) =
  D.expect client (score (after_server server e))

let server_score (#a:C.aead_alg) (server:D.dist (material a)) (e:joint_trial a) (c:material a) :
  Lemma (score (after_server server e) c == D.expect server (score (e c))) =
  D.expect_bind server (e c) (D.indicator (fun (b:bool) -> b));
  D.expect_ext server (fun s -> D.expect (e c s) (D.indicator (fun (b:bool) -> b))) (score (e c))

let joint_security (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (e:joint_trial a) (eps:real{P.prf h 2 eps}) :
  Lemma (G.gap_le (joint (real_keys x) (real_keys x) e) (joint (ideal a) (ideal a) e) (eps +. eps)) =
  let r = real_keys x in let i = ideal a in
  let f = score (after_server r e) in let g = score (after_server i e) in
  let each (c:material a) : Lemma (G.gap_le (f c) (g c) eps) =
    server_score r e c; server_score i e c; security a x h (e c) eps in
  FStar.Classical.forall_intro each;
  U.normalized 32; D.expect_map (U.sample 32) (derived x) (fun _ -> 1.0R);
  G.average_gap r f g eps;
  security a x h (after_server i e) eps;
  G.triangle (D.expect r f) (D.expect r g) (D.expect i g) eps eps
