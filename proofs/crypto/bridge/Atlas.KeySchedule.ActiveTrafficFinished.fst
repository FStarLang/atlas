module Atlas.KeySchedule.ActiveTrafficFinished

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module F = Atlas.KeySchedule.ActiveFinished
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.Entropy
module G = SSProve.Game
module E = Atlas.KeySchedule.Encoding

type label = | RecordKey | RecordIV | Finished
let width (a:C.aead_alg) (l:label) : nat = match l with
  | RecordKey -> C.aead_key_len a | RecordIV -> 12 | Finished -> 32
let answer (a:C.aead_alg) (l:label) = B.bytes_of_len (width a l)
type family (a:C.aead_alg) = l:label -> answer a l
type expand (a:C.aead_alg) = F.word -> family a
let native (a:C.aead_alg) (s:F.word) (l:label) : GTot (answer a l) =
  match l with | RecordKey -> K.derive_aead_key a s | RecordIV -> K.derive_aead_iv s | Finished -> K.finished_key s
let concrete (a:C.aead_alg) : GTot (f:expand a{forall s l. f s l == native a s l}) =
  let table (l:label) = Atlas.KeySchedule.Finite.tabulate 32 (fun xs ->
    if B.length (E.to_bytes xs) = 32 then native a (E.to_bytes xs) l else B.zeros (width a l))
    (B.zeros (width a l)) in
  let k = table RecordKey in let iv = table RecordIV in let fin = table Finished in
  let f (s:F.word) (l:label) : answer a l = let xs = E.from_bytes s in
    match l with | RecordKey -> k xs | RecordIV -> iv xs | Finished -> fin xs in
  let law (s:F.word) (l:label) : Lemma (f s l == native a s l) =
    E.bytes_inverse s; match l with | RecordKey | RecordIV | Finished -> () in
  FStar.Classical.forall_intro (fun s -> FStar.Classical.forall_intro (law s));
  f

type test (a:C.aead_alg) = O.code label (answer a) bool
let evaluator (#a:C.aead_alg) (f:family a) : O.handler label (answer a) unit =
  fun l () -> D.Return (f l,())
let score (#a:C.aead_alg) (p:test a) (f:family a) =
  D.expect (O.run p (evaluator f) ()) F.hit
let lookup (#a:C.aead_alg) (key:C.aead_key a) (iv:C.aead_nonce) (fin:F.word) : family a =
  fun l -> match l with | RecordKey -> key | RecordIV -> iv | Finished -> fin

// The random function is sampled eagerly on its three distinct TLS labels.
// Consistency includes tests that query them out of order or repeatedly.
let real_game (#a:C.aead_alg) (x:expand a) (p:test a) = D.expect (U.sample 32) (fun s -> score p (x s))
let ideal_game (#a:C.aead_alg) (p:test a) =
  D.expect (U.sample (C.aead_key_len a)) (fun key ->
    D.expect (U.sample 12) (fun iv -> D.expect (U.sample 32) (fun fin -> score p (lookup #a key iv fin))))
let prf (#a:C.aead_alg) (x:expand a) (eps:real) : prop =
  forall (p:test a). Q.bounded p 3 ==> G.gap_le (real_game x p) (ideal_game p) eps

type context (a:C.aead_alg) = C.aead_key a -> C.aead_nonce -> Online.attacker
let trial (#a:C.aead_alg) (mac:F.mac) (ctx:context a) (key:C.aead_key a) (iv:C.aead_nonce) (fin:F.word) =
  Online.run (ctx key iv) (mac fin) []
let reduction (#a:C.aead_alg) (mac:F.mac) (ctx:context a) : test a =
  O.Call RecordKey (fun key -> O.Call RecordIV (fun iv -> O.Call Finished (fun fin ->
    O.sample (trial mac ctx key iv fin))))

let rec no_calls (#q:Type0) (#r:q -> Type0) (#a:Type0) (d:D.dist a) : Lemma
  (Q.bounded (O.sample #q #r d) 0) (decreases d) =
  match d with
  | D.Choice l u | D.Weighted _ l u -> no_calls #q #r l; no_calls #q #r u
  | _ -> ()

let three (#a:C.aead_alg) (mac:F.mac) (ctx:context a) : Lemma (Q.bounded (reduction mac ctx) 3) =
  let last k iv v : test a = O.sample (trial mac ctx k iv v) in
  let middle k iv : test a = O.Call Finished (last k iv) in
  let first k : test a = O.Call RecordIV (middle k) in
  let one k iv : Lemma (Q.bounded (middle k iv) 1) =
    FStar.Classical.forall_intro (fun v -> no_calls #label #(answer a) (trial mac ctx k iv v));
    Q.call Finished (last k iv) 0 in
  let two k : Lemma (Q.bounded (first k) 2) =
    FStar.Classical.forall_intro (one k);
    Q.call RecordIV (middle k) 1 in
  FStar.Classical.forall_intro two;
  Q.call RecordKey first 2

let evaluate (#a:C.aead_alg) (mac:F.mac) (ctx:context a) (f:family a)
  : Lemma (score (reduction mac ctx) f == Online.bit (trial mac ctx (f RecordKey) (f RecordIV) (f Finished))) =
  let d = trial mac ctx (f RecordKey) (f RecordIV) (f Finished) in
  assert_norm (O.run (reduction mac ctx) (evaluator f) () == O.run (O.sample #label #(answer a) d) (evaluator f) ());
  O.run_sample d (evaluator f) () F.hit;
  D.expect_ext d (fun b -> F.hit (b,())) (D.indicator (fun (b:bool) -> b))

let average (n:nat) (f:B.bytes_of_len n -> real) (bound:real)
  : Lemma (requires forall v. f v <=. bound) (ensures D.expect (U.sample n) f <=. bound) =
  U.normalized n;
  D.supported_all (U.sample n) (fun v -> f v <=. bound);
  D.expect_mono (U.sample n) f (fun _ -> bound);
  D.expect_scale (U.sample n) bound (fun _ -> 1.0R);
  D.expect_ext (U.sample n) (fun _ -> bound *. 1.0R) (fun _ -> bound)

let security (#a:C.aead_alg) (x:expand a) (mac:F.mac{F.realizes mac}) (q:nat)
  (ctx:context a{forall key iv. Q.bounded (ctx key iv) q}) (eps_expand eps_mac:real)
  : Lemma (requires prf x eps_expand /\ F.prf mac (q+1) eps_mac)
    (ensures D.expect (U.sample 32) (fun s -> Online.bit (trial mac ctx (x s RecordKey) (x s RecordIV) (x s Finished))) <=.
      eps_expand +. of_int q *. (eps_mac +. F.point)) =
  let p = reduction mac ctx in let bound = of_int q *. (eps_mac +. F.point) in
  three mac ctx;
  FStar.Classical.forall_intro (fun (s:F.word) -> evaluate mac ctx (x s));
  D.expect_ext (U.sample 32) (fun s -> score p (x s))
    (fun s -> Online.bit (trial mac ctx (x s RecordKey) (x s RecordIV) (x s Finished)));
  let inner (k:C.aead_key a) (iv:C.aead_nonce) : Lemma
    (D.expect (U.sample 32) (fun v -> score p (lookup #a k iv v)) <=. bound) =
    FStar.Classical.forall_intro (fun (v:F.word) -> evaluate mac ctx (lookup #a k iv v));
    D.expect_ext (U.sample 32) (fun v -> score p (lookup #a k iv v))
      (fun v -> Online.bit (Online.run (ctx k iv) (mac v) []));
    Online.security mac q (ctx k iv) eps_mac in
  let outer (k:C.aead_key a) : Lemma
    (D.expect (U.sample 12) (fun iv -> D.expect (U.sample 32) (fun v -> score p (lookup #a k iv v))) <=. bound) =
    FStar.Classical.forall_intro (inner k);
    average 12 (fun iv -> D.expect (U.sample 32) (fun v -> score p (lookup #a k iv v))) bound in
  FStar.Classical.forall_intro outer;
  average (C.aead_key_len a) (fun k ->
    D.expect (U.sample 12) (fun iv -> D.expect (U.sample 32) (fun v -> score p (lookup #a k iv v)))) bound
