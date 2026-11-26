module Atlas.KeySchedule.ActiveTrafficPRF

open FStar.Real
module T = Atlas.KeySchedule.ActiveTrafficFinished
module Block = Atlas.KeySchedule.TrafficExpandBlock
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module F = Atlas.KeySchedule.ActiveFinished
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module E = Atlas.KeySchedule.Encoding
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.Entropy
module G = SSProve.Game

type input = b:B.bytes{B.length b <= 32}
type hash = F.word -> input -> F.word
let realizes (h:hash) = forall s m. h s m == C.hmac_sha256 s m
let concrete () : GTot (h:hash{realizes h}) =
  let table = Atlas.KeySchedule.Finite.tabulate2 32 32 (fun k m -> C.hmac_sha256 (E.to_bytes k) (E.to_bytes m)) (B.zeros 32) in
  let h (s:F.word) (m:input) = table (E.from_bytes s) (E.from_bytes m) in
  let law (s:F.word) (m:input) : Lemma (h s m == C.hmac_sha256 s m) = E.bytes_inverse s; E.bytes_inverse m in
  FStar.Classical.forall_intro (fun s -> FStar.Classical.forall_intro (law s));
  h

type code = O.code input (fun _ -> F.word) bool
type table = list (input & F.word)
let rec get (t:table) (m:input) : Tot (option F.word) (decreases t) =
  match t with | [] -> None | (x,v)::tl -> if x = m then Some v else get tl m
let add (m:input) (t:table) (v:F.word) : F.word & table = v,(m,v)::t
let rf (m:input) (t:table) = match get t m with
  | Some v -> D.Return (v,t) | None -> D.map (add m t) (U.sample 32)
let real_game (h:hash) (p:code) = D.expect (U.sample 32) (fun s -> D.expect (O.run p (fun m () -> D.Return (h s m,())) ()) F.hit)
unfold let ideal_game (p:code) = D.expect (O.run p rf []) F.hit
let prf (h:hash) (q:nat) (eps:real) = forall (p:code). Q.bounded p q ==> G.gap_le (real_game h p) (ideal_game p) eps

type inputs = {key:input;iv:input;fin:input}
let messages (a:C.aead_alg) : GTot (ms:inputs{ms.key == Block.message a T.RecordKey /\
  ms.iv == Block.message a T.RecordIV /\ ms.fin == Block.message a T.Finished /\
  ms.key <> ms.iv /\ ms.key <> ms.fin /\ ms.iv <> ms.fin}) =
  Block.separated a;
  {key=Block.message a T.RecordKey;iv=Block.message a T.RecordIV;fin=Block.message a T.Finished}

type experiment = F.word -> F.word -> F.word -> D.dist bool
let mean (f:F.word -> real) = D.expect (U.sample 32) f
let leaf (e:experiment) (k v f:F.word) = Online.bit (e k v f)
let row (e:experiment) (k v:F.word) = mean (leaf e k v)
let plane (e:experiment) (k:F.word) = mean (row e k)
unfold let last (ms:inputs) (e:experiment) (k v:F.word) : code = O.Call ms.fin (fun f -> O.sample (e k v f))
unfold let middle (ms:inputs) (e:experiment) (k:F.word) : code = O.Call ms.iv (last ms e k)
unfold let reduce (ms:inputs) (e:experiment) : code = O.Call ms.key (middle ms e)

let calls (ms:inputs) (e:experiment) : Lemma (Q.bounded (reduce ms e) 3) =
  let one k v : Lemma (Q.bounded (last ms e k v) 1) =
    FStar.Classical.forall_intro (fun f -> T.no_calls #input #(fun _ -> F.word) (e k v f));
    Q.call ms.fin (fun f -> O.sample (e k v f)) 0 in
  let two k : Lemma (Q.bounded (middle ms e k) 2) =
    FStar.Classical.forall_intro (one k); Q.call ms.iv (last ms e k) 1 in
  FStar.Classical.forall_intro two; Q.call ms.key (middle ms e) 2

let sample_bit (#s:Type0) (d:D.dist bool) (step:O.handler input (fun _ -> F.word) s) (st:s)
  : Lemma (D.expect (O.run (O.sample d) step st) F.hit == Online.bit d) =
  O.run_sample d step st F.hit;
  D.expect_ext d (fun b -> F.hit (b,st)) (D.indicator (fun (b:bool) -> b))

let real_run (ms:inputs) (e:experiment) (h:hash) (s:F.word) : Lemma
  (D.expect (O.run (reduce ms e) (fun m () -> D.Return (h s m,())) ()) F.hit ==
    Online.bit (e (h s ms.key) (h s ms.iv) (h s ms.fin))) =
  let step (m:input) () = D.Return (h s m,()) in
  let d = e (h s ms.key) (h s ms.iv) (h s ms.fin) in
  assert_norm (O.run (reduce ms e) step () == O.run (O.sample #input #(fun _ -> F.word) d) step ());
  sample_bit d step ()

let fresh (p:code) (m:input) (k:F.word -> code) (t:table) (score:F.word -> real)
  : Lemma (requires p == O.Call m k /\ get t m == None /\ (forall v. D.expect (O.run (k v) rf ((m,v)::t)) F.hit == score v))
    (ensures D.expect (O.run p rf t) F.hit == mean score) =
  O.run_call m k rf t F.hit;
  D.expect_map_as (U.sample 32) (add m t) (fun ys -> D.expect (O.run (k (fst ys)) rf (snd ys)) F.hit) score

let ideal (ms:inputs{ms.key <> ms.iv /\ ms.key <> ms.fin /\ ms.iv <> ms.fin}) (e:experiment)
  : Lemma (ideal_game (reduce ms e) == mean (plane e)) =
  let one k v : Lemma (D.expect (O.run (last ms e k v) rf [(ms.iv,v);(ms.key,k)]) F.hit ==
    row e k v) =
    let t = [(ms.iv,v);(ms.key,k)] in
    assert_norm (last ms e k v == O.Call ms.fin (fun f -> O.sample (e k v f)));
    FStar.Classical.forall_intro (fun f -> sample_bit (e k v f) rf ((ms.fin,f)::t));
    fresh (last ms e k v) ms.fin (fun f -> O.sample (e k v f)) t (leaf e k v) in
  let two k : Lemma (D.expect (O.run (middle ms e k) rf [(ms.key,k)]) F.hit ==
    plane e k) =
    FStar.Classical.forall_intro (one k);
    assert_norm (middle ms e k == O.Call ms.iv (last ms e k));
    fresh (middle ms e k) ms.iv (last ms e k) [(ms.key,k)] (row e k) in
  FStar.Classical.forall_intro two;
  assert_norm (reduce ms e == O.Call ms.key (middle ms e));
  fresh (reduce ms e) ms.key (middle ms e) [] (plane e)

let truncate (a:C.aead_alg) (mac:F.mac) (ctx:T.context a) : experiment =
  fun k v f -> T.trial mac ctx (B.take (C.aead_key_len a) k) (B.take 12 v) f

let security (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:hash{realizes h}) (mac:F.mac{F.realizes mac}) (q:nat)
  (ctx:T.context a{forall k v. Q.bounded (ctx k v) q}) (eps_label eps_mac:real)
  : Lemma (requires prf h 3 eps_label /\ F.prf mac (q+1) eps_mac)
    (ensures D.expect (U.sample 32) (fun s ->
      Online.bit (T.trial mac ctx (x s T.RecordKey) (x s T.RecordIV) (x s T.Finished))) <=.
      eps_label +. of_int q *. (eps_mac +. F.point)) =
  let ms = messages a in let e = truncate a mac ctx in let p = reduce ms e in
  calls ms e; ideal ms e;
  let bound = of_int q *. (eps_mac +. F.point) in
  let one (k v:F.word) : Lemma (row e k v <=. bound) =
    let c = ctx (B.take (C.aead_key_len a) k) (B.take 12 v) in
    Online.security mac q c eps_mac;
    D.expect_ext (U.sample 32) (leaf e k v) (fun f -> Online.bit (Online.run c (mac f) [])) in
  let two (k:F.word) : Lemma (plane e k <=. bound) =
    FStar.Classical.forall_intro (one k);
    T.average 32 (row e k) bound in
  FStar.Classical.forall_intro two;
  T.average 32 (plane e) bound;
  assert (ideal_game p <=. bound);
  assert (G.gap_le (real_game h p) (ideal_game p) eps_label);
  let law (s:F.word) : Lemma (D.expect (O.run p (fun m () -> D.Return (h s m,())) ()) F.hit ==
    Online.bit (T.trial mac ctx (x s T.RecordKey) (x s T.RecordIV) (x s T.Finished))) =
    real_run ms e h s;
    Block.block a T.RecordKey s; Block.block a T.RecordIV s; Block.block a T.Finished s;
    FStar.Seq.lemma_eq_intro (B.take 32 (h s ms.fin)) (h s ms.fin) in
  FStar.Classical.forall_intro law;
  D.expect_ext (U.sample 32) (fun s -> D.expect (O.run p (fun m () -> D.Return (h s m,())) ()) F.hit)
    (fun s -> Online.bit (T.trial mac ctx (x s T.RecordKey) (x s T.RecordIV) (x s T.Finished)))
