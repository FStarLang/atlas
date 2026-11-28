module Atlas.KeySchedule.ActiveAppKeyStream

// Lazy sampling for application traffic keys. Every honest 256-bit
// CAT/SAT issuance on a vacant address draws its value from a stream
// sampled up front instead of from a fresh uniform draw. Averaging over the
// stream gives exactly the output functionality, for every program and
// every stream length; when the stream is exhausted, issuance samples.

open TLS.Types
open FStar.Real
module F = TLS.OutputFunctionality
module K = TLS.Store
module H = TLS.Handles
module L = TLS.Log
module S = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Swap = Atlas.KeySchedule.EntropyFactor
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

type program (a:Type0) = O.code F.request F.response a

let sealed (h:H.output_handle) : bool =
  (H.name_of h = CAT || H.name_of h = SAT) && H.algorithm h = Some SHA256

let vacant (h:H.output_handle) (db:F.state) : bool = None? (L.query h (db (H.name_of h)).log)

let pops (q:F.request) (db:F.state) : bool =
  match q with | F.Fresh h -> sealed h && vacant h db | _ -> false

let place (h:H.output_handle) (v:S.secret) (db:F.state) : D.dist (E.result (unit & F.state)) =
  D.map (F.finish db (H.name_of h)) (K.commit L.F L.NoMap h true v (db (H.name_of h)))

type sstate = F.state & list S.secret

let keep (#r:Type0) (l:list S.secret) (z:E.result (r & F.state)) : E.result (r & sstate) =
  match z with | E.Win -> E.Win | E.Normal (v,db) -> E.Normal (v,(db,l))

let carry (#r:Type0) (l:list S.secret) (d:D.dist (E.result (r & F.state))) : D.dist (E.result (r & sstate)) =
  D.map (keep l) d

let carried (#r:Type0) (l:list S.secret) (d:D.dist (E.result (r & F.state))) (g:E.result (r & sstate) -> Tot real) :
  Lemma (D.expect (carry l d) g == D.expect d (fun z -> g (keep l z))) =
  D.expect_map d (keep l) g

let pop (q:F.request) (db:F.state) (v:S.secret) (rest:list S.secret) : D.dist (E.result (F.response q & sstate)) =
  match q as q' returns D.dist (E.result (F.response q' & sstate)) with
  | F.Fresh h -> carry rest (place h v db)
  | _ -> D.Abort

let step (q:F.request) (st:sstate) : D.dist (E.result (F.response q & sstate)) =
  match snd st with
  | v::rest -> if pops q (fst st) then pop q (fst st) v rest else carry (snd st) (F.step q (fst st))
  | [] -> carry (snd st) (F.step q (fst st))

let extend (d:D.dist (list S.secret)) (v:S.secret) : D.dist (list S.secret) =
  D.map (fun rest -> v::rest) d

let rec stream (m:nat) : Tot (D.dist (list S.secret)) (decreases m) =
  if m = 0 then D.Return []
  else D.bind (S.uniform 256) (extend (stream (m-1)))

let rec stream_mass (m:nat) : Lemma (ensures D.mass (stream m) == 1.0R) (decreases m) =
  if m = 0 then ()
  else (
    stream_mass (m-1); S.uniform_mass 256;
    let tail = extend (stream (m-1)) in
    assert (stream m == D.bind (S.uniform 256) tail);
    D.expect_bind (S.uniform 256) tail (fun _ -> 1.0R);
    let each (v:S.secret) : Lemma (D.expect (tail v) (fun _ -> 1.0R) == 1.0R) =
      D.expect_map (stream (m-1)) (fun rest -> v::rest) (fun _ -> 1.0R) in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) (fun v -> D.expect (tail v) (fun _ -> 1.0R)) (fun _ -> 1.0R))

let long (m:nat) (l:list S.secret) : prop = List.length l == m

let rec stream_length (m:nat) : Lemma (ensures D.supported (stream m) (long m)) (decreases m) =
  if m = 0 then ()
  else (
    stream_length (m-1);
    let tail = extend (stream (m-1)) in
    let each (v:S.secret) : Lemma (D.supported (tail v) (long m)) =
      D.supported_mono (stream (m-1)) (long (m-1)) (fun x -> long m (v::x));
      D.supported_map (stream (m-1)) (fun rest -> v::rest) (long m) in
    FStar.Classical.forall_intro each;
    assert (stream m == D.bind (S.uniform 256) tail);
    D.supported_all (S.uniform 256) (fun v -> D.supported (tail v) (long m));
    D.supported_bind (S.uniform 256) tail (long m))

let unfold_stream (m:pos) (g:list S.secret -> Tot real) :
  Lemma (D.expect (stream m) g ==
    D.expect (S.uniform 256) (fun v -> D.expect (stream (m-1)) (fun rest -> g (v::rest)))) =
  let tail = extend (stream (m-1)) in
  assert (stream m == D.bind (S.uniform 256) tail);
  D.expect_bind (S.uniform 256) tail g;
  FStar.Classical.forall_intro (fun v -> D.expect_map (stream (m-1)) (fun rest -> v::rest) g);
  D.expect_ext (S.uniform 256) (fun v -> D.expect (tail v) g)
    (fun v -> D.expect (stream (m-1)) (fun rest -> g (v::rest)))

// The functionality's honest issuance at a vacant sealed address is a
// uniform draw followed by the same placement the stream performs.
let sampled (h:H.output_handle) (db:F.state) (f:E.result (unit & F.state) -> Tot real) :
  Lemma (requires sealed h /\ vacant h db)
    (ensures D.expect (F.step (F.Fresh h) db) f ==
      D.expect (S.uniform 256) (fun v -> D.expect (place h v db) f)) =
  let n = H.name_of h in let z = S.zeros 256 in
  let tag = {K.algorithm=H.algorithm h;value=z} in
  assert (F.step (F.Fresh h) db == F.issue h true z db);
  Slots.issue_at db n h true z;
  let raw = K.set true L.F L.NoMap (Some (H.level h)) h true tag (db n) in
  let add (v:S.secret) = K.commit L.F L.NoMap h true v (db n) in
  K.set_fresh true L.F L.NoMap (Some (H.level h)) h true tag (db n);
  assert (List.length z == 256);
  D.bind_ext (S.uniform 256) (fun fresh -> K.commit L.F L.NoMap h true fresh (db n)) add;
  assert (raw == D.bind (S.uniform 256) add);
  D.expect_map raw (F.finish db n) f;
  D.expect_bind (S.uniform 256) add (fun x -> f (F.finish db n x));
  FStar.Classical.forall_intro (fun v -> D.expect_map (add v) (F.finish db n) f);
  D.expect_ext (S.uniform 256) (fun v -> D.expect (add v) (fun x -> f (F.finish db n x)))
    (fun v -> D.expect (place h v db) f)

let lift (#a:Type0) (f:Slots.test a F.state) : Slots.test a sstate =
  fun z -> match z with | E.Win -> f E.Win | E.Normal (v,(db,_)) -> f (E.Normal (v,db))

let averaged (#a:Type0) (code:program a) (db:F.state) (m:nat) (f:Slots.test a F.state) =
  D.expect (stream m) (fun l -> D.expect (E.run code step (db,l)) (lift f))

private let same_tail (#a:Type0) (q:F.request) (k:F.response q -> program a) (f:Slots.test a F.state)
  (m:nat) (l:list S.secret) (z:E.result (F.response q & F.state)) =
  Slots.tail_score step q k (lift f) (keep l z)

private let framed (q:F.request) (db:F.state) (l:list S.secret) :
  Lemma (requires ~(pops q db) \/ l == [])
    (ensures step q (db,l) == carry l (F.step q db)) =
  match l with | [] -> () | _::_ -> ()

private let frame_step (#r:Type0) (q:F.request) (g:E.result (F.response q & sstate) -> Tot real)
  (db:F.state) (l:list S.secret) :
  Lemma (requires ~(pops q db) \/ l == [])
    (ensures D.expect (step q (db,l)) g == D.expect (F.step q db) (fun z -> g (keep l z))) =
  framed q db l;
  carried l (F.step q db) g

private let constant_win (#a:Type0) (m:nat) (c:real) :
  Lemma (D.expect (stream m) (fun _ -> c) == c) =
  stream_mass m; Swap.constant (stream m) c

private let tails (#a:Type0) (q:F.request) (k:F.response q -> program a) (f:Slots.test a F.state) (m:nat)
  (g:E.result (F.response q & sstate) -> Tot real) (gf:E.result (F.response q & F.state) -> Tot real)
  (ih:(v:F.response q -> db':F.state -> Lemma (averaged (k v) db' m f == D.expect (E.run (k v) F.step db') f)))
  (z:E.result (F.response q & F.state)) :
  Lemma (requires g == Slots.tail_score step q k (lift f) /\ gf == Slots.tail_score F.step q k f)
    (ensures D.expect (stream m) (fun l -> g (keep l z)) == gf z) =
  match z with
  | E.Win -> constant_win #a m (f E.Win);
    D.expect_ext (stream m) (fun l -> g (keep l z)) (fun _ -> f E.Win)
  | E.Normal (v,db') -> ih v db';
    assert (averaged (k v) db' m f == D.expect (stream m) (fun l -> D.expect (E.run (k v) step (db',l)) (lift f)))
      by (FStar.Tactics.norm [delta_only [`%averaged]]; FStar.Tactics.trefl ());
    D.expect_ext (stream m) (fun l -> g (keep l z))
      (fun l -> D.expect (E.run (k v) step (db',l)) (lift f))

private let call_framed (#a:Type0) (q:F.request) (k:F.response q -> program a) (f:Slots.test a F.state)
  (db:F.state) (m:nat)
  (g:E.result (F.response q & sstate) -> Tot real) (gf:E.result (F.response q & F.state) -> Tot real)
  (ih:(v:F.response q -> db':F.state -> Lemma (averaged (k v) db' m f == D.expect (E.run (k v) F.step db') f))) :
  Lemma (requires g == Slots.tail_score step q k (lift f) /\ gf == Slots.tail_score F.step q k f /\
      (~(pops q db) \/ m == 0))
    (ensures D.expect (stream m) (fun l -> D.expect (step q (db,l)) g) == D.expect (F.step q db) gf) =
  let each (l:list S.secret) : Lemma (requires ~(pops q db) \/ l == [])
    (ensures D.expect (step q (db,l)) g == D.expect (F.step q db) (fun z -> g (keep l z))) =
    frame_step #unit q g db l in
  if m = 0 then (
    assert (stream m == D.Return []);
    assert (D.expect (stream m) (fun l -> D.expect (step q (db,l)) g) == D.expect (step q (db,[])) g);
    each [];
    let t (z:E.result (F.response q & F.state)) : Lemma (g (keep [] z) == gf z) =
      tails q k f m g gf ih z;
      assert (D.expect (stream m) (fun l -> g (keep l z)) == g (keep [] z)) in
    FStar.Classical.forall_intro t;
    D.expect_ext (F.step q db) (fun z -> g (keep [] z)) gf)
  else (
    introduce forall (l:list S.secret).
       D.expect (step q (db,l)) g == D.expect (F.step q db) (fun z -> g (keep l z))
     with each l;
    D.expect_ext (stream m) (fun l -> D.expect (step q (db,l)) g)
      (fun l -> D.expect (F.step q db) (fun z -> g (keep l z)));
    Swap.exchange (stream m) (F.step q db) (fun l z -> g (keep l z));
    let t (z:E.result (F.response q & F.state)) : Lemma (D.expect (stream m) (fun l -> g (keep l z)) == gf z) =
      tails q k f m g gf ih z in
    FStar.Classical.forall_intro t;
    D.expect_ext (F.step q db) (fun z -> D.expect (stream m) (fun l -> g (keep l z))) gf)

private let fresh_score (h:H.output_handle) (db:F.state) (g:E.result (unit & sstate) -> Tot real)
  (l:list S.secret) : real =
  D.expect #(E.result (F.response (F.Fresh h) & sstate)) (step (F.Fresh h) (db,l)) g

private let call_popped (#a:Type0) (h:H.output_handle) (k:F.response (F.Fresh h) -> program a)
  (f:Slots.test a F.state) (db:F.state) (m:pos)
  (g:E.result (unit & sstate) -> Tot real) (gf:E.result (unit & F.state) -> Tot real)
  (ih:(v:unit -> db':F.state -> Lemma (averaged (k v) db' (m-1) f == D.expect (E.run (k v) F.step db') f))) :
  Lemma (requires g == Slots.tail_score step (F.Fresh h) k (lift f) /\ gf == Slots.tail_score F.step (F.Fresh h) k f /\
      pops (F.Fresh h) db)
    (ensures D.expect (stream m) (fun l -> D.expect (step (F.Fresh h) (db,l)) g) == D.expect (F.step (F.Fresh h) db) gf) =
  let q = F.Fresh h in
  let n = m - 1 in
  D.expect_ext (stream m) (fun l -> D.expect #(E.result (F.response (F.Fresh h) & sstate)) (step (F.Fresh h) (db,l)) g) (fresh_score h db g);
  unfold_stream m (fresh_score h db g);
  let inner (v:S.secret) : Lemma
    (D.expect (stream (m-1)) (fun rest -> fresh_score h db g (v::rest)) ==
      D.expect (place h v db) gf) =
    let each (rest:list S.secret) : Lemma
      (D.expect (step q (db,v::rest)) g == D.expect (place h v db) (fun z -> g (keep rest z))) =
      assert (step q (db,v::rest) == pop q db v rest);
      assert (pop q db v rest == carry rest (place h v db));
      carried rest (place h v db) g in
    FStar.Classical.forall_intro each;
    D.expect_ext (stream n) (fun rest -> fresh_score h db g (v::rest))
      (fun rest -> D.expect (place h v db) (fun z -> g (keep rest z)));
    Swap.exchange (stream n) (place h v db) (fun rest z -> g (keep rest z));
    let t (z:E.result (unit & F.state)) : Lemma (D.expect (stream n) (fun rest -> g (keep rest z)) == gf z) =
      tails q k f n g gf ih z;
      D.expect_ext (stream n) (fun (l:list S.secret) -> g (keep #(F.response q) l z)) (fun rest -> g (keep #unit rest z)) in
    FStar.Classical.forall_intro t;
    D.expect_ext (place h v db) (fun z -> D.expect (stream n) (fun rest -> g (keep rest z))) gf in
  FStar.Classical.forall_intro inner;
  D.expect_ext (S.uniform 256)
    (fun v -> D.expect (stream (m-1)) (fun rest -> fresh_score h db g (v::rest)))
    (fun v -> D.expect (place h v db) gf);
  sampled h db gf;
  assert (D.expect (stream m) (fresh_score h db g) ==
    D.expect (S.uniform 256) (fun v -> D.expect (stream (m-1)) (fun rest -> fresh_score h db g (v::rest))));
  assert (D.expect (stream m) (fresh_score h db g) == D.expect (S.uniform 256) (fun v -> D.expect (place h v db) gf));
  assert (D.expect (stream m) (fresh_score h db g) == D.expect (F.step q db) gf)

private let fresh_ext (q:F.request) (h:H.output_handle) (db:F.state) (m:nat)
  (g:E.result (F.response q & sstate) -> Tot real) (gf:E.result (F.response q & F.state) -> Tot real) :
  Lemma (requires q == F.Fresh h /\
      D.expect (stream m) (fun l -> D.expect #(E.result (F.response (F.Fresh h) & sstate)) (step (F.Fresh h) (db,l)) g) ==
      D.expect (F.step (F.Fresh h) db) gf)
    (ensures D.expect (stream m) (fun l -> D.expect (step q (db,l)) g) == D.expect (F.step q db) gf) =
  D.expect_ext (stream m) (fun l -> D.expect (step q (db,l)) g)
    (fun l -> D.expect #(E.result (F.response (F.Fresh h) & sstate)) (step (F.Fresh h) (db,l)) g)

let rec deferred (#a:Type0) (code:program a) (db:F.state) (m:nat) (f:Slots.test a F.state) :
  Lemma (ensures averaged code db m f == D.expect (E.run code F.step db) f) (decreases code) =
  match code with
  | O.Ret x ->
    constant_win #a m (f (E.Normal (x,db)));
    D.expect_ext (stream m) (fun l -> D.expect (E.run code step (db,l)) (lift f)) (fun _ -> f (E.Normal (x,db)))
  | O.Fail ->
    constant_win #a m 0.0R;
    D.expect_ext (stream m) (fun l -> D.expect (E.run code step (db,l)) (lift f)) (fun _ -> 0.0R)
  | O.Flip left right ->
    deferred left db m f; deferred right db m f;
    let x l = D.expect (E.run left step (db,l)) (lift f) in
    let y l = D.expect (E.run right step (db,l)) (lift f) in
    D.expect_add (stream m) x y;
    D.expect_scale (stream m) (1.0R /. 2.0R) (fun l -> x l +. y l);
    D.expect_ext (stream m) (fun l -> D.expect (E.run code step (db,l)) (lift f))
      (fun l -> (1.0R /. 2.0R) *. (x l +. y l))
  | O.Choose w left right ->
    deferred left db m f; deferred right db m f;
    let p = D.weight_value w in
    let x l = D.expect (E.run left step (db,l)) (lift f) in
    let y l = D.expect (E.run right step (db,l)) (lift f) in
    D.expect_scale (stream m) p x; D.expect_scale (stream m) (1.0R -. p) y;
    D.expect_add (stream m) (fun l -> p *. x l) (fun l -> (1.0R -. p) *. y l);
    D.expect_ext (stream m) (fun l -> D.expect (E.run code step (db,l)) (lift f))
      (fun l -> p *. x l +. (1.0R -. p) *. y l)
  | O.Call q k ->
    let g = Slots.tail_score step q k (lift f) in
    let gf = Slots.tail_score F.step q k f in
    FStar.Classical.forall_intro (fun l -> Slots.call step q k (lift f) (db,l));
    Slots.call F.step q k f db;
    D.expect_ext (stream m) (fun l -> D.expect (E.run code step (db,l)) (lift f))
      (fun l -> D.expect (step q (db,l)) g);
    if not (pops q db) || m = 0 then
      call_framed q k f db m g gf (fun v db' -> deferred (k v) db' m f)
    else
      let F.Fresh h = q in
      call_popped h k f db m g gf (fun v db' -> deferred (k v) db' (m-1) f);
      fresh_ext q h db m g gf
