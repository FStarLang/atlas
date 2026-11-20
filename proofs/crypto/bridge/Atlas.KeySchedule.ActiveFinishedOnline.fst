module Atlas.KeySchedule.ActiveFinishedOnline

open FStar.Real
module F = Atlas.KeySchedule.ActiveFinished
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.Entropy
module L = FStar.List.Tot

type request =
  | Produce : F.word -> request
  | Verify : F.word -> F.word -> request
unfold let answer (r:request) : Type0 = match r with | Produce _ -> F.word | Verify _ _ -> bool
type attacker = O.code request answer unit

// Stop at the FIRST accepted fresh tag. A replay of an actual production is
// answered correctly but does not win. Failed verifications never issue tags.
let rec run (p:attacker) (tag:F.word -> F.word) (issued:list F.word)
  : Tot (D.dist bool) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> D.Return false
  | O.Flip l r -> D.Choice (run l tag issued) (run r tag issued)
  | O.Choose w l r -> D.Weighted w (run l tag issued) (run r tag issued)
  | O.Call (Produce m) k -> run (k (tag m)) tag (m::issued)
  | O.Call (Verify m v) k ->
    let ok = tag m = v in
    if ok && not (L.mem m issued) then D.Return true else run (k ok) tag issued

let weight (q:pos) : D.weight = {numerator=1; denominator=q}

// Select one fresh online guess; until selection simulate unissued
// verification as rejection. Replays use only previously disclosed values.
let rec select (p:attacker) (q:nat) (t:F.table) : Tot (F.code F.candidate) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> O.Ret None
  | O.Flip l r -> O.Flip (select l q t) (select r q t)
  | O.Choose w l r -> O.Choose w (select l q t) (select r q t)
  | O.Call (Produce m) k -> O.Call m (fun v -> select (k v) q ((m,v)::t))
  | O.Call (Verify m v) k ->
    match F.get t m with
    | Some known -> select (k (known = v)) q t
    | None -> if q = 0 then O.Ret None else O.Choose (weight q)
        (O.Ret (Some (m,v))) (select (k false) (q-1) t)

let rec bounded (p:attacker) (budget q:nat) (t:F.table)
  : Lemma (requires Q.bounded p budget) (ensures Q.bounded (select p q t) budget)
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> bounded l budget q t; bounded r budget q t
  | O.Call (Produce m) k ->
    FStar.Classical.forall_intro (fun v -> bounded (k v) (budget-1) q ((m,v)::t))
  | O.Call (Verify m v) k ->
    match F.get t m with
    | Some known ->
      bounded (k (known = v)) (budget-1) q t;
      Q.monotone (select (k (known = v)) q t) (budget-1) budget
    | None -> if q > 0 then (
      bounded (k false) (budget-1) (q-1) t;
      Q.monotone (select (k false) (q-1) t) (budget-1) budget)

let issued (t:F.table) = L.map #(F.word & F.word) #F.word fst t
let rec known (t:F.table) (m:F.word) (tag:F.word -> F.word)
  : Lemma (requires forall d v. L.memP (d,v) t ==> v == tag d)
    (ensures Some? (F.get t m) == L.mem m (issued t) /\
      (forall v. F.get t m == Some v ==> v == tag m)) (decreases t) =
  match t with | [] -> () | _::rest -> known rest m tag

let bit (d:D.dist bool) = D.probability d (fun b -> b)
unfold let fixed (tag:F.word -> F.word) (p:F.code bool) =
  D.expect (O.run p (fun m () -> D.Return (tag m,())) ()) F.hit

private let blend (q:pos) (x y:real)
  : Lemma (of_int q *. (D.weight_value (weight q) *. x +.
      (1.0R -. D.weight_value (weight q)) *. y) == x +. of_int (q-1) *. y) =
  assert (of_int q >. 0.0R);
  assert (of_int q *. D.weight_value (weight q) == 1.0R)

private let convex (w z a b c d:real) : Lemma
  (requires 0.0R <=. w /\ w <=. 1.0R /\ a <=. z *. c /\ b <=. z *. d)
  (ensures w *. a +. (1.0R -. w) *. b <=. z *. (w *. c +. (1.0R -. w) *. d)) = ()

let reduced (p:attacker) (q:nat) (t:F.table) = F.distinguish (select p q t) (issued t)

private let flip (l r:attacker) (q:nat) (t:F.table) (tag:F.word -> F.word)
  : Lemma (fixed tag (reduced (O.Flip l r) q t) ==
    (fixed tag (reduced l q t) +. fixed tag (reduced r q t)) /. 2.0R) =
  assert_norm (reduced (O.Flip l r) q t == O.Flip (reduced l q t) (reduced r q t))

private let choose (w:D.weight) (l r:attacker) (q:nat) (t:F.table) (tag:F.word -> F.word)
  : Lemma (fixed tag (reduced (O.Choose w l r) q t) ==
    D.weight_value w *. fixed tag (reduced l q t) +.
    (1.0R -. D.weight_value w) *. fixed tag (reduced r q t)) =
  assert_norm (reduced (O.Choose w l r) q t == O.Choose w (reduced l q t) (reduced r q t))

let rec online_to_one (p:attacker) (budget q:nat{budget <= q}) (t:F.table) (tag:F.word -> F.word)
  : Lemma (requires Q.bounded p budget /\ (forall d v. L.memP (d,v) t ==> v == tag d))
    (ensures bit (run p tag (issued t)) <=.
      of_int q *. fixed tag (reduced p q t)) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r ->
    flip l r q t tag;
    online_to_one l budget q t tag; online_to_one r budget q t tag;
    assert (bit (run p tag (issued t)) ==
      (bit (run l tag (issued t)) +. bit (run r tag (issued t))) /. 2.0R);
    let half (x y:real) : Lemma ((x +. y) /. 2.0R == 0.5R *. x +. (1.0R -. 0.5R) *. y) = () in
    half (bit (run l tag (issued t))) (bit (run r tag (issued t)));
    half (fixed tag (reduced l q t)) (fixed tag (reduced r q t));
    convex 0.5R (of_int q) (bit (run l tag (issued t))) (bit (run r tag (issued t)))
      (fixed tag (reduced l q t)) (fixed tag (reduced r q t))
  | O.Choose w l r ->
    choose w l r q t tag;
    online_to_one l budget q t tag; online_to_one r budget q t tag;
    convex (D.weight_value w) (of_int q) (bit (run l tag (issued t))) (bit (run r tag (issued t)))
      (fixed tag (reduced l q t)) (fixed tag (reduced r q t))
  | O.Call (Produce m) k ->
    online_to_one (k (tag m)) (budget-1) q ((m,tag m)::t) tag
  | O.Call (Verify m v) k ->
    known t m tag;
    match F.get t m with
    | Some w -> online_to_one (k (w = v)) (budget-1) q t tag
    | None ->
      let tail = F.distinguish (select (k false) (q-1) t) (issued t) in
      online_to_one (k false) (budget-1) (q-1) t tag;
      let test = F.distinguish (O.Ret (Some (m,v))) (issued t) in
      assert (test == O.Call m (F.compare_tag v));
      blend q (fixed tag test) (fixed tag tail);
      if tag m = v then (
        D.expect_bounds (O.run tail (fun d () -> D.Return (tag d,())) ()) F.hit;
        assert (fixed tag test == 1.0R)
      ) else assert (fixed tag test == 0.0R)

let security (f:F.mac{F.realizes f}) (q:nat) (p:attacker{Q.bounded p q}) (eps:real)
  : Lemma (requires F.prf f (q+1) eps)
    (ensures D.expect (U.sample 32) (fun key -> bit (run p (f key) [])) <=.
      of_int q *. (eps +. F.point)) =
  let online key = bit (run p (f key) []) in
  let single key = fixed (f key) (F.distinguish (select p q []) []) in
  let law key : Lemma (online key <=. of_int q *. single key) = online_to_one p q q [] (f key) in
  FStar.Classical.forall_intro law;
  D.supported_all (U.sample 32) (fun key -> online key <=. of_int q *. single key);
  D.expect_mono (U.sample 32) online (fun key -> of_int q *. single key);
  D.expect_scale (U.sample 32) (of_int q) single;
  bounded p q q [];
  F.security f q (select p q []) eps;
  F.mac_game_eq f (F.distinguish (select p q []) []) single;
  assert (D.expect (U.sample 32) single == F.mac_game f (F.distinguish (select p q []) []));
  assert (D.expect (U.sample 32) online <=. of_int q *. D.expect (U.sample 32) single);
  assert (D.expect (U.sample 32) single <=. eps +. F.point);
  assert (0.0R <=. of_int q);
  D.expect_ext (U.sample 32) online (fun key -> bit (run p (f key) []))
