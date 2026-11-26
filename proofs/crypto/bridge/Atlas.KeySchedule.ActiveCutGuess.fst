module Atlas.KeySchedule.ActiveCutGuess

open FStar.Real
module L = FStar.List.Tot
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution

// A zero-based action position, not a record index or a guess made after
// looking at the transcript. Refused actions and disclosures take positions.
let rec first_bad (#s:Type0) (ts:list (C.tick s)) : Tot (option (nat & N.sid)) (decreases ts) =
  match ts with
  | [] -> None
  | h::prior ->
    match first_bad prior with
    | Some old -> Some old
    | None -> match h with
      | C.Quiet _ -> None
      | C.Ran i _ _ _ _ _ ->
        if C.failed (C.here i h prior) && None? (C.first i prior) then Some (L.length prior,i) else None

let rec exact (#s:Type0) (ts:list (C.tick s)) : Lemma
  (ensures (Some? (first_bad ts) <==> C.alarm ts) /\
    (match first_bad ts with | None -> True | Some (pos,i) ->
      pos < L.length ts /\ (match C.first i ts with
        | None -> False | Some r -> C.violation r /\ L.length r.prior == pos)))
  (decreases ts) =
  match ts with
  | [] -> ()
  | h::prior ->
    exact prior; C.alarm_exact prior;
    match first_bad prior with
    | Some (_,i) -> (match C.first i prior with | Some _ -> () | None -> false_elim ())
    | None -> match h with
      | C.Quiet _ -> ()
      | C.Ran i cell _ _ _ q ->
        (match C.first i prior with
         | Some _ -> if C.failed (C.first i prior) then
             (introduce exists j. C.failed (C.first j prior) with i and (); false_elim ())
         | None -> match cell.side with
           | N.Server -> ()
           | N.Client -> match C.accepts q.milestones with | None | Some _ -> ())

let hit (#s:Type0) (i:nat) (st:T.state s) : bool =
  match first_bad st.past with | None -> false | Some (j,_) -> i = j

let below (#s:Type0) (n:nat) (st:T.state s) : bool =
  match first_bad st.past with | None -> false | Some (j,_) -> j < n

let accepts (x:bool) = x
let win (d:D.dist bool) = D.probability d accepts
let count (#s:Type0) (n:nat) (st:T.state s) = D.indicator (below n) st

// Resolve the guess before sampling the chronology. Every branch runs the
// same adaptive interaction; the chosen position is not an adversary input.
let rec picked (#s:Type0) (n:nat) (d:D.dist (T.state s)) : Tot (D.dist bool) (decreases n) =
  if n = 0 then D.map (fun _ -> false) d else
  D.Weighted {D.numerator=1;denominator=n} (D.map (hit (n-1)) d) (picked (n-1) d)

private let blend (n:pos) (x y:real) : Lemma
  (let w = D.weight_value {D.numerator=1;denominator=n} in
   of_int n *. (w *. x +. (1.0R -. w) *. y) == x +. of_int (n-1) *. y) =
  assert (of_int n *. D.weight_value {D.numerator=1;denominator=n} == 1.0R)

private let rec partition (#s:Type0) (n:nat) (d:D.dist (T.state s)) : Lemma
  (ensures D.expect d (count n) == of_int n *. win (picked n d)) (decreases n) =
  if n = 0 then (
    let zero (st:T.state s) : Lemma (D.indicator (below 0) st == 0.0R *. 1.0R) =
      match first_bad st.past with | Some _ | None -> () in
    FStar.Classical.forall_intro zero;
    D.expect_scale d 0.0R (fun _ -> 1.0R);
    D.expect_ext d (count n) (fun _ -> 0.0R *. 1.0R))
  else (
    partition (n-1) d;
    let at = D.indicator (hit (n-1)) in let rest = count #s (n-1) in
    let one (st:T.state s) : Lemma (D.indicator (below n) st == at st +. rest st) =
      match first_bad st.past with | Some _ | None -> () in
    FStar.Classical.forall_intro one;
    D.expect_add d at rest;
    D.expect_ext d (count n) (fun st -> at st +. rest st);
    D.expect_map_as d (hit (n-1)) (D.indicator accepts) at;
    let w:D.weight = {numerator=1;denominator=n} in
    let left = D.map (hit (n-1)) d in let right = picked (n-1) d in
    assert (picked n d == D.Weighted w left right);
    assert (win (D.Weighted w left right) == D.weight_value w *. win left +. (1.0R -. D.weight_value w) *. win right);
    blend n (win left) (win right))

let authentication (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) : Lemma
  (N.auth_probability b k a == of_int b.actions *. win (picked b.actions (T.experiment b k a))) =
  let d = T.experiment b k a in
  T.authentication b k a; T.action_bound b k a;
  let one (st:T.state s) : Lemma (L.length st.past <= b.actions ==>
      D.indicator T.bad st == count b.actions st) =
    exact st.past; match first_bad st.past with | Some _ | None -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun st -> L.length st.past <= b.actions)
    (fun st -> D.indicator T.bad st == count b.actions st);
  D.expect_supported_ext d (D.indicator T.bad) (count b.actions);
  partition b.actions d
