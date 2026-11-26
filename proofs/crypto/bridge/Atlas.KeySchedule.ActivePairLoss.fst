module Atlas.KeySchedule.ActivePairLoss

open FStar.Real
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss

type position = nat & nat
let rec row (i j:nat) : Tot (list position) (decreases i) =
  if i = 0 then [] else (i-1,j)::row (i-1) j

let rec candidates (j n:nat) : Tot (list position) (decreases n) =
  if n = 0 then [] else L.append (row j j) (candidates (j+1) (n-1))

private let rec row_spec (i j:nat) (a b:nat) : Lemma
  (L.length (row i j) == i /\ (L.mem (a,b) (row i j) <==> a < i /\ b == j)) (decreases i) =
  if i > 0 then row_spec (i-1) j a b

let rec enumeration (j n a b:nat) : Lemma (L.length (candidates j n) == Loss.pairs j n /\
  (L.mem (a,b) (candidates j n) <==> j <= b /\ b < j+n /\ a < b)) (decreases n) =
  if n > 0 then (
    row_spec j j a b; enumeration (j+1) (n-1) a b;
    LP.append_length (row j j) (candidates (j+1) (n-1));
    LP.append_mem (row j j) (candidates (j+1) (n-1)) (a,b))

// Sample before running the scheduler. The empty guess space aborts;
// it is never replaced by a fictitious pair at zero or one action.
let rec pick (xs:list position) : D.dist position =
  match xs with | [] -> D.Abort | x::tl ->
    D.Weighted {D.numerator=1; denominator=L.length xs} (D.Return x) (pick tl)

private let blend (n:pos) (x y:real) : Lemma
  (let w = D.weight_value {D.numerator=1;denominator=n} in
   of_int n *. (w *. x +. (1.0R -. w) *. y) == x +. of_int (n-1) *. y) =
  assert (of_int n *. D.weight_value {D.numerator=1;denominator=n} == 1.0R)

let rec sum_scores (xs:list position) (f:position -> GTot real) : GTot real =
  match xs with | [] -> 0.0R | x::tl -> f x +. sum_scores tl f

let rec uniform (xs:list position) (f:position -> GTot real) : Lemma
  (of_int (L.length xs) *. G.expect (pick xs) f == sum_scores xs f) (decreases xs) =
  match xs with | [] -> () | x::tl -> uniform tl f; blend (L.length xs) (f x) (G.expect (pick tl) f)

private let rec covered (#s:Type0) (xs:list position) (hit:position -> s -> GTot bool) (st:s) : Lemma
  (0.0R <=. sum_scores xs (fun g -> G.indicator (hit g) st) /\
   ((exists g. L.mem g xs /\ hit g st) ==> 1.0R <=. sum_scores xs (fun g -> G.indicator (hit g) st))) (decreases xs) =
  match xs with | [] -> () | x::tl -> covered tl hit st;
    if not (hit x st) /\ (exists g. L.mem g xs /\ hit g st) then
      eliminate exists g. L.mem g xs /\ hit g st with
        (introduce exists g. L.mem g tl /\ hit g st with g and ())

private let rec additive (#s:Type0) (d:D.dist s) (f g:s -> GTot real) : Lemma
  (G.expect d (fun st -> f st +. g st) == G.expect d f +. G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> additive l f g; additive r f g | _ -> ()

private let rec ext (#s:Type0) (d:D.dist s) (f g:s -> GTot real) : Lemma
  (requires D.supported d (fun st -> f st <=. g st)) (ensures G.expect d f <=. G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> ext l f g; ext r f g | _ -> ()

private let rec exchange (#s:Type0) (xs:list position) (hit:position -> s -> GTot bool) (d:D.dist s) : Lemma
  (G.expect d (fun st -> sum_scores xs (fun g -> G.indicator (hit g) st)) ==
   sum_scores xs (fun g -> G.probability d (hit g))) (decreases xs) =
  match xs with
  | [] ->
    D.supported_all d (fun st -> sum_scores xs (fun g -> G.indicator (hit g) st) == 0.0R);
    G.agrees d (fun st -> sum_scores xs (fun g -> G.indicator (hit g) st)) (fun _ -> 0.0R);
    D.expect_scale d 0.0R (fun _ -> 1.0R)
  | x::tl ->
    let f = G.indicator (hit x) in let g (st:s) = sum_scores tl (fun i -> G.indicator (hit i) st) in
    let sum (st:s) = sum_scores xs (fun i -> G.indicator (hit i) st) in
    D.supported_all d (fun st -> sum st <=. f st +. g st);
    D.supported_all d (fun st -> f st +. g st <=. sum st);
    ext d sum (fun st -> f st +. g st); ext d (fun st -> f st +. g st) sum;
    additive d f g; exchange tl hit d

let bound (#s:Type0) (n:nat) (d:D.dist s) (bad:s -> GTot bool) (hit:position -> s -> GTot bool) :
  Lemma (requires D.supported d (fun st -> bad st ==> exists i j. i < j /\ j < n /\ hit (i,j) st))
    (ensures G.probability d bad <=. of_int (Loss.pairs 0 n) *.
      G.expect (pick (candidates 0 n)) (fun g -> G.probability d (hit g))) =
  let xs = candidates 0 n in
  let sum (st:s) = sum_scores xs (fun i -> G.indicator (hit i) st) in
  let one (st:s) : Lemma ((bad st ==> exists i j. i < j /\ j < n /\ hit (i,j) st) ==> G.indicator bad st <=. sum st) =
    covered xs hit st;
    if bad st /\ (exists i j. i < j /\ j < n /\ hit (i,j) st) then
      eliminate exists i j. i < j /\ j < n /\ hit (i,j) st with (
        enumeration 0 n i j; introduce exists g. L.mem g xs /\ hit g st with (i,j) and ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun st -> bad st ==> exists i j. i < j /\ j < n /\ hit (i,j) st)
    (fun st -> G.indicator bad st <=. sum st);
  ext d (G.indicator bad) sum; exchange xs hit d;
  enumeration 0 n 0 0; uniform xs (fun g -> G.probability d (hit g))
