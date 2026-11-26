module Atlas.KeySchedule.ActiveAppReportCut

open FStar.Real
module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module Cut = Atlas.KeySchedule.ActiveAppAcceptanceCut
module I = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActivePairCut
module Gate = Atlas.KeySchedule.ActivePairGate
module D = SSProve.Distribution
module L = FStar.List.Tot

let rec saved (#s:Type0) (j:nat) (ts:list (C.tick s)) : Tot (list Tick.pair) (decreases ts) =
  match ts with | [] -> [] | h::prior ->
    if j = L.length prior then Tick.new_pairs h prior else saved j prior

let rec first_at (#s:Type0) (j:nat) (p:Tick.pair) (ts:list (C.tick s)) :
  Lemma (L.mem p (saved j ts) <==> (match Tick.first p ts with | None -> False | Some (t,_) -> j == t))
    (decreases ts) =
  match ts with | [] -> () | h::prior ->
    first_at j p prior; Tick.bounded p prior; Tick.new_at p h prior;
    match Tick.first p prior,Tick.report p h with | Some _,_ | None,Some _ | None,None -> ()

let rec retained (#s:Type0) (j:nat) (ts:list (C.tick s){j < L.length ts}) (future:list (C.tick s)) :
  Lemma (saved j (L.append future ts) == saved j ts) (decreases future) =
  match future with | [] -> () | _::rest -> retained j ts rest; L.append_length rest ts

let score (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (xs:list Tick.pair) (st:T.state s) (id:N.sid) =
  match Pick.nominated st id with | None -> 0.0R | Some v ->
    if L.mem (Pick.addresses v) xs then I.at a ideal j st id else 0.0R

let cell (#s:Type0) (a:N.adversary) (ideal:bool) (t j:nat) (st:T.state s) =
  I.choose a (score a ideal j (saved t st.past)) st

private let row (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (st:T.state s) (id:N.sid) (t:nat) =
  score a ideal j (saved t st.past) st id

private let rec single (f:nat -> Tot real) (at:option nat) (v:real)
  (n:nat) (law:(t:nat -> Lemma (f t == (if at = Some t then v else 0.0R)))) :
  Lemma (I.sum f n == (match at with | Some t -> if t < n then v else 0.0R | _ -> 0.0R)) (decreases n) =
  if n > 0 then (single f at v (n-1) law; law (n-1); match at with | None -> () | Some t ->
    if t < n-1 then () else if t = n-1 then () else ())

private let leaf (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (st:T.state s) (id:N.sid) :
  Lemma (I.at a ideal j st id == I.sum (row a ideal j st id) j) =
  let f = row a ideal j st id in let v = I.at a ideal j st id in
  match Pick.nominated st id with
  | None -> single f None v j (fun _ -> ())
  | Some w ->
    Tick.nomination st id w;
    let Some (t,_) = Tick.first (Pick.addresses w) st.past in
    let eq (u:nat) : Lemma (f u == (if Some t = Some u then v else 0.0R)) =
      first_at u (Pick.addresses w) st.past in
    single f (Some t) v j eq

private let rec sum_ext (f g:nat -> Tot real) (n:nat) (eq:(t:nat -> Lemma (f t == g t))) :
  Lemma (I.sum f n == I.sum g n) (decreases n) =
  if n > 0 then (eq (n-1); sum_ext f g (n-1) eq)

let partition (#s:Type0) (d:D.dist (T.state s)) (a:N.adversary) (ideal:bool) (j:nat) :
  Lemma (I.part d a ideal j == I.sum (fun t -> D.expect d (cell a ideal t j)) j) =
  let cells (st:T.state s) (t:nat) = cell a ideal t j st in
  let each (st:T.state s) : Lemma (I.choose a (I.at a ideal j) st == I.sum (cells st) j) =
    let choices = a.nominate st.world.public_log in let f = row a ideal j st in
    FStar.Classical.forall_intro (leaf a ideal j st);
    D.expect_ext choices (I.at a ideal j st) (fun id -> I.sum (f id) j);
    I.sum_expect choices f j;
    sum_ext (cells st) (fun t -> D.expect choices (fun id -> f id t)) j
      (fun t -> D.expect_ext choices (score a ideal j (saved t st.past) st) (fun id -> f id t)) in
  FStar.Classical.forall_intro each;
  D.expect_ext d (I.choose a (I.at a ideal j)) (fun st -> I.sum (cells st) j);
  I.sum_expect d cells j;
  sum_ext (fun t -> D.expect d (cell a ideal t j)) (fun t -> D.expect d (fun st -> cells st t)) j
    (fun t -> D.expect_ext d (cell a ideal t j) (fun st -> cells st t))

let resumed (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (t j:nat) (x:P.boundary s) =
  let past = match x with | P.Done st | P.Pending st _ _ -> st.past in
  D.expect (P.resume b k a.act x) (I.choose a (score a ideal j (saved t past)))

let experiment (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (t j:nat) :
  Lemma (let init:T.state s = {past=[];world=N.initial b} in
    D.expect (T.experiment b k a.act) (cell a ideal t j) ==
    D.expect (P.before b k a.act (t+1) b.actions init) (resumed b k a ideal t j)) =
  let init:T.state s = {past=[];world=N.initial b} in let law = P.before b k a.act (t+1) b.actions init in
  let play = P.resume b k a.act in let obs = cell #s a ideal t j in
  let one (x:P.boundary s{P.ordinal (t+1) x}) :
    Lemma (D.expect (play x) obs == resumed b k a ideal t j x) =
    match x with | P.Done _ -> () | P.Pending st ch r ->
      let test = I.choose a (score #s a ideal j (saved t st.past)) in
      let each (u:T.state s{Gate.extends st.past u}) : Lemma (obs u == test u) =
        eliminate exists future. u.past == L.append future st.past with (retained t st.past future) in
      Cut.extends b k a.act st ch r; FStar.Classical.forall_intro each;
      D.supported_mono (play x) (Gate.extends st.past) (fun u -> obs u == test u);
      D.expect_supported_ext (play x) obs test in
  P.counted b k a.act (t+1) b.actions init; P.exact b k a.act (t+1) b.actions init;
  FStar.Classical.forall_intro one;
  D.supported_mono law (P.ordinal (t+1)) (fun x -> D.expect (play x) obs == resumed b k a ideal t j x);
  D.expect_supported_ext law (fun x -> D.expect (play x) obs) (resumed b k a ideal t j);
  D.expect_bind law play obs

let rec pair_sum (xs:list Tick.pair) (f:Tick.pair -> Tot real) : Tot real (decreases xs) =
  match xs with | [] -> 0.0R | p::tl -> f p +. pair_sum tl f

private let rec pair_ext (xs:list Tick.pair) (f g:Tick.pair -> Tot real)
  (eq:(p:Tick.pair -> Lemma (f p == g p))) :
  Lemma (pair_sum xs f == pair_sum xs g) (decreases xs) =
  match xs with | [] -> () | p::tl -> eq p; pair_ext tl f g eq

private let rec average_pairs (#z:Type0) (xs:list Tick.pair) (d:D.dist z) (f:z -> Tick.pair -> Tot real) :
  Lemma (D.expect d (fun v -> pair_sum xs (f v)) == pair_sum xs (fun p -> D.expect d (fun v -> f v p)))
    (decreases xs) =
  match xs with | [] ->
    Atlas.KeySchedule.EntropyFactor.constant d 0.0R;
    D.expect_ext d (fun v -> pair_sum xs (f v)) (fun _ -> 0.0R)
  | p::tl -> average_pairs tl d f;
    D.expect_add d (fun v -> f v p) (fun v -> pair_sum tl (f v));
    D.expect_ext d (fun v -> pair_sum xs (f v)) (fun v -> f v p +. pair_sum tl (f v))

private let rec split_leaf (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (st:T.state s) (id:N.sid)
  (xs:list Tick.pair{L.noRepeats xs}) :
  Lemma (score a ideal j xs st id == pair_sum xs (fun p -> score a ideal j [p] st id)) (decreases xs) =
  match xs with | [] -> (match Pick.nominated st id with | None | Some _ -> ())
  | p::tl -> split_leaf a ideal j st id tl;
    match Pick.nominated st id with | None -> () | Some v ->
      if Pick.addresses v = p then () else ()

private let rec unique_saved (#s:Type0) (j:nat) (ts:list (C.tick s)) :
  Lemma (L.noRepeats (saved j ts)) (decreases ts) =
  match ts with | [] -> () | h::prior -> if j = L.length prior then (
    match Tick.new_pairs h prior with | [] -> () | p::_ -> Tick.new_at p h prior)
    else unique_saved j prior

let fixed_pair (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (j:nat)
  (x:P.boundary s) (p:Tick.pair) =
  D.expect (P.resume b k a.act x) (I.choose a (score a ideal j [p]))

let by_pair (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (t j:nat) (x:P.boundary s) =
  let past = match x with | P.Done st | P.Pending st _ _ -> st.past in
  pair_sum (saved t past) (fixed_pair b k a ideal j x)

let online_pairs (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (t j:nat) :
  Lemma (let init:T.state s = {past=[];world=N.initial b} in
    D.expect (T.experiment b k a.act) (cell a ideal t j) ==
    D.expect (P.before b k a.act (t+1) b.actions init) (by_pair b k a ideal t j)) =
  let init:T.state s = {past=[];world=N.initial b} in
  let each (x:P.boundary s) : Lemma (resumed b k a ideal t j x == by_pair b k a ideal t j x) =
    let past = match x with | P.Done st | P.Pending st _ _ -> st.past in
    let xs = saved t past in unique_saved t past;
    let one (st:T.state s) (p:Tick.pair) = I.choose a (score a ideal j [p]) st in
    let leaf (st:T.state s) : Lemma (I.choose a (score a ideal j xs) st == pair_sum xs (one st)) =
      let choose = a.nominate st.world.public_log in
      let f (id:N.sid) (p:Tick.pair) = score a ideal j [p] st id in
      let single_id (id:N.sid) : Lemma (score a ideal j xs st id == pair_sum xs (f id)) =
        split_leaf a ideal j st id xs;
        pair_ext xs (f id) (fun p -> score a ideal j [p] st id) (fun _ -> ()) in
      FStar.Classical.forall_intro single_id;
      D.expect_ext choose (score a ideal j xs st) (fun id -> pair_sum xs (f id));
      average_pairs xs choose f;
      pair_ext xs (one st) (fun p -> D.expect choose (fun id -> f id p))
        (fun p -> D.expect_ext choose (score a ideal j [p] st) (fun id -> f id p)) in
    let play = P.resume b k a.act x in
    FStar.Classical.forall_intro leaf;
    D.expect_ext play (I.choose a (score a ideal j xs)) (fun st -> pair_sum xs (one st));
    average_pairs xs play one;
    pair_ext xs (fixed_pair b k a ideal j x) (fun p -> D.expect play (fun st -> one st p))
      (fun p -> D.expect_ext play (I.choose a (score a ideal j [p])) (fun st -> one st p)) in
  experiment b k a ideal t j; FStar.Classical.forall_intro each;
  D.expect_ext (P.before b k a.act (t+1) b.actions init) (resumed b k a ideal t j) (by_pair b k a ideal t j)
