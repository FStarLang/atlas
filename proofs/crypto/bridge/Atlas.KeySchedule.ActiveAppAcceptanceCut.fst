module Atlas.KeySchedule.ActiveAppAcceptanceCut

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module A = Atlas.KeySchedule.ActiveAppFreshPair
module P = Atlas.KeySchedule.ActivePairCut
module Gate = Atlas.KeySchedule.ActivePairGate
module D = SSProve.Distribution
module L = FStar.List.Tot

type candidate = N.sid & N.agreement

private let eligible (#s:Type0) (r:C.cut s) =
  match r.observed with | None -> None | Some v ->
    if C.fresh r && r.intended = Some v.leaf_point && C.produced v r.prior then Some v else None

let capture (#s:Type0) (h:C.tick s) (prior:list (C.tick s)) : option candidate =
  match h with | C.Quiet _ -> None | C.Ran i _ _ _ _ _ ->
    if Some? (C.first i prior) then None else
    match C.here i h prior with | None -> None | Some r ->
    match eligible r with | None -> None | Some v -> Some (i,v)

let rec frozen (#s:Type0) (j:nat) (ts:list (C.tick s)) : Tot (option candidate) (decreases ts) =
  match ts with | [] -> None | h::prior ->
    if j = L.length prior then capture h prior else frozen j prior

private let rec outside (#s:Type0) (ts:list (C.tick s)) (j:nat{j >= L.length ts}) :
  Lemma (frozen j ts == None) (decreases ts) =
  match ts with | [] -> () | _::prior -> outside prior j

let rec retained (#s:Type0) (ts:list (C.tick s)) (j:nat{j < L.length ts}) (future:list (C.tick s)) :
  Lemma (frozen j (L.append future ts) == frozen j ts) (decreases future) =
  match future with | [] -> () | h::rest ->
    retained ts j rest; L.append_length rest ts

private let filter (#s:Type0) (j:nat) (r:option (C.cut s)) =
  match r with | Some r -> if j = L.length r.prior then eligible r else None | None -> None

private let nominated (i:N.sid) (v:option candidate) =
  match v with | Some (id,w) -> if i = id then Some w else None | None -> None

private let head (#s:Type0) (i:nat) (h:C.tick s) (prior:list (C.tick s)) :
  Lemma (match C.here i h prior with | None -> True | Some r -> r.prior == prior) =
  match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q ->
    match c.side with | N.Server -> () | N.Client -> match C.accepts q.milestones with | None | Some _ -> ()

private let rec shorter (#s:Type0) (i:N.sid) (ts:list (C.tick s)) :
  Lemma (match C.first i ts with | None -> True | Some r -> L.length r.prior < L.length ts) (decreases ts) =
  match ts with | [] -> () | h::prior -> head i h prior; shorter i prior

let rec exact (#s:Type0) (i j:nat) (ts:list (C.tick s)) :
  Lemma (nominated i (frozen j ts) == filter j (C.first i ts)) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    exact i j prior; shorter i prior; head i h prior;
    if j = L.length prior then (
      match h with | C.Quiet _ -> () | C.Ran id _ _ _ _ _ ->
        if i <> id then assert (C.here i h prior == None)
        else match C.first i prior with | Some _ -> () | None ->
          match C.here i h prior with | None -> () | Some r -> match eligible r with | None | Some _ -> ())

let score (#s:Type0) (a:N.adversary) (ideal:bool) (v:option candidate) (st:T.state s) (i:N.sid) =
  if st.world.bad then 0.0R else match nominated i v with
  | None -> 0.0R | Some obs -> let f = A.observe a st.world.public_log i (N.revealed st.world i) in
    if ideal then A.uniform f else f obs.app

let leaf (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (st:T.state s) (i:N.sid) :
  Lemma (I.at a ideal j st i == score a ideal (frozen j st.past) st i) =
  exact i j st.past; Pick.eligible st i;
  if not st.world.bad then match C.first i st.past with | None -> () | Some r ->
    match eligible r with | None -> () | Some v ->
      assert (Pick.nominated st i == Some v);
      if j = L.length r.prior then A.random_answer a st.world i

let terminal (#s:Type0) (a:N.adversary) (ideal:bool) (v:option candidate) (st:T.state s) =
  D.expect (a.nominate st.world.public_log) (score a ideal v st)

let observation (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (st:T.state s) :
  Lemma (I.choose a (I.at a ideal j) st == terminal a ideal (frozen j st.past) st) =
  FStar.Classical.forall_intro (leaf a ideal j st);
  D.expect_ext (a.nominate st.world.public_log) (I.at a ideal j st) (score a ideal (frozen j st.past) st)

let extends (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (st:T.state s) (choice:option N.action) (r:nat) :
  Lemma (D.supported (P.resume b k a (P.Pending st choice r)) (Gate.extends st.past)) =
  match choice with | None -> introduce exists xs. st.past == L.append xs st.past with [] and ()
  | Some act ->
    let d = T.step b k st act in let next = T.run b k a r in
    Gate.suffix_step b k st act;
    let one (u:T.state s{Gate.extends st.past u}) : Lemma (D.supported (next u) (Gate.extends st.past)) =
      Gate.suffix b k a r u;
      let sub (v:T.state s{Gate.extends u.past v}) : Lemma (Gate.extends st.past v) = Gate.link st.past u v in
      FStar.Classical.forall_intro sub; D.supported_mono (next u) (Gate.extends u.past) (Gate.extends st.past) in
    FStar.Classical.forall_intro one;
    D.supported_mono d (Gate.extends st.past) (fun u -> D.supported (next u) (Gate.extends st.past));
    D.supported_bind d next (Gate.extends st.past)

let saved (#s:Type0) (j:nat) (x:P.boundary s) =
  match x with | P.Done st | P.Pending st _ _ -> frozen j st.past

let resumed (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (j:nat) (x:P.boundary s) =
  D.expect (P.resume b k a.act x) (terminal a ideal (saved j x))

let experiment (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) (j:nat) :
  Lemma (let init:T.state s = {past=[];world=N.initial b} in
    I.part (T.experiment b k a.act) a ideal j ==
    D.expect (P.before b k a.act (j+1) b.actions init) (resumed b k a ideal j)) =
  let init:T.state s = {past=[];world=N.initial b} in let law = P.before b k a.act (j+1) b.actions init in
  let play = P.resume b k a.act in let obs = I.choose a (I.at a ideal j) in
  let each (x:P.boundary s{P.ordinal (j+1) x}) :
    Lemma (D.expect (play x) obs == resumed b k a ideal j x) =
    match x with | P.Done st -> observation a ideal j st
    | P.Pending st choice r ->
      extends b k a.act st choice r;
      let one (u:T.state s{Gate.extends st.past u}) :
        Lemma (obs u == terminal a ideal (saved j x) u) =
        eliminate exists future. u.past == L.append future st.past with (retained st.past j future);
        observation a ideal j u in
      FStar.Classical.forall_intro one;
      D.supported_mono (play x) (Gate.extends st.past) (fun u -> obs u == terminal a ideal (saved j x) u);
      D.expect_supported_ext (play x) obs (terminal a ideal (saved j x)) in
  P.counted b k a.act (j+1) b.actions init; P.exact b k a.act (j+1) b.actions init;
  FStar.Classical.forall_intro each;
  D.supported_mono law (P.ordinal (j+1)) (fun x -> D.expect (play x) obs == resumed b k a ideal j x);
  D.expect_supported_ext law (fun x -> D.expect (play x) obs) (resumed b k a ideal j);
  D.expect_bind law play obs
