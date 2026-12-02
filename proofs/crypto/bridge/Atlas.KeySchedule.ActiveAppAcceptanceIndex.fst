module Atlas.KeySchedule.ActiveAppAcceptanceIndex

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module Nom = Atlas.KeySchedule.ActiveAppNomination
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Pair = Atlas.KeySchedule.ActiveAppNominatedPair
module F = Atlas.KeySchedule.TerminalFilter
module D = SSProve.Distribution
module L = FStar.List.Tot

let index (#s:Type0) (st:T.state s) (i:N.sid) =
  match Pick.nominated st i,C.first i st.past with
  | Some _,Some r -> Some (L.length r.C.prior)
  | _ -> None

private let rec earlier (#s:Type0) (i:N.sid) (ts:list (C.tick s)) :
  Lemma (match C.first i ts with | None -> True | Some r -> L.length r.prior < L.length ts) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    earlier i prior; match C.first i prior with | Some _ -> () | None ->
    match h with | C.Quiet _ -> () | C.Ran j cell _ _ _ q ->
    match cell.side with | N.Server -> () | N.Client ->
    match C.accepts q.milestones with | None | Some _ -> ()

let score (#s:Type0) (a:N.adversary) (ideal:bool) (st:T.state s) (i:N.sid) =
  F.win (Nom.selected a ideal st.world i)

let below (#s:Type0) (a:N.adversary) (ideal:bool) (n:nat) (st:T.state s) (i:N.sid) =
  match index st i with | Some j -> if j < n then score a ideal st i else 0.0R | None -> 0.0R

let at (#s:Type0) (a:N.adversary) (ideal:bool) (j:nat) (st:T.state s) (i:N.sid) =
  if index st i = Some j then score a ideal st i else 0.0R

let choose (#s:Type0) (a:N.adversary) (f:T.state s -> N.sid -> Tot real) (st:T.state s) =
  D.expect (a.nominate st.world.public_log) (f st)

private let terminal (#s:Type0) (a:N.adversary) (ideal:bool) (n:nat) (st:T.state s{L.length st.past <= n}) :
  Lemma (F.win (Nom.terminal a ideal st.world) == choose a (below a ideal n) st) =
  let d = a.nominate st.world.public_log in
  let one i : Lemma (below a ideal n st i == (if st.world.bad then 0.0R else score a ideal st i)) =
    Pick.eligible st i; earlier i st.past;
    match Pick.nominated st i with | None -> () | Some _ ->
      match C.first i st.past with | Some _ -> () | None -> false_elim () in
  FStar.Classical.forall_intro one;
  if st.world.bad then (
    D.expect_ext d (below a ideal n st) (fun _ -> 0.0R);
    Atlas.KeySchedule.EntropyFactor.constant d 0.0R)
  else F.bind_score d (Nom.selected a ideal st.world) (below a ideal n st)

let part (#s:Type0) (d:D.dist (T.state s)) (a:N.adversary) (ideal:bool) (j:nat) =
  D.expect d (choose a (at a ideal j))

let rec sum (f:nat -> Tot real) (n:nat) : Tot real (decreases n) =
  if n = 0 then 0.0R else f (n-1) +. sum f (n-1)

private let split_real (j:nat) (n:pos) (x:real) :
  Lemma ((if j < n then x else 0.0R) == (if j = n-1 then x else 0.0R) +. (if j < n-1 then x else 0.0R)) = ()

private let split (#s:Type0) (a:N.adversary) (ideal:bool) (n:pos) (st:T.state s) (i:N.sid) :
  Lemma (below a ideal n st i == at a ideal (n-1) st i +. below a ideal (n-1) st i) =
  match index st i with | None -> () | Some j -> split_real j n (score a ideal st i)

#push-options "--z3rlimit 40"
private let rec partition (#s:Type0) (d:D.dist (T.state s)) (a:N.adversary) (ideal:bool) (n:nat) :
  Lemma (D.expect d (choose a (below a ideal n)) == sum (part d a ideal) n) (decreases n) =
  if n = 0 then (
    let zero (st:T.state s) : Lemma (choose a (below a ideal n) st == 0.0R) =
      let one i : Lemma (below a ideal n st i == 0.0R) = match index st i with | None | Some _ -> () in
      FStar.Classical.forall_intro one; D.expect_ext (a.nominate st.world.public_log) (below a ideal n st) (fun _ -> 0.0R);
      Atlas.KeySchedule.EntropyFactor.constant (a.nominate st.world.public_log) 0.0R in
    FStar.Classical.forall_intro zero; D.expect_ext d (choose a (below a ideal n)) (fun _ -> 0.0R);
    Atlas.KeySchedule.EntropyFactor.constant d 0.0R)
  else (
    partition d a ideal (n-1);
    let left = at #s a ideal (n-1) in let right = below #s a ideal (n-1) in
    let each (st:T.state s) : Lemma (choose a (below a ideal n) st == choose a left st +. choose a right st) =
      let one i : Lemma (below a ideal n st i == left st i +. right st i) = split a ideal n st i in
      FStar.Classical.forall_intro one;
      D.expect_ext (a.nominate st.world.public_log) (below a ideal n st) (fun i -> left st i +. right st i);
      D.expect_add (a.nominate st.world.public_log) (left st) (right st) in
    FStar.Classical.forall_intro each;
    D.expect_ext d (choose a (below a ideal n)) (fun st -> choose a left st +. choose a right st);
    D.expect_add d (choose a left) (choose a right))

#pop-options
let exact (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) :
  Lemma (F.win (Nom.run b k a ideal) == sum (part (T.experiment b k a.act) a ideal) b.actions) =
  let d = T.experiment b k a.act in let n = b.actions in
  Pair.chronology b k a ideal; T.action_bound b k a.act;
  FStar.Classical.forall_intro (terminal #s a ideal n);
  let full (st:T.state s) = F.win (Nom.terminal a ideal st.world) in
  F.bind_score d (fun st -> Nom.terminal a ideal st.world) full;
  D.supported_mono d (fun st -> L.length st.past <= b.actions) (fun st -> full st == choose a (below a ideal n) st);
  D.expect_supported_ext d full (choose a (below a ideal n));
  partition d a ideal n

private let column (#t:Type0) (p:t -> nat -> Tot real) (j:nat) (x:t) = p x j
private let partial (#t:Type0) (p:t -> nat -> Tot real) (n:nat) (x:t) = sum (p x) n
private let average (#t:Type0) (d:D.dist t) (p:t -> nat -> Tot real) (j:nat) =
  D.expect d (column p j)

private let rec sum_average (#t:Type0) (d:D.dist t) (p:t -> nat -> Tot real) (n:nat) :
  Lemma (D.expect d (partial p n) == sum (average d p) n) (decreases n) =
  if n = 0 then (
    D.expect_ext d (partial p n) (fun _ -> 0.0R);
    Atlas.KeySchedule.EntropyFactor.constant d 0.0R)
  else (
    sum_average d p (n-1);
    let left = column p (n-1) in let right = partial p (n-1) in
    D.expect_add d left right;
    D.expect_ext d (partial p n) (fun x -> left x +. right x))

let sum_expect (#t:Type0) (d:D.dist t) (p:t -> nat -> Tot real) (n:nat) :
  Lemma (D.expect d (fun x -> sum (p x) n) == sum (fun j -> D.expect d (fun x -> p x j)) n) =
  sum_average d p n;
  assert ((fun x -> sum (p x) n) == partial p n) by (FStar.Tactics.trefl ());
  assert ((fun j -> D.expect d (fun x -> p x j)) == average d p) by (FStar.Tactics.trefl ())

private let by_coin (#s #t:Type0) (b:N.limits) (k:N.kernel s) (f:t -> N.adversary)
  (ideal:bool) (rho:t) (j:nat) =
  let a = f rho in part (T.experiment b k a.act) a ideal j

let by_setup (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (ideal:bool) (z:N.setup s) (j:nat) =
  let (|pub,k|) = z in average coins (by_coin b k (f pub) ideal) j

private let provision (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (ideal:bool) (z:N.setup s) :
  Lemma (F.win (Nom.at b coins f ideal z) == sum (by_setup b coins f ideal z) b.actions) =
  let (|pub,k|) = z in let p = by_coin b k (f pub) ideal in
  let one rho : Lemma (F.win (Nom.run b k (f pub rho) ideal) == sum (p rho) b.actions) =
    assert (by_coin b k (f pub) ideal rho ==
      part (T.experiment b k (f pub rho).act) (f pub rho) ideal) by (FStar.Tactics.trefl ());
    exact b k (f pub rho) ideal in
  FStar.Classical.forall_intro one;
  F.bind_score coins (fun rho -> Nom.run b k (f pub rho) ideal) (partial p b.actions);
  sum_average coins p b.actions;
  assert (Nom.at b coins f ideal (|pub,k|) == D.bind coins (fun rho -> Nom.run b k (f pub rho) ideal))
    by (FStar.Tactics.trefl ());
  assert (by_setup b coins f ideal (|pub,k|) == average coins (by_coin b k (f pub) ideal)) by (FStar.Tactics.trefl ())

let per_index (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (ideal:bool) (j:nat) =
  average setup (by_setup b coins f ideal) j

let score_at (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (bit:bool) (j:nat) (z:N.setup s) =
  let (|pub,k|) = z in D.expect coins (fun rho -> let a = f pub rho in part (T.experiment b k a.act) a bit j)

let per_index_expect (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (bit:bool) (j:nat) :
  Lemma (per_index b setup coins f bit j == D.expect setup (score_at b coins f bit j)) =
  let one (z:N.setup s) : Lemma (column (by_setup b coins f bit) j z == score_at b coins f bit j z) =
    match z with | (|pub,k|) ->
      assert (column (by_setup b coins f bit) j (|pub,k|) ==
        score_at b coins f bit j (|pub,k|)) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  D.expect_ext setup (column (by_setup b coins f bit) j) (score_at b coins f bit j)

let sampled (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (ideal:bool) :
  Lemma (F.win (Nom.experiment b setup coins f ideal) == sum (per_index b setup coins f ideal) b.actions) =
  FStar.Classical.forall_intro (provision #s b coins f ideal);
  F.bind_score setup (Nom.at b coins f ideal) (partial (by_setup b coins f ideal) b.actions);
  sum_average setup (by_setup b coins f ideal) b.actions;
  assert (per_index b setup coins f ideal == average setup (by_setup b coins f ideal)) by (FStar.Tactics.trefl ())

private let rec add_bounds (p q eps:nat -> Tot real) (n:nat) :
  Lemma (requires forall j. j < n ==> SSProve.Game.gap_le (p j) (q j) (eps j))
    (ensures SSProve.Game.gap_le (sum p n) (sum q n) (sum eps n)) (decreases n) =
  if n > 0 then (
    eliminate forall j. j < n ==> SSProve.Game.gap_le (p j) (q j) (eps j) with (n-1);
    add_bounds p q eps (n-1))

let budget (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (eps:nat -> Tot real) :
  Lemma (requires forall j. j < b.actions ==> SSProve.Game.gap_le
      (per_index b setup coins f false j) (per_index b setup coins f true j) (eps j))
    (ensures SSProve.Game.gap_le (F.win (Nom.experiment b setup coins f false))
      (F.win (Nom.experiment b setup coins f true)) (sum eps b.actions)) =
  sampled b setup coins f false; sampled b setup coins f true;
  add_bounds (per_index b setup coins f false) (per_index b setup coins f true) eps b.actions
