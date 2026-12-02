module Atlas.KeySchedule.ActiveAppReportStore

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Cut = Atlas.KeySchedule.ActiveAppReportCut
module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module Idx = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module A = Atlas.KeySchedule.ActiveAppFreshPair
module Suf = Atlas.KeySchedule.ActiveAppSuffixLoss
module Ent = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module D = SSProve.Distribution
module F = TLS.OutputFunctionality
module E = SSProve.Stopped

type terminal (s:Type0) = T.state s & N.sid
let candidate (#s:Type0) (p:Tick.pair) (j:nat) (v:terminal s) =
  let st,id = v in match Pick.nominated st id with | None -> None | Some w ->
    if Idx.index st id = Some j && Pick.addresses w = p then Some w.app else None

let test (#s:Type0) (a:N.adversary) (p:Tick.pair) (j:nat) (v:terminal s) : A.test =
  let st,id = v in if Some? (candidate p j v) then A.observe a st.world.public_log id (N.revealed st.world id) else fun _ -> 0.0R

// Nothing is demanded of the store for a different nominee, an ineligible
// acceptance, or an off-index world; matching nominations need both honest rows.
let agrees (#s:Type0) (p:Tick.pair) (j:nat) (v:terminal s) (db:F.state) =
  match candidate p j v with | None -> True | Some ks ->
    A.read (fst p) db == Some ks.client_app /\ A.read (snd p) db == Some ks.server_app

private let zero (f:A.test{forall ks. f ks == 0.0R}) : Lemma (A.uniform f == 0.0R) =
  let d = Ent.sample 32 in let one ck : Lemma (A.outer f ck == 0.0R) =
    D.expect_ext d (A.right f ck) (fun _ -> 0.0R); Factor.constant d 0.0R in
  FStar.Classical.forall_intro one; D.expect_ext d (A.outer f) (fun _ -> 0.0R); Factor.constant d 0.0R

let tester (#s:Type0) (a:N.adversary) (p:Tick.pair) (j:nat) (ideal:bool) : terminal s -> A.test =
  if ideal then Suf.random (test a p j) else test a p j

let score (#s:Type0) (a:N.adversary) (p:Tick.pair) (j:nat) (ideal:bool) (v:terminal s) =
  Cut.score a ideal j [p] (fst v) (snd v)

let exact (#s:Type0) (a:N.adversary) (p:Tick.pair) (j:nat) (ideal:bool)
  (v:terminal s) (db:F.state{agrees p j v db}) :
  Lemma (Suf.stored (tester a p j ideal) (fst p) (snd p) (E.Normal (v,db)) == score a p j ideal v) =
  let st,id = v in let f = test a p j v in
  match candidate p j v with
  | None -> zero f;
    (match Pick.nominated st id with | None | Some _ -> ());
    (match A.read (fst p) db,A.read (snd p) db with | Some _,Some _ | _,_ -> ())
  | Some ks -> Pick.eligible st id;
    let Some w = Pick.nominated st id in
    assert (N.nominated_keys st.world id == Some ks);
    if ideal then (
      A.random_answer a st.world id;
      assert (f == A.observe a st.world.public_log id (N.revealed st.world id)))

module P = Atlas.KeySchedule.ActivePairCut
let named (#s:Type0) (a:N.adversary) (st:T.state s) =
  D.map (fun (id:N.sid) -> (st,id)) (a.nominate st.world.public_log)

let resumed (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (x:P.boundary s) =
  D.bind (P.resume b k a.act x) (named a)

let nominated (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (x:P.boundary s)
  (p:Tick.pair) (j:nat) (ideal:bool) :
  Lemma (D.expect (resumed b k a x) (score a p j ideal) == Cut.fixed_pair b k a ideal j x p) =
  let f = score #s a p j ideal in let g = Cut.score #s a ideal j [p] in
  let one (st:T.state s) : Lemma (D.expect (named a st) f == Idx.choose a g st) =
    D.expect_map_as (a.nominate st.world.public_log) (fun id -> (st,id)) f (g st) in
  FStar.Classical.forall_intro one;
  let d = P.resume b k a.act x in D.expect_bind d (named a) f;
  D.expect_ext d (fun st -> D.expect (named a st) f) (Idx.choose a g)

module G = SSProve.Game
module Ordered = Atlas.KeySchedule.ActiveAppOrderedIssue
module First = Atlas.KeySchedule.ActiveAppFirstIssue
module Guard = Atlas.KeySchedule.ActiveAppGuardedTest
module Bound = Atlas.KeySchedule.ActiveAppOriginBound
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference

// None represents missing simulator mass, not a successful zero-key answer.
type output (s:Type0) = E.result (terminal s & F.state)
type joint (s:Type0) = terminal s & option (output s)
let coupled (#s:Type0) (p:Tick.pair) (j:nat) (z:joint s) : prop =
  let v,out = z in match out with
  | Some (E.Normal (u,db)) -> u == v /\ agrees p j v db
  | None | Some E.Win -> None? (candidate p j v)
let checked (#s:Type0) (a:N.adversary) (p:Tick.pair) (j:nat) (ideal:bool) (out:option (output s)) =
  match out with | None -> 0.0R | Some v -> Suf.stored (tester a p j ideal) (fst p) (snd p) v

let compare (#s:Type0) (a:N.adversary) (p:Tick.pair) (j:nat) (ideal:bool) (d:D.dist (joint s))
  (bad:(joint s -> Tot bool){forall z. not (bad z) ==> coupled p j z}) :
  Lemma (G.gap_le (D.expect d (fun z -> score a p j ideal (fst z)))
    (D.expect d (fun z -> checked a p j ideal (snd z))) (D.probability d bad)) =
  let l (z:joint s) = score a p j ideal (fst z) in let r (z:joint s) = checked a p j ideal (snd z) in
  let charge = D.indicator bad in
  let each (z:joint s) : Lemma (l z <=. r z +. charge z /\ r z <=. l z +. charge z) =
    let v,out = z in let st,id = v in
    D.probability_bounds (Atlas.KeySchedule.ActiveAppNomination.selected a ideal st.world id) Atlas.KeySchedule.TerminalFilter.accepts;
    (match Pick.nominated st id with | None | Some _ -> ());
    match out with
    | None | Some E.Win -> (match candidate p j v with | None | Some _ -> ())
    | Some (E.Normal (u,db)) ->
      if not (bad z) then exact a p j ideal v db else
      match A.read (fst p) db,A.read (snd p) db with | Some ck,Some sk ->
        let ks = {N.client_app=ck;server_app=sk} in let f = tester a p j ideal u in
        assert (0.0R <=. f ks /\ f ks <=. 1.0R)
      | _ -> () in
  FStar.Classical.forall_intro each;
  D.supported_all d (fun z -> l z <=. r z +. charge z); D.supported_all d (fun z -> r z <=. l z +. charge z);
  D.expect_mono d l (fun z -> r z +. charge z); D.expect_add d r charge;
  D.expect_mono d r (fun z -> l z +. charge z); D.expect_add d l charge

let surviving (#s:Type0) (z:joint s) : D.dist (output s) =
  match snd z with | None -> D.Abort | Some u -> D.Return u

private let marginal (#v:Type0) (l r:D.dist v{D.equivalent l r}) (g:v -> Tot real) :
  Lemma (D.expect l g == D.expect r g) =
  eliminate forall (f:v -> Tot real). D.expect l f == D.expect r f with g

private let game_eq (#t:Type0) (c:A.client) (h:A.server) (test:t -> A.test) (prog:First.program t) (db:F.state) :
  Lemma (Suf.game c h test prog db == D.expect (E.run prog F.step db) (Suf.stored test c h)) = ()

let native_end (#s:Type0) (z:joint s) : terminal s = fst z
let native_law (#s:Type0) (d:D.dist (joint s)) = D.map native_end d
private let left_marginal (#s:Type0) (d:D.dist (joint s)) (r:D.dist (terminal s){D.equivalent (native_law d) r})
  (g:terminal s -> Tot real) :
  Lemma (D.expect r g == D.expect d (fun z -> g (fst z))) =
  marginal (native_law d) r g; D.expect_map_as d native_end g (fun z -> g (fst z))

let fixed_bound (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (x:P.boundary s)
  (p:Tick.pair) (j:nat) (prog:First.program (terminal s){Ordered.ordered (fst p) (snd p) prog})
  (fuel:nat{First.usable (fst p) (snd p) prog fuel}) (db:F.state{Guard.vacant (fst p) (snd p) db})
  (d:D.dist (joint s)) (bad:joint s -> Tot bool) :
  Lemma (requires D.equivalent (native_law d) (resumed b k a x) /\
      D.equivalent (D.bind d surviving) (E.run prog F.step db) /\
      (forall z. not (bad z) ==> coupled p j z))
    (ensures G.gap_le (Cut.fixed_pair b k a false j x p) (Cut.fixed_pair b k a true j x p)
      (Bound.collision (Ref.size db + fuel) +. 2.0R *. D.probability d bad)) =
  let c = fst p in let h = snd p in let loss = D.probability d bad in
  let side (bit:bool) : Lemma (G.gap_le (Cut.fixed_pair b k a bit j x p) (Suf.game c h (tester a p j bit) prog db) loss) =
    let f = Suf.stored (tester a p j bit) c h in
    nominated b k a x p j bit;
    left_marginal d (resumed b k a x) (score a p j bit);
    marginal (D.bind d surviving) (E.run prog F.step db) f;
    let one (z:joint _) : Lemma (D.expect (surviving z) f == checked a p j bit (snd z)) =
      match snd z with | Some _ | None -> () in
    FStar.Classical.forall_intro one; D.expect_bind d surviving f;
    D.expect_ext d (fun z -> D.expect (surviving z) f) (fun z -> checked a p j bit (snd z));
    compare a p j bit d bad;
    game_eq c h (tester #s a p j bit) prog db;
    assert (D.expect (resumed b k a x) (score a p j bit) == Cut.fixed_pair b k a bit j x p);
    assert (Cut.fixed_pair b k a bit j x p == D.expect d (fun z -> score a p j bit (fst z)));
    assert (Suf.game c h (tester #s a p j bit) prog db == D.expect d (fun z -> checked a p j bit (snd z))) in
  side false; side true;
  Ordered.bound c h prog fuel db (test a p j);
  assert (tester #s a p j false == test #s a p j) by (FStar.Tactics.trefl ());
  assert (tester #s a p j true == Suf.random (test #s a p j)) by (FStar.Tactics.trefl ())
