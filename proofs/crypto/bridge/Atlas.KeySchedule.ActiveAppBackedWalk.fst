module Atlas.KeySchedule.ActiveAppBackedWalk

open FStar.Real
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module Back = Atlas.KeySchedule.ActiveAppBackedController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Origin = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module Sch = Atlas.KeySchedule.ActiveAppScheduler
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module E = SSProve.Stopped
module DB = TLS.Components
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module P = Atlas.KeySchedule.Plan
module L = FStar.List.Tot
module St = Atlas.KeySchedule.ActiveAppApartStore

private let rec covered (id:N.sid) (xs:F.cache) : Tot bool (decreases xs) =
  match xs with | [] -> false | (j,_)::rest -> id = j || covered id rest

private let rec scan (xs:F.cache) (seek:N.sid -> option F.entry) (db:DB.state) : Tot bool (decreases xs) =
  match xs with | [] -> true | (id,_)::rest ->
    (match seek id with | None -> true | Some v -> Some? (Store.key db (P.address (F.nodes v).master))) && scan rest seek db

private let rec scan_spec (xs:F.cache) (seek:N.sid -> option F.entry) (db:DB.state) :
  Lemma (ensures scan xs seek db <==> (forall id v. covered id xs /\ seek id == Some v ==>
    Some? (Store.key db (P.address (F.nodes v).master)))) (decreases xs) =
  match xs with | [] -> () | (id,entry)::rest -> scan_spec rest seek db;
    let tail = scan rest seek db in
    let here:bool = match seek id with | None -> true | Some v -> Some? (Store.key db (P.address (F.nodes v).master)) in
    let one (j:N.sid) (v:F.entry) : Lemma (here /\ tail /\ covered j xs /\ seek j == Some v ==>
      Some? (Store.key db (P.address (F.nodes v).master))) =
      if j <> id then assert (covered j xs == covered j rest) in
    FStar.Classical.forall_intro_2 one;
    introduce (forall j v. covered j xs /\ seek j == Some v ==> Some? (Store.key db (P.address (F.nodes v).master))) ==>
      (here /\ tail) with (
        let sub (j:N.sid) (v:F.entry) : Lemma (covered j rest /\ seek j == Some v ==>
          Some? (Store.key db (P.address (F.nodes v).master))) =
          assert (covered j rest ==> covered j xs) in
        FStar.Classical.forall_intro_2 sub;
        assert (covered id xs); match seek id with | None | Some _ -> ())

private let rec found (id:N.sid) (xs:F.cache) : Lemma (ensures Some? (F.lookup id xs) ==> covered id xs) (decreases xs) =
  match xs with | [] -> () | (j,_)::rest -> if id <> j then found id rest

let backed (pc:F.state) (db:DB.state) : b:bool{b <==> Fin.backed pc db} =
  [@@FStar.Attributes.inline_let_vc] let seek id = F.lookup id pc.flights in let b = scan pc.flights seek db in
  scan_spec pc.flights seek db;
  let each (id:N.sid) (v:F.entry) : Lemma (b /\ seek id == Some v ==> Some? (Store.key db (P.address (F.nodes v).master))) =
    found id pc.flights in
  FStar.Classical.forall_intro_2 each; b && Atlas.KeySchedule.ActiveAppOfferExponents.check pc.base.C.offers db


private let rec zero (#a:Type0) (d:D.dist a) : Lemma (ensures D.expect d (fun _ -> 0.0R) == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l; zero r | _ -> ()

private let rec restrict (#a #b:Type0) (keep:a -> Tot bool) (f:(x:a{keep x} -> Tot b)) (d:D.dist a) :
  Tot (D.dist b) (decreases d) =
  match d with | D.Abort -> D.Abort | D.Return x -> if keep x then D.Return (f x) else D.Abort
  | D.Choice l r -> D.Choice (restrict keep f l) (restrict keep f r)
  | D.Weighted w l r -> D.Weighted w (restrict keep f l) (restrict keep f r)

private let rec exact (#a #b:Type0) (keep:a -> Tot bool) (f:(x:a{keep x} -> Tot b)) (d:D.dist a)
  (old:a -> Tot real) (test:b -> Tot real) (bad:a -> Tot bool{forall x. bad x == not (keep x)}) :
  Lemma (requires D.probability d bad == 0.0R /\ (forall (x:a{keep x}). test (f x) == old x))
    (ensures D.expect (restrict keep f d) test == D.expect d old) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r -> D.probability_bounds l bad; D.probability_bounds r bad;
    exact keep f l old test bad; exact keep f r old test bad
  | D.Weighted w l r ->
    D.probability_bounds l bad; D.probability_bounds r bad;
    if w.numerator > 0 then exact keep f l old test bad;
    if w.numerator < w.denominator then exact keep f r old test bad

// `hold` is a decidable invariant of the Core control state (flight cache
// and log), established initially, kept by administrative (quiet) actions,
// and kept by enabled turns through the `held` refinement of `turns`.
// `tag` is a public-log marker of the sessions a wrapping walk may intercept
// (ActiveAppApartWalk); it survives every entry except a restart of the id.
// `full` is a completeness invariant of the native world and the wrapping
// walk's store of intercepted sessions, kept by ActiveAppApartWalk.
noeq type domain (e:C.setup) = {
  ok:T.state Ep.local -> prop;
  start:unit -> Lemma (ok (fst (fst (Origin.initial e))));
  accepts:st:T.state Ep.local{ok st} -> a:N.action -> u:T.state Ep.local -> Tot (b:bool{b ==> ok u});
  round:st:T.state Ep.local{ok st} -> a:N.action ->
    Lemma (D.supported (T.step e.limits e.kernel st a) (fun u -> accepts st a u));
  hold:F.state -> Tot bool;
  hold_start:unit -> Lemma (hold (F.control e (Origin.initial e)));
  hold_quiet:z:Origin.state e{ok (fst (fst z)) /\ hold (F.control e z)} -> a:N.action{not (CW.enabled e (F.control e z) a)} ->
    Lemma (hold (F.control e (F.quiet e z a)));
  tag:N.history -> N.sid -> Tot bool;
  tag_step:log:N.history -> j:N.sid -> a:N.action -> r:N.reply ->
    Lemma (requires tag log j /\ (match a,r with | N.Start _ _,N.Started i -> i <> j | _ -> True))
      (ensures tag ((a,r)::log) j);
  full:N.world Ep.local -> St.store -> Tot bool;
  full_start:unit -> Lemma (full (fst (fst (Origin.initial e))).T.world [])
}
unfold type state (e:C.setup) (dom:domain e) = z:Origin.state e{dom.ok (fst (fst z)) /\ dom.hold (F.control e z)}
let initial (e:C.setup) (dom:domain e) : state e dom = dom.start (); dom.hold_start (); Origin.initial e

let good (e:C.setup) (dom:domain e) (out:E.result (F.state & DB.state)) =
  match out with | E.Win -> true | E.Normal (s,db) -> backed s db && dom.hold s

// The Core run of an enabled turn keeps `hold`.
let held (e:C.setup) (dom:domain e) (go:CW.drive e) (z:Origin.state e) (a:N.action{CW.enabled e (F.control e z) a}) : prop =
  D.supported (E.run (go (F.control e z) a) (C.step e) (snd (fst z))) (SSProve.Hoare.outcome (fun s _ -> dom.hold s == true))
unfold type branch (e:C.setup) (dom:domain e) = either (state e dom)
  (x:W.boundary Ep.local F.state{Sch.live (Back.inv e) (snd x)})
let boundary (e:C.setup) (#dom:domain e) (b:branch e dom) : W.boundary Ep.local F.state =
  match b with | Inl z -> fst (fst z),E.Normal (F.control e z,snd (fst z)) | Inr apart -> apart

let stronger (e:C.setup) (dom:domain e) (b:Origin.branch e{good e dom (snd (Origin.boundary e b)) /\ dom.ok (fst (Origin.boundary e b))}) :
  u:branch e dom{boundary e #dom u == Origin.boundary e b /\ Inr? u == Inr? b} =
  match b with | Inl z -> Inl z | Inr (st,E.Win) -> Inr (st,E.Win) | Inr (st,E.Normal (pc,db)) -> Inr (st,E.Normal (pc,db))

private let union_zero (#a:Type0) (d:D.dist a) (p q:a -> Tot real) (bad:a -> Tot bool) :
  Lemma (requires D.expect d p == 0.0R /\ D.expect d q == 0.0R /\
    (forall x. D.indicator bad x <=. p x +. q x))
    (ensures D.probability d bad == 0.0R) =
  D.supported_all d (fun x -> D.indicator bad x <=. p x +. q x);
  D.expect_mono d (D.indicator bad) (fun x -> p x +. q x);
  D.expect_add d p q; D.probability_bounds d bad

let lift (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (z:state e dom)
  (a:N.action{CW.enabled e (F.control e z) a}) (risk:real) (d:D.dist (Origin.branch e){G.coupled e go z a risk d /\ held e dom go z a}) :
  Tot (law:D.dist (branch e dom){let st,db = fst z in
    (forall l. D.expect law (fun b -> l (fst (boundary e #dom b))) == D.expect (T.step e.limits e.kernel st a) l) /\
    (forall r. D.expect law (fun b -> r (snd (boundary e #dom b))) == D.expect (E.run (go (F.control e z) a) (C.step e) db) r) /\
    D.probability law Inr? == D.probability d Inr? /\ D.probability law Inr? <=. risk}) =
  let st,db = fst z in let pc = F.control e z in Fin.synchronized_backed e z; norm pc a db;
  let right = E.run (go pc a) (C.step e) db in
  [@@FStar.Attributes.inline_let_vc] let fail (out:E.result (F.state & DB.state)) = not (good e dom out) in
  [@@FStar.Attributes.inline_let_vc] let kept (out:E.result (F.state & DB.state)) : prop =
    SSProve.Hoare.outcome Fin.backed out /\ SSProve.Hoare.outcome (fun s _ -> dom.hold s == true) out in
  D.supported_conj right (SSProve.Hoare.outcome Fin.backed) (SSProve.Hoare.outcome (fun s _ -> dom.hold s == true));
  let one (out:E.result (F.state & DB.state)) : Lemma (kept out ==> D.indicator fail out == 0.0R) =
    match out with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one; D.supported_mono right kept (fun out -> D.indicator fail out == 0.0R);
  D.expect_supported_ext right (D.indicator fail) (fun _ -> 0.0R); zero right;
  [@@FStar.Attributes.inline_let_vc] let accepts = dom.accepts st a in
  [@@FStar.Attributes.inline_let_vc] let missing (u:T.state Ep.local) = not (accepts u) in
  let native = T.step e.limits e.kernel st a in dom.round st a;
  D.supported_mono native (fun u -> accepts u) (fun u -> D.indicator missing u == 0.0R);
  D.expect_supported_ext native (D.indicator missing) (fun _ -> 0.0R); zero native;
  eliminate forall l. D.expect d (fun b -> l (fst (Origin.boundary e b))) == D.expect native l with (D.indicator missing);
  [@@FStar.Attributes.inline_let_vc] let keep (b:Origin.branch e) = good e dom (snd (Origin.boundary e b)) && accepts (fst (Origin.boundary e b)) in
  [@@FStar.Attributes.inline_let_vc] let bad (b:Origin.branch e) = not (keep b) in
  [@@FStar.Attributes.inline_let_vc] let lhs (b:Origin.branch e) = D.indicator missing (fst (Origin.boundary e b)) in
  [@@FStar.Attributes.inline_let_vc] let rhs (b:Origin.branch e) = D.indicator fail (snd (Origin.boundary e b)) in
  eliminate forall r. D.expect d (fun b -> r (snd (Origin.boundary e b))) == D.expect right r with (D.indicator fail);
  let upper (b:Origin.branch e) : Lemma (D.indicator bad b <=. lhs b +. rhs b) =
    if missing (fst (Origin.boundary e b)) then () else () in
  FStar.Classical.forall_intro upper;
  union_zero #(Origin.branch e) d lhs rhs bad;
  let law = restrict keep (stronger e dom) d in
  let left (l:T.state Ep.local -> Tot real) : Lemma (D.expect law (fun b -> l (fst (boundary e #dom b))) ==
    D.expect (T.step e.limits e.kernel st a) l) =
    exact keep (stronger e dom) d (fun b -> l (fst (Origin.boundary e b))) (fun b -> l (fst (boundary e #dom b))) bad in
  let core (r:E.result (F.state & DB.state) -> Tot real) : Lemma (D.expect law (fun b -> r (snd (boundary e #dom b))) == D.expect right r) =
    exact keep (stronger e dom) d (fun b -> r (snd (Origin.boundary e b))) (fun b -> r (snd (boundary e #dom b))) bad in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro core;
  exact keep (stronger e dom) d (D.indicator Inr?) (D.indicator Inr?) bad; law

let always_held (e:C.setup) (dom:domain e{forall s. dom.hold s}) (go:CW.drive e) (z:Origin.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) : Lemma (held e dom go z a) =
  D.supported_all (E.run (go (F.control e z) a) (C.step e) (snd (fst z))) (SSProve.Hoare.outcome (fun s _ -> dom.hold s == true))

unfold type costs (e:C.setup) (dom:domain e) = state e dom -> N.action -> Tot real
unfold type turns (e:C.setup) (dom:domain e) (go:CW.drive e) (cost:costs e dom) =
  z:state e dom -> a:N.action{CW.enabled e (F.control e z) a} ->
  Tot (d:D.dist (Origin.branch e){G.coupled e go z a (cost z a) d /\ held e dom go z a})

let quiet (e:C.setup) (dom:domain e) (z:state e dom) (a:N.action{not (CW.enabled e (F.control e z) a)}) :
  Tot (u:state e dom{u == F.quiet e z a}) =
  Atlas.KeySchedule.ActiveAppWriterAgreement.administrative e z a;
  let u = F.quiet e z a in dom.round (fst (fst z)) a; dom.hold_quiet z a; let _ = dom.accepts (fst (fst z)) a (fst (fst u)) in u

let turn (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (z:state e dom) (a:N.action) : D.dist (branch e dom) =
  if CW.enabled e (F.control e z) a then lift e dom go norm z a (cost z a) (run z a)
  else D.Return (Inl (quiet e dom z a))

let model (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost) :
  W.model Ep.local F.state (state e dom) =
  {W.b=e.limits;k=e.kernel;a=e.strategy;history=F.history;tick=CW.tick e go;step=C.step e;
   native=(fun (z:state e dom) -> fst (fst z));pc=(fun z -> F.control e z);db=(fun z -> snd (fst z));synced=(fun _ -> ());
   inv=Back.inv e;normal=Back.tick e go norm;turn=turn e dom go norm cost run}

let risk (e:C.setup) (dom:domain e) (cost:costs e dom) (z:state e dom) (a:N.action) =
  if CW.enabled e (F.control e z) a then cost z a else 0.0R

private let local_intro (#s #v #z:Type0) (m:W.model s v z) (u:z) (a:N.action) (d:D.dist (W.branch m){m.turn u a == d})
  (l:T.state s -> Tot real) (r:E.result (v & DB.state) -> Tot real)
  (_:unit{D.expect d (fun b -> l (W.native_of m b)) == D.expect (T.step m.b m.k (m.native u) a) l /\
          D.expect d (fun b -> r (W.core_of m b)) == D.expect (E.run (m.tick (m.pc u) a) m.step (m.db u)) r}) :
  Lemma (W.local_law m u a l r) = ()

let local (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (z:state e dom) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
  Lemma (let m = model e dom go norm cost run in W.local_law m z a l r /\ D.probability (m.turn z a) Inr? <=. risk e dom cost z a) =
  [@@FStar.Attributes.inline_let_vc] let m = model e dom go norm cost run in
  [@@FStar.Attributes.inline_let_vc] let law = m.turn z a in
  if CW.enabled e (F.control e z) a then (
    let d = lift e dom go norm z a (cost z a) (run z a) in
    assert (law == d) by (FStar.Tactics.norm [delta_only [`%model;`%turn];iota;zeta]; FStar.Tactics.smt ());
    let each (b:branch e dom) : Lemma (W.boundary_of m b == boundary e #dom b) = match b with | Inl _ | Inr _ -> () in
    FStar.Classical.forall_intro each;
    D.expect_ext d (fun b -> l (W.native_of m b)) (fun b -> l (fst (boundary e #dom b)));
    D.expect_ext d (fun b -> r (W.core_of m b)) (fun b -> r (snd (boundary e #dom b)));
    eliminate forall f. D.expect d (fun b -> f (fst (boundary e #dom b))) == D.expect (T.step e.limits e.kernel (fst (fst z)) a) f with l;
    eliminate forall f. D.expect d (fun b -> f (snd (boundary e #dom b))) == D.expect (E.run (go (F.control e z) a) (C.step e) (snd (fst z))) f with r;
    assert (m.tick (m.pc z) a == go (F.control e z) a);
    assert (D.probability #(branch e dom) d Inr? <=. cost z a);
    assert (D.expect #(branch e dom) d (fun b -> l (W.native_of m b)) == D.expect (T.step m.b m.k (m.native z) a) l);
    assert (D.expect #(branch e dom) d (fun b -> r (W.core_of m b)) == D.expect (E.run (m.tick (m.pc z) a) m.step (m.db z)) r);
    assert (D.expect #(W.branch m) d (fun b -> l (W.native_of m b)) ==
      D.expect #(branch e dom) d (fun b -> l (W.native_of m b))) by (FStar.Tactics.trefl ());
    assert (D.expect #(W.branch m) d (fun b -> r (W.core_of m b)) ==
      D.expect #(branch e dom) d (fun b -> r (W.core_of m b))) by (FStar.Tactics.trefl ());
    assert (D.probability #(W.branch m) d Inr? == D.probability #(branch e dom) d Inr?) by (FStar.Tactics.trefl ());
    assert (D.probability #(W.branch m) (m.turn z a) Inr? <=. risk e dom cost z a);
    local_intro m z a d l r ())
  else (
    Atlas.KeySchedule.ActiveAppWriterAgreement.administrative e z a;
    [@@FStar.Attributes.inline_let_vc] let u = quiet e dom z a in
    assert (law == D.Return (Inl u)) by (
      FStar.Tactics.norm [delta_only [`%model;`%turn];iota;zeta];
      FStar.Tactics.grewrite (quote (CW.enabled e (F.control e z) a)) (quote false); FStar.Tactics.trefl ());
    assert (m.tick (m.pc z) a == F.administrative e (F.control e z) a);
    assert (W.native_of m (Inl u) == fst (fst u) /\ W.core_of m (Inl u) == E.Normal (F.control e u,snd (fst u))))

module Test = Atlas.KeySchedule.ActiveAppPrefixTest
module Core = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Policy = Atlas.KeySchedule.ActiveAppShareOrigin

private let widen (p q k x y:real) : Lemma
  (requires SSProve.Game.gap_le p q (k +. 2.0R *. x) /\ x <=. y)
  (ensures SSProve.Game.gap_le p q (k +. 2.0R *. y)) = ()

module Unread = Atlas.KeySchedule.ActiveAppUnread

// The primitive (DR/RH/ER) part of `Core.certified`; the scheduler part
// (`Core.unread`) is discharged from the drive.
let primitive (#t:Type0) (r:Core.reduction t) =
  forall random. let prog = Core.program_at r random in
    TLS.DPatternReduction.assumptions r.pr r.parse r.dh 0 r.limit prog false r.preprocess /\
    (forall bit. TLS.RealHybrid.assumptions (TLS.RealHybrid.context r.pr r.parse r.dh 0 r.limit prog false bit) r.entry r.sodh r.xtr r.xpd r.hash) /\
    (forall bit. TLS.EndpointReduction.assumptions (TLS.RealHybrid.context r.pr r.parse r.dh 0 r.limit prog false bit) r.endpoint_hash r.early r.outputs)

let certify (#t:Type0) (r:Core.reduction t) :
  Lemma (requires primitive r /\ Core.unread (SSProve.Oracle.bind r.before r.after)) (ensures Core.certified r) = ()

let application (#t:Type0) (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (reads:(s:F.state -> a:N.action -> Lemma (Core.unread (CW.tick e go s a))))
  (red:Core.reduction t{primitive red /\ red.pr == e.pr /\ red.parse == e.parse /\
    red.dh == Atlas.KeySchedule.DH.completion e.dh /\ red.adversary.act == e.strategy /\ red.reveals == e.limits.actions /\
    SSProve.Oracle.bind red.before red.after == Test.program (model e dom go norm cost run) red.adversary CW.view e.limits.actions (initial e dom)}) :
  Lemma (let m = model e dom go norm cost run in let play = T.experiment e.limits e.kernel e.strategy in let track = Policy.policy Ep.project in
    let fuel = e.limits.actions in let z = initial e dom in
    SSProve.Game.gap_le (Index.part play red.adversary false e.index) (Index.part play red.adversary true e.index)
      (Core.cost red +. 2.0R *. (W.budget m (risk e dom cost) fuel z +.
        D.expect (W.walk m fuel z) (Test.remainder track fuel red.adversary e.index CW.view)))) =
  [@@FStar.Attributes.inline_let_vc] let m = model e dom go norm cost run in
  [@@FStar.Attributes.inline_let_vc] let track = Policy.policy Ep.project in let fuel = e.limits.actions in let z = initial e dom in
  let law (u:state e dom) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
    Lemma (W.local_law m u a l r) = local e dom go norm cost run u a l r in
  let bound (u:state e dom) (a:N.action) : Lemma (D.probability (m.turn u a) Inr? <=. risk e dom cost u a) =
    local e dom go norm cost run u a (fun _ -> 0.0R) (fun _ -> 0.0R) in
  let clean (u:state e dom) : Lemma (Test.ready track e.index CW.view (W.aligned m u)) =
    assert (W.aligned m u == (fst (fst u),E.Normal (F.control e u,snd (fst u)))); CW.ready e u in
  let tick (pc:F.state) (act:N.action) : Lemma (Core.unread (m.tick pc act)) = reads pc act in
  FStar.Classical.forall_intro_2 tick; Unread.program m red.adversary CW.view fuel z; certify red;
  Test.application m red track e.index CW.view fuel z law clean;
  Test.charge_bound m track fuel red.adversary e.index CW.view (risk e dom cost) bound fuel z;
  let play = T.run m.b m.k m.a fuel (m.native z) in
  assert (play == T.experiment e.limits e.kernel e.strategy);
  [@@FStar.Attributes.inline_let_vc] let d = W.walk m fuel z in
  let x = D.expect #(W.marked Ep.local F.state) d (Test.charge track fuel red.adversary e.index CW.view) in
  let y = W.budget m (risk e dom cost) fuel z +. D.expect #(W.marked Ep.local F.state) d (Test.remainder track fuel red.adversary e.index CW.view) in
  widen (Index.part play red.adversary false e.index) (Index.part play red.adversary true e.index) (Core.cost red) x y

// The cut-route fields `pair`/`fuel` of a reduction are unused by the sealed
// route; any well-formed pair fills them.
private let unused_pair : Atlas.KeySchedule.ActiveAppFreshPair.client & Atlas.KeySchedule.ActiveAppFreshPair.server =
  let r = Atlas.KeySchedule.NoPSKExecution.make_nodes 0 0 [] [] in
  P.address r.Atlas.KeySchedule.NoPSKExecution.client_application, P.address r.Atlas.KeySchedule.NoPSKExecution.server_application

// The closed form: the reduction is built from the experiment itself, so no
// caller supplies a scheduler certificate. Its prefix is the whole scheduled
// program (`before` is trivial); its query budget is `fuel * calls`; the only
// remaining hypotheses are the primitive (DR/RH/ER) assumptions at that
// program and the per-tick drive facts (`reads`, `calls`).
let reduction (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= limit})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : Core.reduction unit =
  let m = model e dom go norm cost run in let fuel = e.limits.actions in let z = initial e dom in
  let tick (pc:F.state) (act:N.action) : Lemma (SSProve.QueryBound.bounded (m.tick pc act) calls) = bound pc act in
  FStar.Classical.forall_intro_2 tick; Test.program_budget m adv CW.view fuel calls z;
  {Core.pr=e.pr;dh=Atlas.KeySchedule.DH.completion e.dh;limit;parse=e.parse;
   before=SSProve.Oracle.Ret ();after=(fun () -> Test.program m adv CW.view fuel z);reveals=fuel;queries=fuel*calls;
   pair=(fun _ -> unused_pair);fuel=(fun _ -> 0);
   adversary=adv;preprocess;entry;sodh;xtr;xpd;hash;endpoint_hash;early;outputs}

let secure (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= limit})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : prop =
  let red = reduction e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs in
  let m = model e dom go norm cost run in let play = T.experiment e.limits e.kernel e.strategy in let track = Policy.policy Ep.project in
  let fuel = e.limits.actions in let z = initial e dom in
  SSProve.Game.gap_le (Index.part play adv false e.index) (Index.part play adv true e.index)
    (Core.cost red +. 2.0R *. (W.budget m (risk e dom cost) fuel z +.
      D.expect (W.walk m fuel z) (Test.remainder track fuel adv e.index CW.view)))

let closed (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (reads:(s:F.state -> a:N.action -> Lemma (Core.unread (CW.tick e go s a))))
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives{pr == e.pr}) (limit:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= limit})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires primitive (reduction e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs))
    (ensures secure e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs) =
  let red = reduction e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs in
  assert (SSProve.Oracle.bind red.before red.after == Test.program (model e dom go norm cost run) adv CW.view e.limits.actions (initial e dom));
  application e dom go norm cost run reads red

// The prefix-test remainder is at most the native probability that the
// tested index is excluded by the share-origin policy.
let remainder_bound (e:C.setup) (dom:domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:costs e dom) (run:turns e dom go cost)
  (adv:N.adversary) :
  Lemma (D.expect (W.walk (model e dom go norm cost run) e.limits.actions (initial e dom))
      (Test.remainder (Policy.policy Ep.project) e.limits.actions adv e.index CW.view) <=.
    D.probability (T.experiment e.limits e.kernel e.strategy)
      (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy Ep.project) e.limits.actions e.index)) =
  [@@FStar.Attributes.inline_let_vc] let m = model e dom go norm cost run in
  let law (u:state e dom) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
    Lemma (W.local_law m u a l r) = local e dom go norm cost run u a l r in
  Test.remainder_bound m (Policy.policy Ep.project) e.limits.actions adv e.index CW.view law e.limits.actions (initial e dom);
  assert (T.run m.b m.k m.a e.limits.actions (m.native (initial e dom)) == T.experiment e.limits e.kernel e.strategy)
