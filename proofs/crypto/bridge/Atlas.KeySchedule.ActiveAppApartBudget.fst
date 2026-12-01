module Atlas.KeySchedule.ActiveAppApartBudget

// The budget of the apart-intercepting replay walk (`ActiveAppReplayApart`).
// Intercepted (apart server) drives are charged 0; every other enabled
// drive needs coverage by an exact dispatcher, as for the plain replay
// walk. The bound is the same quadratic collision term as
// `ActiveAppBudgetBound.budget`.

open FStar.Real
module RA = Atlas.KeySchedule.ActiveAppReplayApart
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module SS = Atlas.KeySchedule.ActiveAppServerSourced
module BB = Atlas.KeySchedule.ActiveAppBudgetBound
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module TC = Atlas.KeySchedule.ActiveAppTurnCoverage
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module BS = Atlas.KeySchedule.ActiveAppBudgetSum
module EG = Atlas.KeySchedule.ActiveAppExposureGrowth
module Back = Atlas.KeySchedule.ActiveAppBackedController
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module Cov = Atlas.KeySchedule.ActiveAppClientCoverage
module RS = Atlas.KeySchedule.ActiveAppReadSim
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module Guard = Atlas.KeySchedule.X25519CurveGuard
module CS = TLS13.Spec.StateMachine
module DB = TLS.Components
module B = TLS13.Bytes
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

(* Generic: exposure growth on the apart walk *)

let backed (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:AW.apart e dom) (calls:nat)
  (bound:(s:F.state -> a:N.action -> Lemma (Q.bounded (CW.tick e go s a) calls)))
  (x:AW.state e dom) (a:N.action) :
  Lemma (let m = AW.model e dom go norm cost run ap in BS.grows m (EG.potential m) (16 * calls + 1) x a) =
  [@@FStar.Attributes.inline_let_vc] let m = AW.model e dom go norm cost run ap in
  AW.tick_calls e go ap.AW.known calls bound (AW.control e x) a;
  EG.core_growth e.C.pr e.C.parse (Atlas.KeySchedule.DH.completion e.C.dh) (AW.tick e go ap.AW.known (AW.control e x) a) calls
    (snd (fst (fst x)));
  assert (E.run (m.W.tick (m.W.pc x) a) m.W.step (m.W.db x) ==
    E.run (AW.tick e go ap.AW.known (AW.control e x) a)
      (Atlas.KeySchedule.Plan.checked_handler e.C.pr e.C.parse (Atlas.KeySchedule.DH.completion e.C.dh)) (snd (fst (fst x))))
    by (FStar.Tactics.norm [delta_only [`%AW.model; `%C.step; `%Atlas.KeySchedule.ActiveFocusedDH.step]; iota; zeta]; FStar.Tactics.trefl ());
  let law (l:T.state Ep.local -> Tot real) (r:E.result (AW.core & DB.state) -> Tot real) : Lemma (W.local_law m x a l r) =
    AW.local e dom go norm cost run ap x a l r in
  EG.marginal_growth m (16 * calls) x a law

let potential_at (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:AW.apart e dom) (x:AW.state e dom) :
  Lemma (EG.potential (AW.model e dom go norm cost run ap) x == EG.mu (snd (fst (fst x))) + L.length (fst (fst (fst x))).T.past) =
  assert (EG.potential (AW.model e dom go norm cost run ap) x == EG.mu (snd (fst (fst x))) + L.length (fst (fst (fst x))).T.past)
    by (FStar.Tactics.norm [delta_only [`%EG.potential; `%AW.model]; iota; zeta]; FStar.Tactics.trefl ())

let initial_potential (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:AW.apart e dom) :
  Lemma (EG.potential (AW.model e dom go norm cost run ap) (AW.initial e dom) == 0) =
  potential_at e dom go norm cost run ap (AW.initial e dom);
  assert (fst (AW.initial e dom) == BW.initial e dom) by (
    FStar.Tactics.norm [delta_only [`%AW.initial]; iota; zeta]; FStar.Tactics.trefl ());
  BB.potential_at e dom go norm cost run (BW.initial e dom);
  BB.initial_potential e dom go norm cost run

(* The instance *)

unfold type setup (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (v:N.kernel CS.connection_state) = RA.setup keys bs f clock tail v

// Every enabled drive that is not an intercepted apart drive is served by
// an exact dispatcher.
let coverage (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:setup keys bs f clock tail v) : prop =
  forall (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (a:N.action).
    (CW.enabled e (F.control e (fst x)) a /\ None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) a)) ==>
    TC.covered keys bs f clock sh rt e (F.control e (fst x)) a

let premises (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:setup keys bs f clock tail v) : prop =
  SZ.v clock > 0 /\ Guard.scalar_blind /\ (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
  coverage keys bs f clock tail sh profile rt v e

#push-options "--z3rlimit 100"
let risk_bound (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:setup keys bs f clock tail v)
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{limit == Bound.limit /\ Atlas.KeySchedule.Primitives.agrees limit e.C.pr})
  (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (a:N.action) :
  Lemma (requires premises keys bs f clock tail sh profile rt v e)
    (ensures (let dom = RA.domain keys bs f clock tail sh profile v e in
      let m = AW.model e dom (RA.controller keys bs f clock sh rt expand limit e) (RA.normalized keys bs f clock sh rt expand limit e)
        (RA.cost keys bs f clock tail sh profile rt v e) (RA.turns keys bs f clock tail sh profile rt v e expand limit)
        (RA.apart keys bs f clock tail sh profile v e) in
      AW.risk e dom (RA.apart keys bs f clock tail sh profile v e) (RA.cost keys bs f clock tail sh profile rt v e) x a <=.
        TC.per_share *. of_int (EG.potential m x))) =
  [@@FStar.Attributes.inline_let_vc] let dom = RA.domain keys bs f clock tail sh profile v e in
  [@@FStar.Attributes.inline_let_vc] let go = RA.controller keys bs f clock sh rt expand limit e in
  [@@FStar.Attributes.inline_let_vc] let norm = RA.normalized keys bs f clock sh rt expand limit e in
  [@@FStar.Attributes.inline_let_vc] let c = RA.cost keys bs f clock tail sh profile rt v e in
  [@@FStar.Attributes.inline_let_vc] let run = RA.turns keys bs f clock tail sh profile rt v e expand limit in
  [@@FStar.Attributes.inline_let_vc] let ap = RA.apart keys bs f clock tail sh profile v e in
  [@@FStar.Attributes.inline_let_vc] let m = AW.model e dom go norm c run ap in
  potential_at e dom go norm c run ap x; BB.per_share_nonneg ();
  EG.dominates #e (fst (fst x));
  BB.scale_nonneg TC.per_share (EG.potential m x);
  let z = fst x in
  assert (ap.AW.known == RA.known pub clock f.End.reader) by (
    FStar.Tactics.norm [delta_only [`%RA.apart]; iota; zeta]; FStar.Tactics.trefl ());
  if Some? (AW.intercept e ap.AW.known (AW.control e x) a) then
    assert (AW.risk e dom ap c x a == 0.0R) by (FStar.Tactics.norm [delta_only [`%AW.risk]; iota; zeta]; FStar.Tactics.smt ())
  else (
    assert (AW.risk e dom ap c x a == BW.risk e dom c z a) by (FStar.Tactics.norm [delta_only [`%AW.risk]; iota; zeta]; FStar.Tactics.smt ());
    if CW.enabled e (F.control e z) a then (
      assert (BW.risk e dom c z a == RW.cost keys bs f clock tail sh profile rt e (TD.residual keys bs f clock tail sh profile e) z a)
        by (FStar.Tactics.norm [delta_only [`%BW.risk; `%RA.cost]; iota; zeta]; FStar.Tactics.smt ());
      assert (TC.covered keys bs f clock sh rt e (F.control e z) a);
      TC.covered_cost keys bs f clock tail sh profile rt e z a;
      TC.collision_bound keys bs f clock rt e z a;
      BB.scale_le TC.per_share (TC.collision keys bs f clock rt e z a) (TC.exposure (fst z)) (EG.potential m x))
    else
      assert (BW.risk e dom c z a == 0.0R) by (FStar.Tactics.norm [delta_only [`%BW.risk]; iota; zeta]; FStar.Tactics.smt ()))
#pop-options

private let close (w w' c:real) (g calls fuel:nat) :
  Lemma (requires w == w' /\ g == 0 /\ w' <=. BS.below c (of_int (16 * calls + 1)) fuel (of_int g))
    (ensures w <=. of_int fuel *. c *. (of_int (16 * calls + 1) *. of_int fuel)) = ()

let walk_budget (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (c:BW.costs e dom)
  (run:BW.turns e dom go c) (ap:AW.apart e dom) (fuel:nat) : real =
  W.budget (AW.model e dom go norm c run ap) (AW.risk e dom ap c) fuel (AW.initial e dom)

// The non-vacuous budget of the apart walk: the same quadratic term.
let budget (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:setup keys bs f clock tail v)
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{limit == Bound.limit /\ Atlas.KeySchedule.Primitives.agrees limit e.C.pr}) (calls:nat{calls >= 11}) (fuel:nat) :
  Lemma (requires premises keys bs f clock tail sh profile rt v e)
    (ensures walk_budget e (RA.domain keys bs f clock tail sh profile v e)
      (RA.controller keys bs f clock sh rt expand limit e) (RA.normalized keys bs f clock sh rt expand limit e)
      (RA.cost keys bs f clock tail sh profile rt v e) (RA.turns keys bs f clock tail sh profile rt v e expand limit)
      (RA.apart keys bs f clock tail sh profile v e) fuel <=.
      of_int fuel *. TC.per_share *. (of_int (16 * calls + 1) *. of_int fuel)) =
  [@@FStar.Attributes.inline_let_vc] let dom = RA.domain keys bs f clock tail sh profile v e in
  [@@FStar.Attributes.inline_let_vc] let go = RA.controller keys bs f clock sh rt expand limit e in
  [@@FStar.Attributes.inline_let_vc] let norm = RA.normalized keys bs f clock sh rt expand limit e in
  [@@FStar.Attributes.inline_let_vc] let c = RA.cost keys bs f clock tail sh profile rt v e in
  [@@FStar.Attributes.inline_let_vc] let run = RA.turns keys bs f clock tail sh profile rt v e expand limit in
  [@@FStar.Attributes.inline_let_vc] let ap = RA.apart keys bs f clock tail sh profile v e in
  [@@FStar.Attributes.inline_let_vc] let m = AW.model e dom go norm c run ap in
  let k = 16 * calls + 1 in
  BB.per_share_nonneg ();
  BS.sum m (AW.risk e dom ap c) (EG.potential m) TC.per_share k
    (fun u a -> risk_bound keys bs f clock tail sh profile rt v e expand limit u a)
    (fun u a -> backed e dom go norm c run ap calls (RA.budget keys bs f clock sh rt expand limit e calls) u a) fuel (AW.initial e dom);
  initial_potential e dom go norm c run ap;
  assert (walk_budget e dom go norm c run ap fuel == W.budget m (AW.risk e dom ap c) fuel (AW.initial e dom))
    by (FStar.Tactics.norm [delta_only [`%walk_budget]]; FStar.Tactics.trefl ());
  close (walk_budget e dom go norm c run ap fuel) (W.budget m (AW.risk e dom ap c) fuel (AW.initial e dom)) TC.per_share
    (EG.potential m (AW.initial e dom)) calls fuel
