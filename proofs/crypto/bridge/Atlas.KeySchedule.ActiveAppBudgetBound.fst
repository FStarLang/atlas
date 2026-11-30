module Atlas.KeySchedule.ActiveAppBudgetBound

// The replay walk's budget, bounded. Under a coverage premise (every enabled
// turn is served by an exact dispatcher), each turn is charged at most the
// share-collision terms of its fresh draws, which are at most `per_share`
// per protected share. Exposure is dominated by the potential (Core DH
// shares plus native turns), which starts at 0 and grows by at most
// 16*calls+1 per turn. Summing over `fuel` turns gives
// fuel * per_share * (16*calls+1) * fuel, BDEFKK's quadratic collision term.

open FStar.Real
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
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module Guard = Atlas.KeySchedule.X25519CurveGuard
module X = Atlas.KeySchedule.X25519
module DB = TLS.Components
module B = TLS13.Bytes
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

unfold type tail_kernel =
  tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec}

unfold type instantiated (pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:tail_kernel) (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  e:C.setup{e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub /\ e.C.dh == f.End.x /\
    Atlas.KeySchedule.Primitives.agrees Bound.limit e.C.pr}

// Every enabled turn of the replay walk is served by an exact dispatcher.
let coverage (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools) (e:instantiated pub keys bs f clock tail profile) : prop =
  forall (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (a:N.action).
    CW.enabled e (F.control e z) a ==> TC.covered keys bs f clock sh rt e (F.control e z) a

let premises (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools) (e:instantiated pub keys bs f clock tail profile) : prop =
  SZ.v clock > 0 /\ Guard.scalar_blind /\ (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
  coverage keys bs f clock tail sh profile rt e

unfold let cost (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools) (e:instantiated pub keys bs f clock tail profile) :
  BW.costs e (RW.replay keys bs f clock tail sh profile e) =
  RW.cost keys bs f clock tail sh profile rt e (TD.residual keys bs f clock tail sh profile e)

let per_share_nonneg () : Lemma (0.0R <=. TC.per_share) = SSProve.Word.point_mass_bounds 256

let potential_at (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (c:BW.costs e dom)
  (run:BW.turns e dom go c) (z:BW.state e dom) :
  Lemma (EG.potential (BW.model e dom go norm c run) z == EG.mu (snd (fst z)) + L.length (fst (fst z)).T.past) =
  assert (EG.potential (BW.model e dom go norm c run) z == EG.mu (snd (fst z)) + L.length (fst (fst z)).T.past)
    by (FStar.Tactics.norm [delta_only [`%EG.potential; `%BW.model]; iota; zeta]; FStar.Tactics.trefl ())

let scale_nonneg (c:real) (g:nat) : Lemma (requires 0.0R <=. c) (ensures 0.0R <=. c *. of_int g) = ()

let scale_le (c r:real) (x y:nat) :
  Lemma (requires 0.0R <=. c /\ r <=. of_int x *. c /\ x <= y) (ensures r <=. c *. of_int y) =
  assert (of_int x *. c <=. of_int y *. c)

// The per-turn risk is at most per_share times the potential.
let risk_bound (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools) (e:instantiated pub keys bs f clock tail profile)
  (go:CW.drive e) (norm:Back.normalized e go)
  (run:BW.turns e (RW.replay keys bs f clock tail sh profile e) go (cost keys bs f clock tail sh profile rt e))
  (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (a:N.action) :
  Lemma (requires premises keys bs f clock tail sh profile rt e)
    (ensures (let dom = RW.replay keys bs f clock tail sh profile e in let c = cost keys bs f clock tail sh profile rt e in
      BW.risk e dom c z a <=. TC.per_share *. of_int (EG.potential (BW.model e dom go norm c run) z))) =
  [@@FStar.Attributes.inline_let_vc] let dom = RW.replay keys bs f clock tail sh profile e in
  [@@FStar.Attributes.inline_let_vc] let c = cost keys bs f clock tail sh profile rt e in
  potential_at e dom go norm c run z; per_share_nonneg ();
  EG.dominates #e (fst z);
  scale_nonneg TC.per_share (EG.potential (BW.model e dom go norm c run) z);
  if CW.enabled e (F.control e z) a then (
    assert (BW.risk e dom c z a == RW.cost keys bs f clock tail sh profile rt e (TD.residual keys bs f clock tail sh profile e) z a)
      by (FStar.Tactics.norm [delta_only [`%BW.risk; `%cost]; iota; zeta]; FStar.Tactics.smt ());
    TC.covered_cost keys bs f clock tail sh profile rt e z a;
    TC.collision_bound keys bs f clock rt e z a;
    scale_le TC.per_share (TC.collision keys bs f clock rt e z a) (TC.exposure (fst z))
      (EG.potential (BW.model e dom go norm c run) z))
  else
    assert (BW.risk e dom c z a == 0.0R)
      by (FStar.Tactics.norm [delta_only [`%BW.risk]; iota; zeta]; FStar.Tactics.smt ())

let initial_potential (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (c:BW.costs e dom)
  (run:BW.turns e dom go c) :
  Lemma (EG.potential (BW.model e dom go norm c run) (BW.initial e dom) == 0) =
  potential_at e dom go norm c run (BW.initial e dom);
  assert (fst (BW.initial e dom) == C.origin e) by (
    FStar.Tactics.norm [delta_only [`%BW.initial; `%Atlas.KeySchedule.ActiveAppOriginWalk.initial; `%F.initial]; iota; zeta];
    FStar.Tactics.trefl ());
  assert (snd (C.origin e) == DB.initial /\ (fst (C.origin e)).T.past == []);
  assert_norm (EG.mu DB.initial == 0)

let walk_budget (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (c:BW.costs e dom)
  (run:BW.turns e dom go c) (fuel:nat) : real =
  W.budget (BW.model e dom go norm c run) (BW.risk e dom c) fuel (BW.initial e dom)

// The non-vacuous budget: quadratic in the number of turns, linear in the
// per-turn query bound, at 64*2^-256 per protected share.
let budget (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools) (e:instantiated pub keys bs f clock tail profile)
  (go:CW.drive e) (norm:Back.normalized e go)
  (run:BW.turns e (RW.replay keys bs f clock tail sh profile e) go (cost keys bs f clock tail sh profile rt e))
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (Q.bounded (CW.tick e go s a) calls))) (fuel:nat) :
  Lemma (requires premises keys bs f clock tail sh profile rt e)
    (ensures (let dom = RW.replay keys bs f clock tail sh profile e in let c = cost keys bs f clock tail sh profile rt e in
      walk_budget e dom go norm c run fuel <=. of_int fuel *. TC.per_share *. (of_int (16 * calls + 1) *. of_int fuel))) =
  [@@FStar.Attributes.inline_let_vc] let dom = RW.replay keys bs f clock tail sh profile e in
  [@@FStar.Attributes.inline_let_vc] let c = cost keys bs f clock tail sh profile rt e in
  [@@FStar.Attributes.inline_let_vc] let m = BW.model e dom go norm c run in
  let k = 16 * calls + 1 in
  per_share_nonneg ();
  BS.sum m (BW.risk e dom c) (EG.potential m) TC.per_share k
    (fun u a -> risk_bound keys bs f clock tail sh profile rt e go norm run u a)
    (fun u a -> EG.backed e dom go norm c run calls bound u a) fuel (BW.initial e dom);
  initial_potential e dom go norm c run;
  assert (walk_budget e dom go norm c run fuel == W.budget m (BW.risk e dom c) fuel (BW.initial e dom))
    by (FStar.Tactics.norm [delta_only [`%walk_budget]]; FStar.Tactics.trefl ());
  assert (BS.below TC.per_share (of_int k) fuel (of_int 0) ==
    of_int fuel *. TC.per_share *. (of_int 0 +. of_int k *. of_int fuel))
