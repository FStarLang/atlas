module Atlas.KeySchedule.ActiveAppBoundedSecrecy

// The per-index secrecy charge of `ActiveAppTopSecrecy`, with the walk's
// budget replaced by its explicit collision bound (`ActiveAppBudgetBound`):
// under turn coverage, the charge is the DR/RH/ER reduction cost plus twice
// (fuel^2 * (16*calls+1) * 64*2^-256 plus the prefix-test remainder).

open FStar.Real
module S = Atlas.KeySchedule.ActiveClassicalSampled
module HB = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module Cert = Atlas.KeySchedule.ClientCertificate
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module SZ = FStar.SizeT
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Client = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Q = Atlas.KeySchedule.ActiveAppQuiet
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module Test = Atlas.KeySchedule.ActiveAppPrefixTest
module Core = Atlas.KeySchedule.ActiveAppCoreTest
module Policy = Atlas.KeySchedule.ActiveAppShareOrigin
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Nom = Atlas.KeySchedule.ActiveAppNomination
module Hop = Atlas.KeySchedule.ActiveKeyAuthenticationHop
module Filter = Atlas.KeySchedule.TerminalFilter
module Prim = Atlas.KeySchedule.Primitives
module Transcript = Atlas.KeySchedule.Transcript
module Game = SSProve.Game
module Top = Atlas.KeySchedule.ActiveAppTopSecrecy
module BB = Atlas.KeySchedule.ActiveAppBudgetBound
module TC = Atlas.KeySchedule.ActiveAppTurnCoverage
module Back = Atlas.KeySchedule.ActiveAppBackedController
module F = Atlas.KeySchedule.ActiveAppFlightCache

let collision_term (fuel calls:nat) : real = of_int fuel *. TC.per_share *. (of_int (16 * calls + 1) *. of_int fuel)

let reduction_cost (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.C.limits.N.actions*calls+2) <= limit})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : real =
  Core.cost (BW.reduction e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs)

let remainder (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (adv:N.adversary) : real =
  D.expect (W.walk (BW.model e dom go norm cost run) e.C.limits.N.actions (BW.initial e dom))
    (Test.remainder (Policy.policy E.project) adv e.C.index CW.view)

let split (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.C.limits.N.actions*calls+2) <= limit})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) (bnd:real) :
  Lemma (requires BB.walk_budget e dom go norm cost run e.C.limits.N.actions <=. bnd)
    (ensures Top.loss e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs <=.
      reduction_cost e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs +.
      2.0R *. (bnd +. remainder e dom go norm cost run adv)) =
  assert (Top.loss e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs ==
      reduction_cost e dom go norm cost run calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs +.
      2.0R *. (W.budget (BW.model e dom go norm cost run) (BW.risk e dom cost) e.C.limits.N.actions (BW.initial e dom) +.
        remainder e dom go norm cost run adv))
    by (FStar.Tactics.V2.norm [delta_only [`%Top.loss; `%reduction_cost; `%remainder; `%BB.walk_budget]; zeta]; FStar.Tactics.V2.trefl ())

// The coverage, PKI and curve premises at the instantiated setup.
let local_premises (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) : prop =
  Top.profiled () x s;
  BB.premises x.S.keys x.S.aliases x.S.tools fuel x.S.tail (Top.shape s) () sec.Top.rt (Top.setup () x sec b a j)

let local_reduction (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) : GTot real =
  let e = Top.setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in
  Top.profiled () x s;
  let dom = RW.replay x.S.keys x.S.aliases f fuel x.S.tail sh () e in let rest = TD.fallback x.S.keys x.S.aliases f fuel sh e in
  let residual = TD.residual x.S.keys x.S.aliases f fuel x.S.tail sh () e in
  let expand = sec.Top.rt.RS.expand in
  reduction_cost e dom (RW.controller x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest)
    (RW.normalized x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e))
    (RW.cost x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e residual)
    (RW.turns x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e) residual
      (TD.other x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit))
    sec.Top.calls (RW.budget x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest sec.Top.calls (TD.fallback_calls x.S.keys x.S.aliases f fuel sh e sec.Top.calls))
    e.C.pr (Top.lim b sec) a sec.Top.preprocess sec.Top.entry sec.Top.sodh sec.Top.xtr sec.Top.xpd sec.Top.hash sec.Top.endpoint_hash sec.Top.early sec.Top.outputs

let local_remainder (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) : GTot real =
  let e = Top.setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in
  Top.profiled () x s;
  let dom = RW.replay x.S.keys x.S.aliases f fuel x.S.tail sh () e in let rest = TD.fallback x.S.keys x.S.aliases f fuel sh e in
  let residual = TD.residual x.S.keys x.S.aliases f fuel x.S.tail sh () e in
  let expand = sec.Top.rt.RS.expand in
  remainder e dom (RW.controller x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest)
    (RW.normalized x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e))
    (RW.cost x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e residual)
    (RW.turns x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e) residual
      (TD.other x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit)) a

#push-options "--z3rlimit 100"
let local (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  Lemma (requires local_premises () x s sec b a j)
    (ensures Top.local_charge () x s sec b a j <=.
      local_reduction () x s sec b a j +. 2.0R *. (collision_term b.N.actions sec.Top.calls +. local_remainder () x s sec b a j)) =
  let e = Top.setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in
  Top.profiled () x s;
  let dom = RW.replay x.S.keys x.S.aliases f fuel x.S.tail sh () e in let rest = TD.fallback x.S.keys x.S.aliases f fuel sh e in
  let residual = TD.residual x.S.keys x.S.aliases f fuel x.S.tail sh () e in
  let expand = sec.Top.rt.RS.expand in
  let go = RW.controller x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest in
  let norm = RW.normalized x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e) in
  let run = RW.turns x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e) residual
      (TD.other x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit) in
  let bound = RW.budget x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest sec.Top.calls (TD.fallback_calls x.S.keys x.S.aliases f fuel sh e sec.Top.calls) in
  BB.budget x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e go norm run sec.Top.calls bound b.N.actions;
  split e dom go norm (RW.cost x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e residual) run sec.Top.calls bound
    e.C.pr (Top.lim b sec) a sec.Top.preprocess sec.Top.entry sec.Top.sodh sec.Top.xtr sec.Top.xpd sec.Top.hash sec.Top.endpoint_hash sec.Top.early sec.Top.outputs
    (collision_term b.N.actions sec.Top.calls)
#pop-options

module SR = Atlas.KeySchedule.ActiveAppShareRounds
module SC = Atlas.KeySchedule.ActiveAppShareCount
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Alias = Atlas.KeySchedule.ActiveAliases

// The excluded mass of the tested index: an authentication failure, or a
// client share that collides with an earlier one (`ActiveAppShareCount`).
let excluded (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 0}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (b:N.limits) (a:N.strategy) (j:nat) :
  Lemma (D.probability (T.experiment b (S.endpoint x ()) a)
      (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) j) <=.
    N.auth_probability b (S.endpoint x ()) a +. SC.ceiling b.N.actions 0) =
  let f = x.S.tools in let v = x.S.spec in let bs = x.S.aliases in
  let k = EP.kernel x.S.keys bs f fuel x.S.tail () in
  Startup.initial x.S.pub (Alias.directory bs) fuel time (EP.rest x.S.keys bs f x.S.tail) f.EP.policy f.EP.x f.EP.p256 ();
  Init.provision fuel time x.S.pub k v;
  Server.initialized fuel time x.S.pub k v; Server.projection x.S.keys bs f fuel v x.S.tail ();
  SR.guarded x.S.keys bs f fuel x.S.tail () v b a j;
  SC.initial f.EP.x b v (Server.domain v) k a

private let same_probability (#a:Type0) (d1 d2:D.dist a) (ev1 ev2:a -> Tot bool) :
  Lemma (requires d1 == d2 /\ ev1 == ev2) (ensures D.probability d1 ev1 == D.probability d2 ev2) = ()

#push-options "--z3rlimit 50"
private let at_setup (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (adv:N.adversary)
  (b:N.limits) (k:N.kernel E.local) (st:N.strategy) (j:nat) (bnd:real) :
  Lemma (requires e.C.kernel == k /\ e.C.limits == b /\ e.C.strategy == st /\ e.C.index == j /\
      D.probability (T.experiment b k st) (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) j) <=. bnd)
    (ensures remainder e dom go norm cost run adv <=. bnd) =
  BW.remainder_bound e dom go norm cost run adv;
  assert (remainder e dom go norm cost run adv == D.expect (W.walk (BW.model e dom go norm cost run) e.C.limits.N.actions (BW.initial e dom))
    (Test.remainder (Policy.policy E.project) adv e.C.index CW.view)) by (FStar.Tactics.V2.norm [delta_only [`%remainder]]; FStar.Tactics.V2.trefl ());
  same_probability (T.experiment e.C.limits e.C.kernel e.C.strategy) (T.experiment b k st)
    (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) e.C.index)
    (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) j)
#pop-options

#push-options "--z3rlimit 100"
let remainder_ceiling (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 0}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  Lemma (local_remainder () x s sec b a j <=. N.auth_probability b (S.endpoint x ()) a.N.act +. SC.ceiling b.N.actions 0) =
  let e = Top.setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in
  Top.profiled () x s;
  let dom = RW.replay x.S.keys x.S.aliases f fuel x.S.tail sh () e in let rest = TD.fallback x.S.keys x.S.aliases f fuel sh e in
  let residual = TD.residual x.S.keys x.S.aliases f fuel x.S.tail sh () e in
  let expand = sec.Top.rt.RS.expand in
  excluded () x b a.N.act j;
  at_setup e dom (RW.controller x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest)
    (RW.normalized x.S.keys x.S.aliases f fuel sec.Top.rt expand TB.limit e rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e))
    (RW.cost x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e residual)
    (RW.turns x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit rest (TD.fallback_normal x.S.keys x.S.aliases f fuel sh e) residual
      (TD.other x.S.keys x.S.aliases f fuel x.S.tail sh () sec.Top.rt e expand TB.limit)) a
    b (S.endpoint x ()) a.N.act j (N.auth_probability b (S.endpoint x ()) a.N.act +. SC.ceiling b.N.actions 0)
#pop-options
