module Atlas.KeySchedule.ActiveAppBoundedSecrecy

// The per-index secrecy charge of `ActiveAppTopSecrecy`, with the walk's
// budget replaced by its explicit collision bound (`ActiveAppApartBudget`):
// under coverage of every non-intercepted drive, the charge is the DR/RH/ER reduction cost plus twice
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
module RA = Atlas.KeySchedule.ActiveAppReplayApart
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module AB = Atlas.KeySchedule.ActiveAppApartBudget

let collision_term (fuel calls:nat) : real = of_int fuel *. TC.per_share *. (of_int (16 * calls + 1) *. of_int fuel)

let reduction_cost (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (ap:AW.apart e dom)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.C.limits.N.actions*calls+(2+2*e.C.limits.N.actions)) <= limit})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : real =
  Core.cost (AW.reduction e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs)

let remainder (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (ap:AW.apart e dom) (adv:N.adversary) : real =
  D.expect (W.walk (AW.model e dom go norm cost run ap) e.C.limits.N.actions (AW.initial e dom))
    (Test.remainder (Policy.policy E.project) e.C.limits.N.actions adv e.C.index AW.view)

let split (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (ap:AW.apart e dom)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.C.limits.N.actions*calls+(2+2*e.C.limits.N.actions)) <= limit})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) (bnd:real) :
  Lemma (requires AB.walk_budget e dom go norm cost run ap e.C.limits.N.actions <=. bnd)
    (ensures Top.loss e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs <=.
      reduction_cost e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs +.
      2.0R *. (bnd +. remainder e dom go norm cost run ap adv)) =
  assert (Top.loss e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs ==
      reduction_cost e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs +.
      2.0R *. (W.budget (AW.model e dom go norm cost run ap) (AW.risk e dom ap cost) e.C.limits.N.actions (AW.initial e dom) +.
        remainder e dom go norm cost run ap adv))
    by (FStar.Tactics.V2.norm [delta_only [`%Top.loss; `%reduction_cost; `%remainder; `%AB.walk_budget]; zeta]; FStar.Tactics.V2.trefl ())

// The coverage, PKI and curve premises at the instantiated setup.
let local_premises (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) : prop =
  Top.profiled () x s;
  AB.premises x.S.keys x.S.aliases x.S.tools fuel x.S.tail (Top.shape s) () sec.Top.rt x.S.spec (Top.apart_setup () x sec b a j)

let local_reduction (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) : GTot real =
  let e = Top.apart_setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in let v = x.S.spec in
  Top.profiled () x s;
  let ks = x.S.keys in let bs = x.S.aliases in let rt = sec.Top.rt in let expand = rt.RS.expand in
  reduction_cost e (RA.domain ks bs f fuel x.S.tail sh () v e) (RA.controller ks bs f fuel sh rt expand TB.limit e)
    (RA.normalized ks bs f fuel sh rt expand TB.limit e) (RA.cost ks bs f fuel x.S.tail sh () rt v e)
    (RA.turns ks bs f fuel x.S.tail sh () rt v e expand TB.limit) (RA.apart ks bs f fuel x.S.tail sh () v e)
    sec.Top.calls (RA.budget ks bs f fuel sh rt expand TB.limit e sec.Top.calls)
    e.C.pr (Top.lim b sec) a sec.Top.preprocess sec.Top.entry sec.Top.sodh sec.Top.xtr sec.Top.xpd sec.Top.hash sec.Top.endpoint_hash sec.Top.early sec.Top.outputs

let local_remainder (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) : GTot real =
  let e = Top.apart_setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in let v = x.S.spec in
  Top.profiled () x s;
  let ks = x.S.keys in let bs = x.S.aliases in let rt = sec.Top.rt in let expand = rt.RS.expand in
  remainder e (RA.domain ks bs f fuel x.S.tail sh () v e) (RA.controller ks bs f fuel sh rt expand TB.limit e)
    (RA.normalized ks bs f fuel sh rt expand TB.limit e) (RA.cost ks bs f fuel x.S.tail sh () rt v e)
    (RA.turns ks bs f fuel x.S.tail sh () rt v e expand TB.limit) (RA.apart ks bs f fuel x.S.tail sh () v e) a

#push-options "--z3rlimit 100"
let local (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  Lemma (requires local_premises () x s sec b a j)
    (ensures Top.local_charge () x s sec b a j <=.
      local_reduction () x s sec b a j +. 2.0R *. (collision_term b.N.actions sec.Top.calls +. local_remainder () x s sec b a j)) =
  let e = Top.apart_setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in let v = x.S.spec in
  Top.profiled () x s;
  let ks = x.S.keys in let bs = x.S.aliases in let rt = sec.Top.rt in let expand = rt.RS.expand in
  let dom = RA.domain ks bs f fuel x.S.tail sh () v e in
  let go = RA.controller ks bs f fuel sh rt expand TB.limit e in
  let norm = RA.normalized ks bs f fuel sh rt expand TB.limit e in
  let cost = RA.cost ks bs f fuel x.S.tail sh () rt v e in
  let run = RA.turns ks bs f fuel x.S.tail sh () rt v e expand TB.limit in
  let ap = RA.apart ks bs f fuel x.S.tail sh () v e in
  let bound = RA.budget ks bs f fuel sh rt expand TB.limit e sec.Top.calls in
  AB.budget ks bs f fuel x.S.tail sh () rt v e expand TB.limit sec.Top.calls b.N.actions;
  split e dom go norm cost run ap sec.Top.calls bound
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
      (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) b.N.actions j) <=.
    N.auth_probability b (S.endpoint x ()) a +. SC.ceiling b.N.actions 0) =
  let f = x.S.tools in let v = x.S.spec in let bs = x.S.aliases in
  let k = EP.kernel x.S.keys bs f fuel x.S.tail () in
  Startup.initial x.S.pub (Alias.directory bs) fuel time (EP.rest x.S.keys bs f x.S.tail) f.EP.policy f.EP.x f.EP.p256 ();
  Init.provision fuel time x.S.pub k v;
  Server.initialized fuel time x.S.pub k v; Server.projection x.S.keys bs f fuel v x.S.tail ();
  SR.guarded x.S.keys bs f fuel x.S.tail () v b a b.N.actions j;
  SC.initial f.EP.x b v (Server.domain v) k a

private let same_probability (#a:Type0) (d1 d2:D.dist a) (ev1 ev2:a -> Tot bool) :
  Lemma (requires d1 == d2 /\ ev1 == ev2) (ensures D.probability d1 ev1 == D.probability d2 ev2) = ()

#push-options "--z3rlimit 50"
private let at_setup (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (ap:AW.apart e dom) (adv:N.adversary)
  (b:N.limits) (k:N.kernel E.local) (st:N.strategy) (j:nat) (bnd:real) :
  Lemma (requires e.C.kernel == k /\ e.C.limits == b /\ e.C.strategy == st /\ e.C.index == j /\
      D.probability (T.experiment b k st) (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) b.N.actions j) <=. bnd)
    (ensures remainder e dom go norm cost run ap adv <=. bnd) =
  AW.remainder_bound e dom go norm cost run ap adv;
  assert (remainder e dom go norm cost run ap adv == D.expect (W.walk (AW.model e dom go norm cost run ap) e.C.limits.N.actions (AW.initial e dom))
    (Test.remainder (Policy.policy E.project) e.C.limits.N.actions adv e.C.index AW.view)) by (FStar.Tactics.V2.norm [delta_only [`%remainder]]; FStar.Tactics.V2.trefl ());
  same_probability (T.experiment e.C.limits e.C.kernel e.C.strategy) (T.experiment b k st)
    (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) e.C.limits.N.actions e.C.index)
    (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy E.project) b.N.actions j)
#pop-options

#push-options "--z3rlimit 100"
let remainder_ceiling (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 0}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  Lemma (local_remainder () x s sec b a j <=. N.auth_probability b (S.endpoint x ()) a.N.act +. SC.ceiling b.N.actions 0) =
  let e = Top.apart_setup () x sec b a j in let sh = Top.shape s in let f = x.S.tools in let v = x.S.spec in
  Top.profiled () x s;
  let ks = x.S.keys in let bs = x.S.aliases in let rt = sec.Top.rt in let expand = rt.RS.expand in
  excluded () x b a.N.act j;
  at_setup e (RA.domain ks bs f fuel x.S.tail sh () v e) (RA.controller ks bs f fuel sh rt expand TB.limit e)
    (RA.normalized ks bs f fuel sh rt expand TB.limit e) (RA.cost ks bs f fuel x.S.tail sh () rt v e)
    (RA.turns ks bs f fuel x.S.tail sh () rt v e expand TB.limit) (RA.apart ks bs f fuel x.S.tail sh () v e) a
    b (S.endpoint x ()) a.N.act j (N.auth_probability b (S.endpoint x ()) a.N.act +. SC.ceiling b.N.actions 0)
#pop-options
