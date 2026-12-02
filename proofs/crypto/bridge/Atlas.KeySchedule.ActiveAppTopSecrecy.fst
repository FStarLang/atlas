module Atlas.KeySchedule.ActiveAppTopSecrecy

// The sampled App0 key-secrecy bound for the classical deployment: the
// per-setup secrecy theorem of the apart-intercepting replay walk
// (`ActiveAppReplayApart.tailored`, which charges adversary-induced
// P-256/hybrid honest-server drives 0) is
// instantiated at every checked configuration, coin and acceptance index,
// averaged over the deployment and coin laws, and combined with the
// authentication bound into `N.meets_budget`. No secrecy hypothesis beyond
// the DR/RH/ER primitive assumptions at the scheduled program remains.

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

// The ideal-Core reduction parameters: the primitive tables and their
// agreement with the specification, the read-simulator tools, the per-tick
// query budget, and the DR/RH/ER cost terms named by the assumptions.
noeq type secrecy = {
  pr:p:TLS.Crypto.primitives{Prim.agrees TB.limit p};
  parse:t:TLS.Check.transcript{Transcript.agrees TB.limit t};
  rt:RS.tools;
  calls:c:nat{c >= 11};
  preprocess:TLS.DPatternReduction.stage -> Tot real;
  entry:real; sodh:real; xtr:real; xpd:real; hash:real; endpoint_hash:real; early:real; outputs:real
}

// The deployment facts the secrecy walk reads: the server-Finished ingress
// tail of the authentication theorem, the leaf and host-name bounds, and an
// unbounded read budget. All but `host_bound` are part of `HB.configured`.
let ready (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings) : prop =
  let f = x.S.tools in x.S.tail == Read.kernel f.protected.installs s.HB.decoder f.mac s.HB.width s.HB.other s.HB.rest /\
  Cert.wire_bound <= f.leaf_bound /\ RL.host_bound <= f.names /\ None? f.read_budget

let configured_ready (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings) (q:Sec.parameters) :
  Lemma (requires HB.configured x s q /\ RL.host_bound <= x.S.tools.names) (ensures ready () x s) = ()

let shape (s:HB.settings) : Tl.shape =
  {Tl.decoder=s.HB.decoder; Tl.width=s.HB.width; Tl.other=s.HB.other; Tl.rest=s.HB.rest}

let profiled (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{ready () x s}) :
  Lemma (TD.profiled x.S.tools (shape s) x.S.tail) = ()

// The controller setup for configuration `x`, adversary `a` and index `j`.
let setup (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (sec:secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  GTot (e:C.setup{e.C.kernel == S.endpoint x () /\ e.C.pub == x.S.pub /\ e.C.dh == x.S.tools.x /\ e.C.pr == sec.pr /\
    e.C.parse == sec.parse /\ e.C.limits == b /\ e.C.index == j /\ e.C.strategy == a.N.act}) =
  {C.limits=b; C.pub=x.S.pub; C.kernel=S.endpoint x (); C.decode=Client.concrete (Q.largest x.S.pub.N.certificates);
   C.index=j; C.pr=sec.pr; C.parse=sec.parse; C.dh=x.S.tools.x; C.strategy=a.N.act}

let lim (b:N.limits) (sec:secrecy) : n:nat{2*(b.N.actions*sec.calls+(2+2*b.N.actions)) <= n} = 2*(b.N.actions*sec.calls+(2+2*b.N.actions))

module RA = Atlas.KeySchedule.ActiveAppReplayApart
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module SS = Atlas.KeySchedule.ActiveAppServerSourced
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Alias = Atlas.KeySchedule.ActiveAliases

// The server-source facts of a checked configuration: its specification
// kernel `x.spec` is the projection of the endpoint, installs signing
// sources, and the endpoint's honest servers implement it.
let facts (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) : Lemma (SS.facts x.S.spec (S.endpoint x ())) =
  let f = x.S.tools in let v = x.S.spec in let bs = x.S.aliases in
  let k = EP.kernel x.S.keys bs f fuel x.S.tail () in
  assert (Atlas.KeySchedule.ActiveCredentialScheduler.initializes k (Init.init fuel time x.S.pub));
  Init.provision fuel time x.S.pub k v;
  Server.initialized fuel time x.S.pub k v; Server.projection x.S.keys bs f fuel v x.S.tail ()

// The controller setup with its apart-walk facts.
let apart_setup (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (sec:secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  GTot (RA.setup x.S.keys x.S.aliases x.S.tools fuel x.S.tail x.S.spec) =
  facts () x; setup () x sec b a j

// The charge of `AW.secure`, named.
let loss (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e go)
  (cost:BW.costs e dom) (run:BW.turns e dom go cost) (ap:AW.apart e dom)
  (calls:nat) (bound:(s:Atlas.KeySchedule.ActiveAppFlightCache.state -> a:N.action -> Lemma (SSProve.QueryBound.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.C.limits.N.actions*calls+(2+2*e.C.limits.N.actions)) <= limit})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : real =
  let red = AW.reduction e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs in
  let m = AW.model e dom go norm cost run ap in let track = Policy.policy E.project in
  let fuel = e.C.limits.N.actions in let z = AW.initial e dom in
  Core.cost red +. 2.0R *. (W.budget m (AW.risk e dom ap cost) fuel z +.
    D.expect (W.walk m fuel z) (Test.remainder track fuel adv e.C.index AW.view))

// The per-(configuration, coin, index) secrecy charge: the apart walk's
// loss at the instantiated setup.
let local_charge (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{ready () x s}) (sec:secrecy) (b:N.limits) (a:N.adversary) (j:nat) : GTot real =
  let e = apart_setup () x sec b a j in let sh = shape s in let f = x.S.tools in let v = x.S.spec in
  profiled () x s;
  let ks = x.S.keys in let bs = x.S.aliases in let expand = sec.rt.RS.expand in
  loss e (RA.domain ks bs f fuel x.S.tail sh () v e) (RA.controller ks bs f fuel sh sec.rt expand TB.limit e)
    (RA.normalized ks bs f fuel sh sec.rt expand TB.limit e) (RA.cost ks bs f fuel x.S.tail sh () sec.rt v e)
    (RA.turns ks bs f fuel x.S.tail sh () sec.rt v e expand TB.limit) (RA.apart ks bs f fuel x.S.tail sh () v e)
    sec.calls (RA.budget ks bs f fuel sh sec.rt expand TB.limit e sec.calls)
    e.C.pr (lim b sec) a sec.preprocess sec.entry sec.sodh sec.xtr sec.xpd sec.hash sec.endpoint_hash sec.early sec.outputs

// The DR/RH/ER assumptions at the scheduled program of that walk.
let local_primitive (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{ready () x s}) (sec:secrecy) (b:N.limits) (a:N.adversary) (j:nat) : prop =
  let e = apart_setup () x sec b a j in let sh = shape s in let f = x.S.tools in let v = x.S.spec in
  profiled () x s;
  let ks = x.S.keys in let bs = x.S.aliases in let expand = sec.rt.RS.expand in
  BW.primitive (AW.reduction e (RA.domain ks bs f fuel x.S.tail sh () v e) (RA.controller ks bs f fuel sh sec.rt expand TB.limit e)
    (RA.normalized ks bs f fuel sh sec.rt expand TB.limit e) (RA.cost ks bs f fuel x.S.tail sh () sec.rt v e)
    (RA.turns ks bs f fuel x.S.tail sh () sec.rt v e expand TB.limit) (RA.apart ks bs f fuel x.S.tail sh () v e)
    sec.calls (RA.budget ks bs f fuel sh sec.rt expand TB.limit e sec.calls)
    e.C.pr (lim b sec) a sec.preprocess sec.entry sec.sodh sec.xtr sec.xpd sec.hash sec.endpoint_hash sec.early sec.outputs)

let local (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{ready () x s}) (sec:secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  Lemma (requires local_primitive () x s sec b a j)
    (ensures (let d = T.experiment b (S.endpoint x ()) a.N.act in
      Game.gap_le (Index.part d a false j) (Index.part d a true j) (local_charge () x s sec b a j))) =
  let e = apart_setup () x sec b a j in let sh = shape s in let f = x.S.tools in
  profiled () x s;
  RA.tailored x.S.keys x.S.aliases f fuel x.S.tail sh () sec.rt x.S.spec e sec.rt.RS.expand TB.limit sec.calls (lim b sec) a
    sec.preprocess sec.entry sec.sodh sec.xtr sec.xpd sec.hash sec.endpoint_hash sec.early sec.outputs

// Ghost averaging of pointwise gaps.
private let rec mix (#a:Type0) (d:D.dist a) (l r:a -> Tot real) (e:a -> GTot real) :
  Lemma (requires D.supported d (fun x -> Game.gap_le (l x) (r x) (e x)))
    (ensures Game.gap_le (D.expect d l) (D.expect d r) (G.expect d e)) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice u v | D.Weighted _ u v -> mix u l r e; mix v l r e

let rec sum (f:nat -> GTot real) (n:nat) : GTot real (decreases n) =
  if n = 0 then 0.0R else sum f (n-1) +. f (n-1)

private let rec add (p q:nat -> Tot real) (eps:nat -> GTot real) (n:nat) :
  Lemma (requires forall j. j < n ==> Game.gap_le (p j) (q j) (eps j))
    (ensures Game.gap_le (Index.sum p n) (Index.sum q n) (sum eps n)) (decreases n) =
  if n > 0 then (
    eliminate forall j. j < n ==> Game.gap_le (p j) (q j) (eps j) with (n-1);
    add p q eps (n-1))

let charge (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:secrecy) (b:N.limits) (#t:Type0)
  (f:N.public_setup -> t -> N.adversary) (x:S.checked p time fuel TB.limit ()) (rho:t) (j:nat) : GTot real =
  if FStar.IndefiniteDescription.strong_excluded_middle (ready () x (cfg x)) then local_charge () x (cfg x) sec b (f x.S.pub rho) j else 1.0R

// The averaged per-index secrecy charge.
let sampled_charge (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:secrecy) (b:N.limits)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat) : GTot real =
  G.expect d (fun x -> G.expect coins (fun rho -> charge () cfg sec b f x rho j))

let primitive (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:secrecy) (b:N.limits) (#t:Type0)
  (f:N.public_setup -> t -> N.adversary) (x:S.checked p time fuel TB.limit ()) : prop =
  ready () x (cfg x) /\ (forall rho j. j < b.N.actions ==> local_primitive () x (cfg x) sec b (f x.S.pub rho) j)

let per_index (#c:pos) (p:Pub.implementation E.local c) (time:SZ.t) (fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid}) 
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:secrecy) (b:N.limits)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat{j < b.N.actions}) :
  Lemma (requires D.supported d (primitive () cfg sec b f))
    (ensures Game.gap_le (Index.per_index b (S.setup () d) coins f false j) (Index.per_index b (S.setup () d) coins f true j)
      (sampled_charge () d cfg sec b coins f j)) =
  let score (bit:bool) (x:S.checked p time fuel TB.limit ()) = Index.score_at b coins f bit j (S.tls () x) in
  let point (x:S.checked p time fuel TB.limit ()) (bit:bool) (rho:t) =
    let a = f x.S.pub rho in Index.part (T.experiment b (S.endpoint x ()) a.N.act) a bit j in
  let outer (x:S.checked p time fuel TB.limit ()) : Lemma (primitive () cfg sec b f x ==>
    Game.gap_le (score false x) (score true x) (G.expect coins (fun rho -> charge () cfg sec b f x rho j))) =
    if FStar.IndefiniteDescription.strong_excluded_middle (primitive () cfg sec b f x) then (
      let inner (rho:t) : Lemma (Game.gap_le (point x false rho) (point x true rho) (charge () cfg sec b f x rho j)) =
        local () x (cfg x) sec b (f x.S.pub rho) j in
      FStar.Classical.forall_intro inner;
      D.supported_all coins (fun rho -> Game.gap_le (point x false rho) (point x true rho) (charge () cfg sec b f x rho j));
      mix coins (point x false) (point x true) (fun rho -> charge () cfg sec b f x rho j);
      let eq (bit:bool) : Lemma (score bit x == D.expect coins (point x bit)) =
        assert (Index.score_at b coins f bit j (S.tls () x) == D.expect coins (fun rho -> let a = f x.S.pub rho in
          Index.part (T.experiment b (S.endpoint x ()) a.N.act) a bit j)) by (
          FStar.Tactics.V2.norm [delta_only [`%Index.score_at; `%S.tls]; iota; zeta]; FStar.Tactics.V2.trefl ());
        D.expect_ext coins (point x bit) (fun rho -> let a = f x.S.pub rho in
          Index.part (T.experiment b (S.endpoint x ()) a.N.act) a bit j) in
      eq false; eq true) in
  FStar.Classical.forall_intro outer;
  D.supported_mono d (primitive () cfg sec b f) (fun x ->
    Game.gap_le (score false x) (score true x) (G.expect coins (fun rho -> charge () cfg sec b f x rho j)));
  mix d (score false) (score true) (fun x -> G.expect coins (fun rho -> charge () cfg sec b f x rho j));
  let side (bit:bool) : Lemma (Index.per_index b (S.setup () d) coins f bit j == D.expect d (score bit)) =
    Index.per_index_expect b (S.setup () d) coins f bit j;
    D.expect_map_as d (S.tls ()) (Index.score_at b coins f bit j) (score bit) in
  side false; side true

// The sampled App0 theorem: the authentication bound of
// `HB.indexed_application` plus the summed secrecy charges.
let application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:secrecy)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires D.supported d (fun x -> HB.configured x (cfg x) q /\ (forall rho. HB.reductions x () (cfg x) q b (f x.S.pub rho).N.act) /\
      primitive () cfg sec b f x))
    (ensures (let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.Sec.hash b (f x.S.pub rho) (Sec.cost q))) in
      N.meets_budget b (S.setup () d) coins f auth (auth +. sum (sampled_charge () d cfg sec b coins f) b.N.actions))) =
  let setup = S.setup () d in
  let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.Sec.hash b (f x.S.pub rho) (Sec.cost q))) in
  let eps = sampled_charge () d cfg sec b coins f in
  D.supported_mono d (fun x -> HB.configured x (cfg x) q /\ (forall rho. HB.reductions x () (cfg x) q b (f x.S.pub rho).N.act) /\
      primitive () cfg sec b f x) (fun x -> HB.configured x (cfg x) q /\ (forall rho. HB.reductions x () (cfg x) q b (f x.S.pub rho).N.act));
  D.supported_mono d (fun x -> HB.configured x (cfg x) q /\ (forall rho. HB.reductions x () (cfg x) q b (f x.S.pub rho).N.act) /\
      primitive () cfg sec b f x) (primitive () cfg sec b f);
  HB.sampled p time fuel () q b d cfg coins f;
  let one (j:nat) : Lemma (j < b.N.actions ==> Game.gap_le (Index.per_index b setup coins f false j)
    (Index.per_index b setup coins f true j) (eps j)) =
    if j < b.N.actions then per_index p time fuel () d cfg sec b coins f j in
  FStar.Classical.forall_intro one;
  Index.sampled b setup coins f false; Index.sampled b setup coins f true;
  add (Index.per_index b setup coins f false) (Index.per_index b setup coins f true) eps b.N.actions;
  D.expect_ext (N.experiments b setup coins f N.Authentication) (D.indicator Atlas.KeySchedule.ActiveFirstReport.yes) (D.indicator Filter.accepts);
  Nom.exact b setup coins f; Hop.budget b setup coins f auth (sum eps b.N.actions)
