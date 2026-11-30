module Atlas.KeySchedule.ActiveAppTurnCoverage

// The per-turn cost of the replay walk on a covered turn. A drive is covered
// when an exact dispatcher serves it: a client dispatcher (`chosen`), a
// server route (startup, ingress, refresh, refusal), a writer stage
// (`handled`), or a server tail step (`TD.select`). On such turns, under
// the PKI premise and the curve fact `scalar_blind`, the walk is charged
// only the share-collision terms of fresh draws (BDEFKK's UNQdh-style
// aborts), each at most 64*2^-256 per protected share (X25519Preimage).

open FStar.Real
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module Total = Atlas.KeySchedule.ActiveAppReplyTotal
module R = Atlas.KeySchedule.ActiveAppOriginRouting
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module MT = Atlas.KeySchedule.ActiveAppClientMissTurn
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module Cov = Atlas.KeySchedule.ActiveAppClientCoverage
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module Guard = Atlas.KeySchedule.X25519CurveGuard
module X = Atlas.KeySchedule.X25519
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module Pre = Atlas.KeySchedule.X25519Preimage
module Risk = Atlas.KeySchedule.ActiveSharedRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module CB = Atlas.KeySchedule.ActiveAppChargeBounds
module TR = Atlas.KeySchedule.ActiveAppTurnRisk
module DB = TLS.Components
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

unfold let profiled (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (f:End.parameters pub time Bound.limit)
  (sh:Tl.shape) (tail:N.kernel Ep.local) =
  not TLS13.KEX.client_offers_hybrid /\ X.realizes f.End.x /\
  Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.End.p256 /\
  Atlas.KeySchedule.ClientCertificate.wire_bound <= f.End.leaf_bound /\ RL.host_bound <= f.End.names /\
  None? f.End.read_budget /\ Tl.served f sh tail

let covered (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (sh:Tl.shape)
  (rt:RS.tools) (e:C.setup) (pc:F.state) (a:N.action) : bool =
  Some? (RW.chosen rt f clock e.C.parse e.C.kernel.N.credentials e.C.index pc a) ||
  not (R.Remaining? (RW.route keys bs f clock e.C.index pc a)) ||
  RW.handled keys bs f clock pc a ||
  Some? (TD.select pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e.C.index pc a)

let gate (c:bool) (v:real) : real = if c then 0.0R else v

// The charge left on a turn: nothing for client dispatchers, the route's
// fresh-draw charge otherwise.
let collision (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t)
  (rt:RS.tools) (e:C.setup) (z:F.aligned e) (a:N.action) : real =
  let pc = F.control e z in
  gate (Some? (RW.chosen rt f clock e.C.parse e.C.kernel.N.credentials e.C.index pc a))
    (R.charge f.End.x f.End.policy pc (snd (fst z)) (C.shares e (fst z)) (RW.route keys bs f clock e.C.index pc a) 0.0R)

#push-options "--z3rlimit 100"
let covered_cost (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape) (profile:unit{profiled #pub #time #count f sh tail})
  (rt:RS.tools) (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub /\ e.C.dh == f.End.x /\
    Atlas.KeySchedule.Primitives.agrees Bound.limit e.C.pr})
  (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (a:N.action) :
  Lemma (requires Guard.scalar_blind /\ (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
      covered keys bs f clock sh rt e (F.control e z) a)
    (ensures RW.cost keys bs f clock tail sh profile rt e (TD.residual keys bs f clock tail sh profile e) z a ==
      collision keys bs f clock rt e z a) =
  let pc = F.control e z in
  if Some? (RW.chosen rt f clock e.C.parse e.C.kernel.N.credentials e.C.index pc a) then (
    if Some? (MT.select rt f clock e.C.parse e.C.kernel.N.credentials e.C.index pc a) then
      Total.miss_free keys bs f clock tail sh profile rt e z a
    else RW.blind_cost keys bs f clock tail sh profile rt e (TD.residual keys bs f clock tail sh profile e) z a)
  else ()
#pop-options

// Under `scalar_blind` the public probe never disagrees with a fresh scalar.
let blind_probe (f:X.functions{X.realizes f}) (peer:Cr.x25519_public) (d:Risk.draw) :
  Lemma (requires Guard.scalar_blind) (ensures not (Flight.probe_mismatch f peer d)) =
  match d with | None -> () | Some v ->
    Guard.blind_check f (Flight.exponent v) peer;
    Guard.blind_check f (B.zeros 32) peer

private let rec impossible (#a:Type0) (event:a -> Tot bool) (d:D.dist a) :
  Lemma (requires forall x. not (event x)) (ensures D.probability d event == 0.0R) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> impossible event l; impossible event r

let per_share : real = 64.0R *. SSProve.Word.point_mass 256

// The protected shares a fresh draw is charged against.
let exposure (#e:C.setup) (z:C.joint e) : nat =
  L.length (Prior.prior (snd z)) + L.length (C.shares e z)

let protected_charge (f:X.functions{X.realizes f}) (xs:list nat) (db:DB.state) :
  Lemma (Prior.charge #Cr.x25519_private (Atlas.KeySchedule.Entropy.sample 32) (Prior.public f) (L.append (Prior.prior db) xs)
    <=. of_int (L.length (Prior.prior db) + L.length xs) *. per_share) =
  L.append_length (Prior.prior db) xs;
  Pre.charge f (L.append (Prior.prior db) xs)

let route_bound (f:X.functions{X.realizes f}) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (pc:F.state)
  (db:DB.state) (xs:list nat) (r:R.route) :
  Lemma (requires Guard.scalar_blind)
    (ensures 0.0R <=. R.charge f policy pc db xs r 0.0R /\
      R.charge f policy pc db xs r 0.0R <=. of_int (L.length (Prior.prior db) + L.length xs) *. per_share) =
  SSProve.Word.point_mass_bounds 256;
  match r with
  | R.Startup ->
    protected_charge f xs db;
    CB.charge_nonneg #Cr.x25519_private (Atlas.KeySchedule.Entropy.sample 32) (Prior.public f) (TR.protected xs db)
  | R.Refresh p ->
    assert (R.charge f policy pc db xs r 0.0R == Atlas.KeySchedule.ActiveAppOriginDispatch.refresh_charge f policy pc db xs p) by (
      FStar.Tactics.grewrite (quote r) (quote (R.Refresh p));
      FStar.Tactics.norm [delta_only [`%R.charge];iota;zeta];
      FStar.Tactics.trefl ());
    protected_charge f xs db;
    let d = Atlas.KeySchedule.RandomTrace.ideal_source policy (Atlas.KeySchedule.ActiveClientStart.representative pc.F.base.C.rng) 128 in
    FStar.Classical.forall_intro (FStar.Classical.move_requires (blind_probe f p.Atlas.KeySchedule.ActiveAppFlightPlan.pk));
    impossible #Risk.draw (Flight.probe_mismatch f p.Atlas.KeySchedule.ActiveAppFlightPlan.pk) d;
    CB.charge_nonneg #Cr.x25519_private (Atlas.KeySchedule.Entropy.sample 32) (Prior.public f) (Risk.guard db xs)
  | _ -> ()

let collision_bound (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{X.realizes f.End.x}) (clock:SZ.t)
  (rt:RS.tools) (e:C.setup) (z:F.aligned e) (a:N.action) :
  Lemma (requires Guard.scalar_blind)
    (ensures 0.0R <=. collision keys bs f clock rt e z a /\
      collision keys bs f clock rt e z a <=. of_int (exposure (fst z)) *. per_share) =
  let pc = F.control e z in
  SSProve.Word.point_mass_bounds 256;
  route_bound f.End.x f.End.policy pc (snd (fst z)) (C.shares e (fst z)) (RW.route keys bs f clock e.C.index pc a)
