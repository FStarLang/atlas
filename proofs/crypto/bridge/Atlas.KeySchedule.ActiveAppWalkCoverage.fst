module Atlas.KeySchedule.ActiveAppWalkCoverage

// Coverage of the replay walk, split by role. Every enabled turn drives a
// live cell. Live client cells are covered unconditionally (under the PKI
// premise): a fresh client is served by the startup route, a registered
// one by an exact client dispatcher (ActiveAppClientCovered). What remains
// of `BB.coverage` is the server half, `server_covered`.

open FStar.Real
module BB = Atlas.KeySchedule.ActiveAppBudgetBound
module Covered = Atlas.KeySchedule.ActiveAppClientCovered
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TC = Atlas.KeySchedule.ActiveAppTurnCoverage
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module Cov = Atlas.KeySchedule.ActiveAppClientCoverage
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Q = Atlas.KeySchedule.ActiveAppQuiet
module R = Atlas.KeySchedule.ActiveAppOriginRouting
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module Tr = Atlas.KeySchedule.Transcript
module Tracks = Atlas.KeySchedule.ActiveAppClientTracks
module Live = Atlas.KeySchedule.ActiveAppClientLive
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

let side_at (st:T.state Ep.local) (id:N.sid) : option N.role =
  match st.T.world.N.at id with Some c -> Some c.N.side | None -> None

// The remaining coverage obligation: enabled drives of live server cells.
let server_covered (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:BB.tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools)
  (e:BB.instantiated pub keys bs f clock tail profile) : prop =
  forall (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (id offered cap:nat).
    (CW.enabled e (F.control e z) (N.Drive id offered cap) /\ side_at (fst (fst z)) id == Some N.Server) ==>
    TC.covered keys bs f clock sh rt e (F.control e z) (N.Drive id offered cap)

// An enabled action is a drive of a live cell.
let enabled_live (e:C.setup) (z:F.aligned e) (a:N.action) :
  Lemma (requires CW.enabled e (F.control e z) a)
    (ensures (match a with | N.Drive id _ _ ->
      (match (fst (fst z)).T.world.N.at id with Some c -> c.N.live | None -> False) | _ -> False)) =
  let st = fst (fst z) in
  assert ((F.control e z).F.base == C.observed e.C.index st);
  assert (Q.synchronized e.C.limits st);
  assert (Q.tracks (Q.replay e.C.limits st.T.world.N.public_log) st.T.world)

#push-options "--z3rlimit 40"
let client_turn (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t{SZ.v clock > 0}) (tail:BB.tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools)
  (e:BB.instantiated pub keys bs f clock tail profile{Tr.agrees Bound.limit e.C.parse})
  (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (id offered cap:nat) :
  Lemma (requires (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
      CW.enabled e (F.control e z) (N.Drive id offered cap) /\ side_at (fst (fst z)) id == Some N.Client)
    (ensures TC.covered keys bs f clock sh rt e (F.control e z) (N.Drive id offered cap)) =
  let st = fst (fst z) in
  assert ((RW.replay keys bs f clock tail sh profile e).BW.ok st);
  assert (Tracks.ok f.End.profiles clock st /\ Live.live f.End.profiles clock st);
  enabled_live e z (N.Drive id offered cap);
  Covered.client rt f clock e z id offered cap;
  assert ((F.control e z).F.base == C.observed e.C.index st)
#pop-options

// BB.coverage, reduced to its server half.
let coverage (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:BB.tail_kernel)
  (sh:Tl.shape) (profile:unit{TC.profiled #pub #time #count f sh tail}) (rt:RS.tools)
  (e:BB.instantiated pub keys bs f clock tail profile) :
  Lemma (requires SZ.v clock > 0 /\ Tr.agrees Bound.limit e.C.parse /\
      (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
      server_covered keys bs f clock tail sh profile rt e)
    (ensures BB.coverage keys bs f clock tail sh profile rt e) =
  let one (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (a:N.action) :
    Lemma (CW.enabled e (F.control e z) a ==> TC.covered keys bs f clock sh rt e (F.control e z) a) =
    introduce CW.enabled e (F.control e z) a ==> TC.covered keys bs f clock sh rt e (F.control e z) a
    with (
      enabled_live e z a;
      let N.Drive id offered cap = a in
      let Some c = (fst (fst z)).T.world.N.at id in
      assert (side_at (fst (fst z)) id == Some c.N.side);
      if c.N.side = N.Client then client_turn keys bs f clock tail sh profile rt e z id offered cap) in
  FStar.Classical.forall_intro_2 one
