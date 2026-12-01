module Atlas.KeySchedule.ActiveAppApartCoverage

// Coverage of the apart-intercepting walk (`ActiveAppApartBudget.coverage`),
// split by role. Client drives are covered unconditionally under the PKI
// premise (`ActiveAppWalkCoverage.client_turn`); intercepted P-256/hybrid
// server drives need no coverage. What remains is `server_covered`: live,
// non-intercepted (X25519 or pre-ClientHello) server drives.

open FStar.Real
module AB = Atlas.KeySchedule.ActiveAppApartBudget
module RA = Atlas.KeySchedule.ActiveAppReplayApart
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module WC = Atlas.KeySchedule.ActiveAppWalkCoverage
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TC = Atlas.KeySchedule.ActiveAppTurnCoverage
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module Cov = Atlas.KeySchedule.ActiveAppClientCoverage
module RS = Atlas.KeySchedule.ActiveAppReadSim
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

// The remaining coverage obligation: enabled, non-intercepted drives of
// live server cells.
let server_covered (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) : prop =
  forall (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (id offered cap:nat).
    (CW.enabled e (F.control e (fst x)) (N.Drive id offered cap) /\ WC.side_at (fst (fst (fst x))) id == Some N.Server /\
     None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) (N.Drive id offered cap))) ==>
    TC.covered keys bs f clock sh rt e (F.control e (fst x)) (N.Drive id offered cap)

private let server_turn (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (id offered cap:nat) :
  Lemma (requires server_covered keys bs f clock tail sh profile rt v e /\      CW.enabled e (F.control e (fst x)) (N.Drive id offered cap) /\ WC.side_at (fst (fst (fst x))) id == Some N.Server /\      None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) (N.Drive id offered cap)))
    (ensures TC.covered keys bs f clock sh rt e (F.control e (fst x)) (N.Drive id offered cap)) = ()

let coverage (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) :
  Lemma (requires SZ.v clock > 0 /\ (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
      server_covered keys bs f clock tail sh profile rt v e)
    (ensures AB.coverage keys bs f clock tail sh profile rt v e) =
  let one (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (a:N.action) :
    Lemma ((CW.enabled e (F.control e (fst x)) a /\ None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) a)) ==>
      TC.covered keys bs f clock sh rt e (F.control e (fst x)) a) =
    introduce (CW.enabled e (F.control e (fst x)) a /\ None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) a)) ==>
      TC.covered keys bs f clock sh rt e (F.control e (fst x)) a
    with (
      let z : BW.state e (RW.replay keys bs f clock tail sh profile e) = fst x in
      WC.enabled_live e z a;
      let N.Drive id offered cap = a in
      let Some c = (fst (fst z)).T.world.N.at id in
      assert (WC.side_at (fst (fst z)) id == Some c.N.side);
      if c.N.side = N.Client then WC.client_turn keys bs f clock tail sh profile rt e z id offered cap
      else server_turn keys bs f clock tail sh profile rt v e x id offered cap) in
  FStar.Classical.forall_intro_2 one

// The premises of `ActiveAppApartBudget.budget`, from the server half.
let premises (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) :
  Lemma (requires SZ.v clock > 0 /\ Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
      (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\ server_covered keys bs f clock tail sh profile rt v e)
    (ensures AB.premises keys bs f clock tail sh profile rt v e) =
  coverage keys bs f clock tail sh profile rt v e
