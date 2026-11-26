module Atlas.KeySchedule.ActivePairContinuationDomain

module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Cut = Atlas.KeySchedule.ActiveGuardedPairCut
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module G = Atlas.KeySchedule.ActiveInitializedProjection
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveTraceProjection
module T = Atlas.KeySchedule.ActiveChronology
module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module J = Atlas.KeySchedule.ActivePairJournalCut
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module D = SSProve.Distribution

module Base = Atlas.KeySchedule.ActivePairClientDomain
let global = Base.global
let guarded = Base.guarded
let admissible = Base.admissible

// The choice of projection proof never enters the protocol or the adversary.
let ready (k:N.kernel E.local) (st:T.state E.local) =
  Peer.checked st /\ (not (global k) ==> G.holds C.domain E.project Check.spec st)

let from_history (k:N.kernel E.local{admissible k}) (st:T.state E.local{T.invariant k st}) :
  Lemma (ready k st) =
  Base.historical k;
  if not (global k) then G.from_history C.domain E.project Check.spec k st

let step (b:N.limits) (k:N.kernel E.local{admissible k}) (st:T.state E.local{ready k st}) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (ready k)) =
  let d = T.step b k st act in
  if global k then (
    Cont.step E.project Client.contract b k st act; Cont.step E.project Lock.consistent b k st act;
    D.supported_conj d (Cont.holds E.project Client.contract) (Cont.holds E.project Lock.consistent);
    D.supported_mono d (fun u -> Cont.holds E.project Client.contract u /\ Cont.holds E.project Lock.consistent u) (ready k))
  else (
    let inv = G.holds C.domain E.project Check.spec in
    G.step C.domain E.project Check.spec b k st act;
    let one u : Lemma (inv u ==> ready k u) = if inv u then Cut.checked C.domain u in
    FStar.Classical.forall_intro one; D.supported_mono d inv (ready k))

let journal (mask:N.sid -> bool) (b:N.limits) (k:N.kernel E.local{admissible k}) (a:N.strategy)
  (fuel:nat) (st:T.state E.local{ready k st}) (z:J.boundary E.local) :
  Lemma (requires Atlas.KeySchedule.ActiveCut.branch (J.until mask b k a fuel st) z)
    (ensures ready k (Later.at_cut z)) =
  if global k then Later.checked_at mask b k a fuel st z
  else (
    Later.guarded_at C.domain E.project Check.spec mask b k a fuel st z;
    Cut.checked C.domain (Later.at_cut z))

let future (b:N.limits) (k:N.kernel E.local{admissible k}) (a:N.strategy) (fuel:nat) (st:T.state E.local{ready k st}) :
  Lemma (D.supported (T.run b k a fuel st) (Peer.extends_checked st)) =
  if global k then Peer.future b k a fuel st else Cut.future C.domain k b a fuel st

let forced (b:N.limits) (k:N.kernel E.local{admissible k}) (a:N.strategy) (fuel:nat)
  (st:T.state E.local{ready k st}) (act:N.action) :
  Lemma (D.supported (T.follow b k st (T.run b k a fuel) (Some act)) (Peer.extends_checked st)) =
  if global k then Peer.forced_future b k a fuel st act else Cut.forced_future C.domain k b a fuel st act

let server (b:N.limits) (k:N.kernel E.local) (st:T.state E.local{ready k st}) (sid:N.sid)
  (cell:Atlas.KeySchedule.ActivePairRefresh.cell st sid) (o:nat) (c:nat{c <= st.world.output_left})
  (q:N.quantum E.local N.Server (min o (TLS13.Bytes.length cell.pending)) c) :
  Lemma (let n = min o (TLS13.Bytes.length cell.pending) in let w = min b.per_drive st.world.work_left in
    ready k (T.driven k st sid cell n c w (N.Drive sid o c) q)) =
  let n = min o (TLS13.Bytes.length cell.pending) in let w = min b.per_drive st.world.work_left in
  let post = T.driven k st sid cell n c w (N.Drive sid o c) q in
  if global k then (
    let t = Atlas.KeySchedule.ActiveCut.Ran sid cell (TLS13.Bytes.take n cell.pending) c w q in
    assert (P.trace E.project post.past == P.tick E.project t :: P.trace E.project st.past); P.logs E.project st.past)
  else (
    Cut.substitute C.domain k st sid cell n c w (N.Drive sid o c) q;
    Cut.checked C.domain post)
