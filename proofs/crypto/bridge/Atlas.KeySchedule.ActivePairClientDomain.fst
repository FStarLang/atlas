module Atlas.KeySchedule.ActivePairClientDomain

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module C = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module G = Atlas.KeySchedule.ActiveInitializedProjection
module Offer = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Early = Atlas.KeySchedule.ActivePairEarlyPeer
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut

let global (k:N.kernel E.local) = P.implements k E.project C.contract /\ P.implements k E.project Lock.consistent
let guarded (k:N.kernel E.local) = G.initializes Offer.domain k /\ G.implements Offer.domain k E.project Check.spec
let admissible (k:N.kernel E.local) = global k \/ guarded k

let rec steps (ts:list Atlas.KeySchedule.ActiveFinishedCut.tick) :
  Lemma (requires P.steps Check.spec ts)
    (ensures P.steps C.contract ts /\ P.steps Lock.consistent ts) (decreases ts) =
  match ts with | [] -> () | Cut.Quiet _::tl | Cut.Ran _ _ _ _ _ _::tl -> steps tl

let historical (k:N.kernel E.local{admissible k}) : Lemma (Early.client_steps k) =
  if global k then Early.unrestricted_steps k
  else (
    let one (st:T.state E.local) : Lemma (T.invariant k st ==>
      P.steps C.contract (P.trace E.project st.past) /\ P.steps Lock.consistent (P.trace E.project st.past)) =
      if T.invariant k st then (G.history Offer.domain E.project Check.spec k st.past; steps (P.trace E.project st.past)) in
    FStar.Classical.forall_intro one)
