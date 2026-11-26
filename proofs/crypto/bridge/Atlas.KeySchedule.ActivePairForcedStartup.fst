module Atlas.KeySchedule.ActivePairForcedStartup

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module S = Atlas.KeySchedule.ActiveClientStart
module Step = Atlas.KeySchedule.ActiveClientStartStep
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module G = Atlas.KeySchedule.ActiveInitializedProjection
module Cut = Atlas.KeySchedule.ActiveGuardedPairCut
module Offer = Atlas.KeySchedule.ActivePairOfferStartup
module Profile = Atlas.KeySchedule.ActivePairOfferCoupling
module T = Atlas.KeySchedule.ActiveChronology
module B = TLS13.Bytes
module SZ = FStar.SizeT
module K = Atlas.KeySchedule.ActiveClientClock
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module D = SSProve.Distribution
module Journal = Atlas.KeySchedule.ActivePairOfferJournal

private let local (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (ticks:pos{SZ.fits ticks}) (ep:Atlas.KeySchedule.ActivePairStartupGame.endpoint ticks)
  (r sk:S.draw) (aux:S.draw{not TLS13.KEX.client_offers_hybrid}) (av cap:nat) :
  Lemma (let q = E.retain ep (S.issue x pub ep.conn ticks av cap r sk aux) in C.sound ep q) =
  let out = S.issue x pub ep.conn ticks av cap r sk aux in
  Step.per_draw x pub ep.conn [] B.empty ticks av cap r sk aux;
  E.retain_start ticks ep [] out;
  let _,resp = S.result x pub ep.conn r sk aux in
  if resp.status = TLS13.Impl.Client.Types.StepOk then () else ()

let startup (client:N.sid) (p:Profile.profile) (b:N.limits) (k:N.kernel E.local)
  (z:Offer.cut client p{G.holds C.domain E.project Check.spec z.st})
  (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (r sk:S.draw) (aux:S.draw{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let n = Offer.available z in let q = E.retain z.ep (S.issue x pub z.ep.conn z.ticks n z.cap r sk aux) in
    G.holds C.domain E.project Check.spec (T.driven k z.st client z.cell n z.cap (min b.per_drive z.st.world.work_left)
      (N.Drive client z.offered z.cap) q)) =
  let n = Offer.available z in let w = min b.per_drive z.st.world.work_left in
  local x pub z.ticks z.ep r sk aux n z.cap;
  let q = E.retain z.ep (S.issue x pub z.ep.conn z.ticks n z.cap r sk aux) in
  Cut.substitute C.domain k z.st client z.cell n z.cap w (N.Drive client z.offered z.cap) q

let future (client:N.sid) (p:Profile.profile) (b:N.limits)
  (k:N.kernel E.local{G.initializes C.domain k /\ G.implements C.domain k E.project Check.spec}) (a:N.strategy)
  (z:Offer.cut client p{G.holds C.domain E.project Check.spec z.st})
  (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (r sk:S.draw) (aux:S.draw{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let n = Offer.available z in let q = E.retain z.ep (S.issue x pub z.ep.conn z.ticks n z.cap r sk aux) in
    let after = T.driven k z.st client z.cell n z.cap (min b.per_drive z.st.world.work_left) (N.Drive client z.offered z.cap) q in
    D.supported (T.run b k a z.fuel after) (Peer.extends_checked after)) =
  startup client p b k z x pub r sk aux;
  let n = Offer.available z in let q = E.retain z.ep (S.issue x pub z.ep.conn z.ticks n z.cap r sk aux) in
  let after = T.driven k z.st client z.cell n z.cap (min b.per_drive z.st.world.work_left) (N.Drive client z.offered z.cap) q in
  Cut.future C.domain k b a z.fuel after

let forced_state (client:N.sid) (p:Profile.profile) (b:N.limits) (k:N.kernel E.local)
  (z:Offer.cut client p) (x:X.functions) (pub:P.p256_public_function) (r sk aux:S.draw) =
  let n = Offer.available z in let q = E.retain z.ep (S.issue x pub z.ep.conn z.ticks n z.cap r sk aux) in
  T.driven k z.st client z.cell n z.cap (min b.per_drive z.st.world.work_left) (N.Drive client z.offered z.cap) q

let before_refresh (client:N.sid) (p:Profile.profile) (b:N.limits)
  (k:N.kernel E.local{G.initializes C.domain k /\ G.implements C.domain k E.project Check.spec}) (a:N.strategy)
  (z:Offer.cut client p{G.holds C.domain E.project Check.spec z.st})
  (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (r sk:S.draw) (aux:S.draw{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (D.supported (Journal.until client b k a z.skip z.fuel (forced_state client p b k z x pub r sk aux))
      (fun cut -> G.holds C.domain E.project Check.spec (Journal.state_at cut))) =
  startup client p b k z x pub r sk aux;
  introduce forall u act. G.holds C.domain E.project Check.spec u ==>
    D.supported (T.step b k u act) (G.holds C.domain E.project Check.spec)
    with introduce _ ==> _ with (G.step C.domain E.project Check.spec b k u act);
  Journal.preserve (G.holds C.domain E.project Check.spec) client b k a z.skip z.fuel (forced_state client p b k z x pub r sk aux)

// The guarded client projection imposes no server-local contract. This
// applies to every replacement refresh, independently of its RNG support.
let refresh (b:N.limits) (k:N.kernel E.local) (sid:N.sid)
  (st:T.state E.local{G.holds C.domain E.project Check.spec st})
  (cell:Atlas.KeySchedule.ActivePairRefresh.cell st sid) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Server (min offered (B.length cell.pending)) cap) :
  Lemma (G.holds C.domain E.project Check.spec (T.driven k st sid cell (min offered (B.length cell.pending))
    cap (min b.per_drive st.world.work_left) (N.Drive sid offered cap) q)) =
  Cut.substitute C.domain k st sid cell (min offered (B.length cell.pending))
    cap (min b.per_drive st.world.work_left) (N.Drive sid offered cap) q

module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Hello = Atlas.KeySchedule.ActivePairHello
module Game = Atlas.KeySchedule.ActivePairHelloGame
module Wait = Atlas.KeySchedule.ActivePairOfferWait
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Refresh = Atlas.KeySchedule.ActivePairRefresh

let rejected_refresh (client server:N.sid{client <> server}) (i j:nat{i < j}) (p:Profile.profile) (prior:Wait.local)
  (hash:Atlas.KeySchedule.ActiveCollisionReport.hash) (b:N.limits)
  (k:N.kernel E.local{G.initializes C.domain k /\ G.implements C.domain k E.project Check.spec}) (a:N.strategy)
  (fuel offered cap:nat)
  (st:T.state E.local{G.holds C.domain E.project Check.spec st /\ Profile.tracked client p prior st /\
    FStar.List.Tot.length st.past == j /\ cap <= st.world.output_left})
  (cell:Refresh.cell st server) (src:Atlas.KeySchedule.ActiveAuthBranches.source) (ticks:pos)
  (ep:Mix.endpoint src ticks{ep == cell.local}) (x:X.functions{X.realizes x})
  (sk:TLS13.Crypto.Spec.x25519_private) (draw:B.bytes_of_len 128) :
  Lemma (requires Peer.owner client i (Trace.trace E.project st.past) /\ Hello.classical ep.conn sk /\
    not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn))
    (ensures (let n = min offered (B.length cell.pending) in
      match (Game.native src ticks ep n cap (Some draw)).issued with | None -> True | Some (_,target) ->
        None? (Setup.resume target prior) ==> Refresh.after b k a fuel hash i j server offered cap st cell
          (Mix.issue src ticks ep n cap (Some draw)) == 0.0R)) =
  let n = min offered (B.length cell.pending) in let q = Mix.issue src ticks ep n cap (Some draw) in
  let post = T.driven k st server cell n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
  Cut.checked C.domain st; refresh b k server st cell offered cap q;
  Cut.future C.domain k b a fuel post;
  Peer.after_issue client server i j p prior hash b k a fuel offered cap st cell src ticks ep x sk draw
