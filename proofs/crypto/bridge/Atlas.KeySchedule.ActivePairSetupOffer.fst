module Atlas.KeySchedule.ActivePairSetupOffer

#set-options "--z3rlimit_factor 4"

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Step = Atlas.KeySchedule.ActivePairOfferSteps
module O = Atlas.KeySchedule.ActivePairOfferCursor
module W = Atlas.KeySchedule.ActivePairOfferWait
module S = Atlas.KeySchedule.ActivePairClientSetup
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Gate = Atlas.KeySchedule.ActivePairGate
module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module G = Atlas.KeySchedule.ActiveGhostScore
module H = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Handle = Atlas.KeySchedule.ActiveFinishedInstall
module Enc = Atlas.KeySchedule.Encoding
module D = SSProve.Distribution
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module SZ = FStar.SizeT

let located (client server:N.sid) (i j u v:nat) (raw:B.bytes) (st:T.state E.local) =
  let ts = P.trace E.project st.past in j < L.length ts /\ Peer.owner client i ts /\
  Peer.issued server j (Handle.address u v (Enc.from_bytes raw)) ts

let drive (client server:N.sid) (i j:nat{i < j}) (u v:nat) (raw:B.bytes)
  (p:U.profile) (b:N.limits) (k:N.kernel E.local{U.dispatch p k /\ Domain.admissible k}) (a:N.strategy) (hash:H.hash)
  (st:T.state E.local{Domain.ready k st /\ located client server i j u v raw st /\ st.world.work_left > 0})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live})
  (phase:O.phase) (ticks:pos) (offer:CS.handshake_start{U.aligned p (Step.live phase ticks offer c.local) c.local})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat) :
  Lemma (let x = Step.live phase ticks offer c.local in let n = min offered (B.length c.pending) in
    let input = B.take n c.pending in let work = min b.per_drive st.world.work_left in
    let q = Step.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear [] input cap p.width p.other p.net p.app in
    let act = N.Drive client offered cap in let post = T.driven k st client c n cap work act q in
    T.step b k st act == D.Return post /\ Domain.ready k post /\ located client server i j u v raw post /\
    (match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with | None -> False | Some (next,op) ->
      U.tracked client p next post /\
      (match S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw input (S.Offer x) with
       | None -> None? (S.resume raw next) /\ G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) == 0.0R
       | Some d -> S.resume raw next == Some d.post /\ d.used == q.consumed /\ d.reply == N.Output q.emitted q.outcome /\
         (q.emitted <> B.empty ==> q.consumed == 0 /\ q.milestones == [])))) =
  let x = Step.live phase ticks offer c.local in let n = min offered (B.length c.pending) in
  let input = B.take n c.pending in let work = min b.per_drive st.world.work_left in
  let q = Step.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear [] input cap p.width p.other p.net p.app in
  let act = N.Drive client offered cap in let post = T.driven k st client c n cap work act q in
  assert (k.drive N.Client c.local st.world.rng input cap work == D.Return q);
  T.driven_step b k st client offered cap c; assert (T.step b k st act == D.Return post);
  Domain.step b k st act;
  let ts = P.trace E.project st.past in let t = Atlas.KeySchedule.ActiveCut.Ran client c input cap work q in
  Gate.fixed [P.tick E.project t] ts i; Gate.fixed [P.tick E.project t] ts j;
  assert (located client server i j u v raw post);
  let Some (next,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x in
  assert (Chain.last client post.past == Some (N.Client,c.intended,q.local',q.outcome = N.Running));
  assert (U.tracked client p next post);
  match S.resume raw next with
  | None -> Domain.future b k a remaining post;
    Peer.rejected_on client server i j u v raw p next hash post (T.run b k a remaining post)
  | Some _ -> match op with | W.Output _ | W.Input _ _ -> ()

module Schedule = Atlas.KeySchedule.ActivePairSetupSchedule
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module V = Atlas.KeySchedule.ActivePairServerTailSchedule

module DH = Atlas.KeySchedule.DH
module Cr = TLS13.Crypto.Spec
module Frame = Atlas.KeySchedule.ActiveReceiptFrame
module Pos = Atlas.KeySchedule.ActivePairPositions
module Mil = Atlas.KeySchedule.ActiveClientMilestone

private let ready (p:U.profile) (w:W.local{W.Received? w.progress}) (ep:E.local{U.aligned p w ep}) :
  Lemma (requires (let W.Received sh _ _ _ = w.progress in Some? (CS.server_hello_kex sh)))
    (ensures Atlas.KeySchedule.ActiveClientDHStep.enabled ep.conn) =
  let W.Received sh raw ticks offer = w.progress in
  let hs = ep.conn.cs_model.model_handshake in
  let Some s = hs.hs_start in
  assert (CS.handshake_start_key_share_consistent s);
  assert (hs.hs_keys == (CS.initial p.cfg).cs_model.model_handshake.hs_keys);
  assert ((W.prior p.cfg w).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn));
  assert (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived);
  assert (Atlas.KeySchedule.ClientDerivationPrefix.pending ep.conn)

let received (client server:N.sid) (i j:nat{i < j}) (p:U.profile)
  (pk sk:Cr.x25519_public) (raw:B.bytes) (start:CS.handshake_start{start.start_client_key_share_public == pk})
  (w:W.local{W.Received? w.progress}) (hash:H.hash) (st:T.state E.local{Peer.checked st /\ U.tracked client p w st /\
    located client server i j (DH.encode pk) (DH.encode sk) raw st /\
    Pos.start client i (P.trace E.project st.past) == Some start})
  (d:D.dist (T.state E.local){D.supported d (Peer.extends_checked st)}) :
  Lemma (requires 0.0R <. G.probability d (Hit.hit hash (i,j)))
    (ensures (let W.Received sh wire ticks _ = w.progress in
      match Chain.last client st.past with | Some (N.Client,_,ep,_) ->
        SZ.fits ticks /\ ep.pc == E.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks) /\
        (let base = Atlas.KeySchedule.ActivePairOfferView.projection p.cfg O.StartupDrain in
          Atlas.KeySchedule.ActivePairReceiveState.view ep.conn ==
            {base with transcript=raw;meta={base.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived}}) /\
        wire == raw /\ ep.conn.cs_model.model_handshake.hs_transcript == raw /\
        TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH
          ep.conn.cs_model.model_handshake == Some raw /\
        ep.conn.cs_model.model_handshake.hs_start == Some start /\
        ep.conn.cs_model.model_handshake.hs_server_hello == Some sh /\
        Atlas.KeySchedule.ActiveClientDHStep.enabled ep.conn /\
        CS.server_hello_kex sh == Some (|Cr.KexX25519,sk|) | _ -> False)) =
  let W.Received sh wire ticks offer = w.progress in
  let Some (N.Client,_,ep,_) = Chain.last client st.past in
  let x = ep.conn in let hs = x.cs_model.model_handshake in let ts = P.trace E.project st.past in
  assert (U.aligned p w ep);
  assert (SZ.fits ticks /\ ep.pc == E.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks));
  assert ((W.prior p.cfg w).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view x));
  Lock.journal x; P.last E.project client st.past; P.chain E.project st.past;
  Lock.original_start client i ts start;
  if Frame.address x <> Some (Handle.address (DH.encode pk) (DH.encode sk) (Enc.from_bytes raw)) then
    Peer.missed_on client server i j (DH.encode pk) (DH.encode sk) raw x hash st d;
  Lock.checkpoint x (DH.encode pk) (DH.encode sk) raw;
  Atlas.KeySchedule.ActiveAcceptedStart.reachable x;
  let Some ch = hs.hs_client_hello in
  assert (CS.client_hello_matches_start start ch);
  let Some pub = CS.client_hello_kex ch Cr.KexX25519 in
  FStar.Seq.lemma_eq_elim pub pk;
  let Some peer = Mil.server_share sh in
  DH.roundtrip peer; DH.roundtrip sk;
  ready p w ep;
  match CS.server_hello_kex sh with | Some (|g,_|) -> (match g with | Cr.KexX25519 | Cr.KexP256 -> ())
    | None -> false_elim ()

module Keys = Atlas.KeySchedule.ActivePairSetupInstall
module X = Atlas.KeySchedule.X25519
module Plan = Atlas.KeySchedule.NoPSKExecution
module Traffic = Atlas.KeySchedule.ActivePairHandshakeKeys
module Mat = Atlas.KeySchedule.Derivations
module CK = Atlas.KeySchedule.ActivePairClientKeys
module SK = Atlas.KeySchedule.ActivePairServerInstall
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Cut = Atlas.KeySchedule.ActivePairJournalCut
module Score = Atlas.KeySchedule.ActivePairJournalScore

let derive (client server:N.sid) (i j:nat{i < j}) (p:U.profile) (raw:B.bytes)
  (f:X.functions{X.realizes f}) (x y:Cr.x25519_private)
  (start:CS.handshake_start{start.start_client_key_share_public == f.public x /\ start.start_client_key_share_private == Some x})
  (w:W.local{W.Received? w.progress}) (hash:H.hash)
  (b:N.limits) (k:N.kernel E.local{Domain.admissible k})
  (a:N.strategy) (remaining:nat) (st:T.state E.local{Domain.ready k st /\ U.tracked client p w st /\
    located client server i j (DH.encode (f.public x)) (DH.encode (f.public y)) raw st /\
    Pos.start client i (P.trace E.project st.past) == Some start})
  (h:TLS13.Crypto.RandomTrace.trace) (net:B.bytes) (av cap offered:nat) :
  Lemma (requires 0.0R <. Score.continued b k a (Hit.hit hash (i,j)) (Cut.DriveAt st client offered cap remaining))
    (ensures (let W.Received _ _ ticks _ = w.progress in
      S.resume raw w == Some (S.Keys S.Derive ticks w.physical w.ahead) /\
      (match Chain.last client st.past with | Some (N.Client,_,ep,_) ->
        E.synchronized ep /\ TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
        Atlas.KeySchedule.ActiveClientDHStep.enabled ep.conn /\ ep.pc == E.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks) /\
        (let q = E.client_dh f ep h net av cap in let origin = q.local'.conn in
         Atlas.KeySchedule.ClientInstallationPrefix.pending origin /\ Keys.projection p.cfg raw origin /\
         Corr.transcript_checkpoint_bytes Id.TH_SH origin.cs_model.model_handshake == Some raw /\
         Keys.aligned origin (S.DrainKeys 0) ticks w.physical w.ahead q.local' /\
         Some? (f.shared x (f.public y)) /\
         (let t = Enc.from_bytes raw in let nodes = Plan.make_nodes (DH.encode (f.public x)) (DH.encode (f.public y)) t t in
          let kc,ks = Traffic.answers nodes (Mat.atlas (Some?.v (f.shared x (f.public y))) raw raw) in
          CK.material origin CS.TrafficWrite == SK.decode kc /\ CK.material origin CS.TrafficRead == SK.decode ks))
       | _ -> False))) =
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive client offered cap in
  [@@FStar.Attributes.inline_let_vc] let d = T.follow b k st (T.run b k a remaining) (Some act) in
  Domain.forced b k a remaining st act;
  assert (Score.continued b k a (Hit.hit hash (i,j)) (Cut.DriveAt st client offered cap remaining) ==
    G.probability d (Hit.hit hash (i,j))) by (
      FStar.Tactics.norm [delta_only [`%Score.continued;`%Cut.resume]; iota; zeta]; FStar.Tactics.smt ());
  received client server i j p (f.public x) (f.public y) raw start w hash st d;
  let W.Received _ _ ticks _ = w.progress in let Some (N.Client,_,ep,_) = Chain.last client st.past in
  assert (U.aligned p w ep);
  Keys.derive p.cfg raw f x y ticks ep h net av cap;
  let before = ep.conn.cs_model.model_handshake in
  let after = (E.client_dh f ep h net av cap).local'.conn.cs_model.model_handshake in
  assert (Corr.transcript_checkpoint_bytes Id.TH_SH before == Some raw);
  let Some ch = before.hs_client_hello in let Some sh = before.hs_server_hello in
  assert (after.hs_client_hello == Some ch /\ after.hs_server_hello == Some sh)

let round (client server:N.sid) (blank:E.local) (i j:nat{i < j}) (u v:nat) (raw:B.bytes)
  (p:U.profile) (b:N.limits) (k:N.kernel E.local{U.dispatch p k /\ Domain.admissible k}) (a:N.strategy) (hash:H.hash)
  (st:T.state E.local{Domain.ready k st /\ located client server i j u v raw st /\ st.world.work_left > 0})
  (shadow:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) shadow})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live})
  (phase:O.phase) (ticks:pos) (offer:CS.handshake_start{U.aligned p (Step.live phase ticks offer c.local) c.local})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat) (test:S.cursor -> I.boundary E.local -> Tot real) :
  Lemma (let x = Step.live phase ticks offer c.local in let n = min offered (B.length c.pending) in
    let q = Step.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear [] (B.take n c.pending) cap p.width p.other p.net p.app in
    let act = N.Drive client offered cap in let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) act q in
    T.step b k st act == D.Return post /\ Domain.ready k post /\ located client server i j u v raw post /\
    (match S.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width raw (S.Offer x)
      (I.DriveAt shadow client offered cap remaining) with
     | None -> G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) == 0.0R
     | Some (pc,cuts) ->
       (exists next. U.tracked client p next post /\ S.resume raw next == Some pc) /\
       D.expect cuts (test pc) == G.expect (I.until (Pair.pair client server) b k a remaining post.world)
         (V.score client server blank (test pc)))) =
  let x = Step.live phase ticks offer c.local in let n = min offered (B.length c.pending) in
  let input = B.take n c.pending in let q = Step.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear []
    input cap p.width p.other p.net p.app in
  drive client server i j u v raw p b k a hash st c phase ticks offer offered cap remaining;
  let Some (next,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x in
  Schedule.scheduled client server blank b k a p raw (S.Offer x) st shadow c offered cap remaining q test;
  let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
  match S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw input (S.Offer x) with | None -> () | Some d ->
    introduce exists y. U.tracked client p y post /\ S.resume raw y == Some d.S.post with next and ()
