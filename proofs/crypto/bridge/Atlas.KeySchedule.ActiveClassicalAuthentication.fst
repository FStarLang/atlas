module Atlas.KeySchedule.ActiveClassicalAuthentication

open FStar.Real
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Project = Atlas.KeySchedule.ActiveClassicalClientProjection
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module SZ = FStar.SizeT
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module First = Atlas.KeySchedule.ActiveClassicalFirstReport
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module ClientNonce = Atlas.KeySchedule.ActiveClassicalStartupBound
module Report = Atlas.KeySchedule.ActiveFirstReport
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Collision = Atlas.KeySchedule.ActiveCollisionGame
module Source = Atlas.KeySchedule.ActiveSigningSource
module Origin = Atlas.KeySchedule.ActiveOriginBound
module Pair = Atlas.KeySchedule.ActiveOrderedPair
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Guess = Atlas.KeySchedule.ActivePairLoss
module Count = Atlas.KeySchedule.ActiveSchedulerLoss
module ServerNonce = Atlas.KeySchedule.ActiveRefreshReplay
module ClientReplay = Atlas.KeySchedule.ActiveStartupReplay
module G = Atlas.KeySchedule.ActiveGhostScore
module L = FStar.List.Tot
module Live = Atlas.KeySchedule.ActiveGuardedLiveSource
module AC = Atlas.KeySchedule.ActiveAuditCut
module Sig = Atlas.KeySchedule.ActiveSignatureGame
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module I = Atlas.KeySchedule.ActiveCredentialProgram

private let twice (n:nat) (p:real) : Lemma (of_int n *. p +. of_int n *. p == of_int (2*n) *. p) = ()

private let ordered (b:N.limits) (k:N.kernel E.local) (v:N.kernel CS.connection_state{forall nm.
    Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm) /\ Atlas.KeySchedule.ActiveStartupOrigin.stored (v.init_client nm) == None})
  (h:Hash.hash{Hash.realizes h}) (a:N.strategy) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid /\ (let d = T.experiment b k a in
    D.supported d (Report.faithful E.project h) /\ D.supported d (Origin.client_history v)))
    (ensures (let d = T.experiment b k a in
      D.probability (Report.observe (Report.report E.project h) d) Report.Finished? <=.
        of_int (Count.pairs 0 b.actions) *. Hit.picked b.actions h d +.
        G.probability d ServerNonce.alarm +. G.probability d ClientReplay.alarm)) =
  let d = T.experiment b k a in let short (st:T.state E.local) : prop = L.length st.past <= b.actions in
  let ok (st:T.state E.local) = Report.faithful E.project h st /\ Origin.client_history v st in
  D.supported_conj d (Report.faithful E.project h) (Origin.client_history v);
  let each (st:T.state E.local) : Lemma (ok st ==> (Report.Finished? (Report.report E.project h st) ==>
    Origin.remaining h st || ServerNonce.alarm st)) =
    if ok st then Origin.partition v h st in
  FStar.Classical.forall_intro each;
  D.supported_mono d ok (fun st -> Report.Finished? (Report.report E.project h st) ==> Origin.remaining h st || ServerNonce.alarm st);
  Origin.account (Report.report E.project h) (Origin.remaining h) ServerNonce.alarm d;
  G.split d (Origin.remaining h) ClientReplay.alarm;
  assert (G.probability d (Hit.remaining h) == G.probability d
    (fun st -> Origin.remaining h st && not (ClientReplay.alarm st))) by (FStar.Tactics.trefl ());
  T.action_bound b k a; D.supported_conj d ok short;
  let cover (st:T.state E.local) : Lemma (ok st /\ short st ==>
    (Hit.remaining h st ==> exists i j. i < j /\ j < b.actions /\ Hit.hit h (i,j) st)) =
    if ok st /\ short st then (Pair.reached v h st; Hit.cover b.actions h st) in
  FStar.Classical.forall_intro cover;
  D.supported_mono d (fun st -> ok st /\ short st)
    (fun st -> Hit.remaining h st ==> exists i j. i < j /\ j < b.actions /\ Hit.hit h (i,j) st);
  Guess.bound b.actions d (Hit.remaining h) (Hit.hit h);
  assert (Hit.picked b.actions h d == G.expect (Guess.pick (Guess.candidates 0 b.actions))
    (fun g -> G.probability d (Hit.hit h g))) by (FStar.Tactics.trefl ())

let authentication (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs)})
  (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements C.domain tail E.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (v:N.kernel CS.connection_state)
  (h:Hash.hash{Hash.realizes h}) (a:N.strategy)
  (m:AC.monitor E.local count s{m.project == E.project /\ Sig.verifiers bs m})
  (run:Mon.drive E.local count) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in P.setup E.project k v /\
    Guard.implements (Server.domain v) tail E.project (Source.contract v) /\ AC.local s k (AC.raw m.signed) /\
    Mon.raw_law (Live.guard (Server.domain v) E.project v) s k m.input m.verify m.signed run))
    (ensures (let k = EP.kernel s bs f fuel tail () in let d = T.experiment b k a in
      let names = L.map (S.publish s) bs in let drive = Mon.monitor names E.project m.reader run in
      let program = S.online b names (Init.init fuel time pub) drive a b.actions (N.initial b) in
      N.auth_probability b k a <=.
        U.sum (U.primitive_cost (U.oracle s) (U.key s) m.input (U.public s) m.verify (I.compile program)) count +.
        D.probability (Collision.game E.project h d) (Collision.valid h) +.
        of_int (Count.pairs 0 b.actions) *. Hit.picked b.actions h d +.
        of_int (2 * Count.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  let k = EP.kernel s bs f fuel tail () in let d = T.experiment b k a in
  let inv = Server.domain v in
  Startup.initial pub (A.directory bs) fuel time (EP.rest s bs f tail) f.policy f.x f.p256 ();
  Server.initialized fuel time pub k v; Server.projection s bs f fuel v tail ();
  Init.profile fuel time pub k v;
  First.authentication s bs f fuel tail () b v inv h a;
  Project.projection s bs f fuel tail (); First.histories k v b a;
  Live.initialized s bs inv E.project k v (Init.init fuel time pub); Live.preserved inv E.project v k;
  D.supported_mono d (Origin.client_history v) (fun x -> let ts = P.trace m.project x.T.past in
    P.steps Atlas.KeySchedule.ActiveClientSession.contract ts /\ Atlas.KeySchedule.ActiveSessionChain.chain ts /\
    Atlas.KeySchedule.ActiveSessionStart.firsts v ts);
  Sig.from_reports (Live.guard inv E.project v) s bs k b (Init.init fuel time pub) m v run h a;
  Collision.from_reports E.project h d; ordered b k v h a;
  Pre.security s bs f fuel tail () b v inv a; ClientNonce.security s bs f fuel tail () b a;
  twice (Count.pairs 0 b.actions) (SSProve.Word.point_mass 256)
