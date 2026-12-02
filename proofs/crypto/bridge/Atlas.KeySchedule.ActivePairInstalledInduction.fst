module Atlas.KeySchedule.ActivePairInstalledInduction

#set-options "--z3rlimit_factor 4"

open FStar.Real
module J = Atlas.KeySchedule.ActivePairJointState
module Entry = Atlas.KeySchedule.ActivePairJointEntry
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Pos = Atlas.KeySchedule.ActivePairPositions
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module H = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairWriterState
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Bnd = Atlas.KeySchedule.ActivePairFlightBoundary
module D = Atlas.KeySchedule.ActivePairJournalCut
module JS = Atlas.KeySchedule.ActivePairJournalScore
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module F = Atlas.KeySchedule.ActivePairRoundFuel
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Run = Atlas.KeySchedule.ActiveTargetInteraction
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module LR = Atlas.KeySchedule.ActivePairLocalRound
module Cut = Atlas.KeySchedule.ActiveCut
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot

noeq type context (g:J.issued) (db:Type0) = {
  blank:E.local; b:N.limits;
  k:kernel:N.kernel E.local{Domain.admissible kernel};
  adv:N.strategy; i:nat; j:n:nat{i < n}; start:CS.handshake_start;
  hash:h:H.hash{H.realizes h}; mac:m:Mac.mac{Mac.realizes m}; tools:Tools.handlers g.alg;
  key:v:TLS13.Crypto.Spec.aead_key g.alg{v == Tr.native g.alg g.ks Tr.RecordKey};
  iv:v:TLS13.Crypto.Spec.aead_nonce{v == Tr.native g.alg g.ks Tr.RecordIV};
  fin:v:Mac.word{v == Tr.native g.alg g.ks Tr.Finished};
  other:Bnd.boundary E.local -> Run.turn g.handle g.alg (M.state E.local g.client);
  handler:R.handler g.handle db; store:db
}

let chooser (#g:J.issued) (#db:Type0) (x:context g db) =
  M.choose g.client g.server x.blank x.b x.k x.adv g.profile.width x.tools.parser x.tools.checks
    x.tools.opener x.tools.writer x.other

let program (#g:J.issued) (#db:Type0) (x:context g db) (turns:nat) (z:Bnd.boundary E.local) =
  Run.run (chooser x) x.hash x.key x.iv turns (M.Boundary z)

let value (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (n:nat) =
  Wait.score g.client g.server x.blank (Wait.clean (Bnd.client_next w rd)) (fun st -> program x n st)
    x.handler x.store (x.mac x.fin) seen

let valid (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (st:T.state E.local) =
  J.joint g None rd w st /\ Domain.ready x.k st /\ x.j < L.length st.past /\
  Pos.start g.client x.i (P.trace E.project st.past) == Some x.start /\
  Hist.covered g.handle st.past seen /\ Peer.issued g.server x.j g.handle (P.trace E.project st.past)

let selected (#g:J.issued) (#db:Type0) (x:context g db) (r:nat) =
  forall rd w seen (st:T.state E.local) sid o cap.
    valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\
    L.length st.past + 1 + r <= x.b.actions /\ I.target (Mask.pair g.client g.server) st.world (N.Drive sid o cap) ==>
    JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st sid o cap r) <=.
      value x rd w seen (F.reader r) (I.DriveAt st.world sid o cap r)

let smaller (#g:J.issued) (#db:Type0) (x:context g db) (fuel:nat)
  (rd:V.result) (w:W.progress) (seen:list Mac.word)
  (post:T.state E.local{valid x rd w seen post /\ L.length post.past + fuel <= x.b.actions}) :
  Lemma (requires forall (r:nat{r < fuel}). selected x r)
    (ensures Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash fuel post
      (value x rd w seen (F.reader fuel-3))) =
  let mask = Mask.pair g.client g.server in
  let one (st:T.state E.local) (sid o cap:nat) (r:nat{r < fuel}) :
    Lemma (requires Cut.branch (D.until mask x.b x.k x.adv fuel post) (D.DriveAt st sid o cap r) /\
      Later.facts g.client g.server x.j g.handle seen fuel post (D.DriveAt st sid o cap r) /\ Await.waiting g.client x.i x.j st)
      (ensures JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st sid o cap r) <=.
        value x rd w seen (F.reader r) (I.DriveAt st.world sid o cap r)) =
    Entry.later g None rd w x.b x.k x.adv x.i x.j x.start seen fuel post st sid o cap r;
    assert (valid x rd w seen st);
    assert (selected x r);
    eliminate forall rd' w' seen' (u:T.state E.local) id offer c.
      valid x rd' w' seen' u /\ Await.waiting g.client x.i x.j u /\
      L.length u.past + 1 + r <= x.b.actions /\ I.target mask u.world (N.Drive id offer c) ==>
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt u id offer c r) <=.
        value x rd' w' seen' (F.reader r) (I.DriveAt u.world id offer c r)
      with rd w seen st sid o cap in
  introduce forall (u:T.state E.local) sid o c (r:nat{r < fuel}).
    Cut.branch (D.until mask x.b x.k x.adv fuel post) (D.DriveAt u sid o c r) /\
    Later.facts g.client g.server x.j g.handle seen fuel post (D.DriveAt u sid o c r) /\ Await.waiting g.client x.i x.j u ==>
    JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt u sid o c r) <=.
      value x rd w seen (F.reader r) (I.DriveAt u.world sid o c r)
  with introduce _ ==> _ with (one u sid o c r);
  LR.recursive g.client g.server x.blank x.i x.j x.b x.k x.adv fuel post (chooser x) (Bnd.client_next w rd)
    x.hash x.key x.iv x.handler x.mac x.fin x.store seen

module Frame = Atlas.KeySchedule.ActivePairReaderFrame

let shadow (#s:Type0) (client server:N.sid) (blank:s) (w:N.world s) :
  Lemma (I.agrees (Mask.pair client server) (Mon.erase w)
    (Mon.erase (Mask.table client server blank w))) =
  let tab = Mask.table client server blank w in
  let each (id:N.sid) : Lemma (I.slot (Mask.pair client server id) (w.at id) (tab.at id)) =
    match w.at id with | None | Some _ -> () in
  FStar.Classical.forall_intro each

let stable (#s:Type0) (client server:N.sid) (blank:s) (w:N.world s) :
  Lemma (let v = Mon.erase (Mask.table client server blank w) in
    Mon.erase (Mask.table client server blank v) == v) =
  shadow client server blank w;
  let v = Mon.erase (Mask.table client server blank w) in
  Mask.table_equal client server blank (Mon.erase w) v;
  let a = Mask.table client server blank (Mon.erase w) in
  let b = Mask.table client server blank w in
  FStar.FunctionalExtensionality.extensionality N.sid (fun _ -> option (N.cell _)) a.at b.at

let frame (#s:Type0) (client server:N.sid) (blank:s) (w:N.world s)
  (c:N.cell s{w.at client == Some c /\ c.live /\ c.side == N.Client}) (offered:nat)
  (cap:nat{cap <= w.output_left}) (r:nat) :
  Lemma (requires w.work_left > 0)
    (ensures (let clean z = Mon.boundary (Mask.redact client server blank z) in
      let z = clean (I.DriveAt w client offered cap r) in
      match Frame.select client server blank (clean z) with
      | None -> False | Some f -> f.offered == offered /\ f.cap == cap /\ f.remaining == r /\
        f.cell.pending == c.pending /\ I.agrees (Mask.pair client server) (Mon.erase w) f.world)) =
  stable client server blank w;
  Frame.exact client server blank w c offered cap r

module RT = TLS13.Crypto.RandomTrace
module Bytes = TLS13.Bytes
module K = Atlas.KeySchedule.ActiveClientClock
module G = Atlas.KeySchedule.ActiveFragment
module S = Atlas.KeySchedule.ActiveSiblingRecords
module In = Atlas.KeySchedule.ActiveClientIngress
module Net = Atlas.KeySchedule.ActivePairWaitingDrive
module Network = Atlas.KeySchedule.ActivePairNetworkRound
module JointRead = Atlas.KeySchedule.ActivePairJointRead
module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module Gate = Atlas.KeySchedule.ActivePairGate
module Dist = SSProve.Distribution

private let make_network (#g:J.issued) (#db:Type0) (x:context g db) (w:W.progress)
  (f:Frame.frame E.local g.client) (reader:V.reader{reader.operation == V.NetworkRead}) (pad:nat) :
  Net.network (Bnd.boundary E.local) g.handle g.alg =
  {client=g.client;server=g.server;blank=x.blank;b=x.b;k=x.k;a=x.adv;width=g.profile.width;
   p=x.tools.parser;checks=x.tools.checks;op=x.tools.opener;resume=Bnd.client_next w;f;r=reader;
   hash=x.hash;key=x.key;iv=x.iv;out=program x pad}

private let scores (#g:J.issued) (#db:Type0) (x:context g db) (w:W.progress)
  (f:Frame.frame E.local g.client) (reader:V.reader{reader.operation == V.NetworkRead}) (pad:nat)
  (seen:list Mac.word) (rd:V.result) (turns:nat) (z:Bnd.boundary E.local) :
  Lemma (let y = make_network x w f reader pad in
    let choose = M.choose y.client y.server y.blank y.b y.k y.a y.width y.p y.checks y.op x.tools.writer x.other in
    (forall v. y.out v == Run.run choose y.hash y.key y.iv pad (M.Boundary v)) /\
    Wait.score y.client y.server y.blank (Wait.clean (y.resume rd)) (fun st -> y.out st)
      x.handler x.store (x.mac x.fin) seen == value x rd w seen pad /\
    Run.run choose y.hash y.key y.iv turns (M.Boundary z) == program x turns z) =
  [@@FStar.Attributes.inline_let_vc] let y = make_network x w f reader pad in
  [@@FStar.Attributes.inline_let_vc] let choose = M.choose y.client y.server y.blank y.b y.k y.a y.width y.p y.checks y.op x.tools.writer x.other in
  assert (choose == chooser x) by (FStar.Tactics.norm [delta_only [`%make_network; `%chooser]; iota; zeta]; FStar.Tactics.smt ());
  assert (Wait.score y.client y.server y.blank (Wait.clean (y.resume rd)) (fun st -> y.out st)
    x.handler x.store (x.mac x.fin) seen == value x rd w seen pad)
    by (FStar.Tactics.norm [delta_only [`%make_network; `%value]; iota; zeta]; FStar.Tactics.smt ());
  assert (y.out == program x pad /\ y.key == x.key /\ y.hash == x.hash /\ y.iv == x.iv)

private let length_cons (#a:Type0) (hd:a) (tl:list a) (xs:list a{xs == hd::tl}) :
  Lemma (L.length xs == 1 + L.length tl) = ()

private let finish (#s:Type0) (b:N.limits) (k:N.kernel s) (adv:N.strategy)
  (win:T.state s -> GTot bool) (cut:D.boundary s) (law:Dist.dist (T.state s))
  (lo hi:real) :
  Lemma (requires D.resume b k adv cut == law /\ Atlas.KeySchedule.ActiveGhostScore.probability law win <=. lo /\ lo == hi)
    (ensures JS.continued b k adv win cut <=. hi) = ()

let deterministic (#s:Type0) (b:N.limits) (k:N.kernel s) (adv:N.strategy) (st:T.state s)
  (id:N.sid) (cell:N.cell s{st.world.at id == Some cell /\ cell.live /\ st.world.work_left > 0})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (r:nat)
  (q:N.quantum s cell.side (min offered (Bytes.length cell.pending)) cap) :
  Lemma (requires (let n = min offered (Bytes.length cell.pending) in
    k.drive cell.side cell.local st.world.rng (Bytes.take n cell.pending) cap (min b.per_drive st.world.work_left) == Dist.Return q))
    (ensures (let n = min offered (Bytes.length cell.pending) in let act = N.Drive id offered cap in
      let u = T.driven k st id cell n cap (min b.per_drive st.world.work_left) act q in
      T.step b k st act == Dist.Return u /\ D.resume b k adv (D.DriveAt st id offered cap r) == T.run b k adv r u)) =
  T.driven_step b k st id offered cap cell;
  assert (D.resume b k adv (D.DriveAt st id offered cap r) ==
    Dist.bind (T.step b k st (N.Drive id offered cap)) (T.run b k adv r))

let after_step (#g:J.issued) (#db:Type0) (x:context g db) (rd rd':V.result)
  (w w':W.progress) (seen:list Mac.word) (st:T.state E.local{valid x rd w seen st})
  (act:N.action) (tick:Cut.tick E.local) (u:T.state E.local{u.past == tick::st.past /\
    T.step x.b x.k st act == Dist.Return u /\ J.joint g None rd' w' u}) :
  Lemma (valid x rd' w' seen u) =
  Domain.step x.b x.k st act;
  Later.carry g.server x.j g.handle seen st.past tick;
  Gate.fixed [P.tick E.project tick] (P.trace E.project st.past) x.i

let network (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local{valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\
    L.length st.past+1+r <= x.b.actions /\ st.world.work_left > 0})
  (cell:N.cell E.local{st.world.at g.client == Some cell /\ cell.live})
  (ticks:pos{rd.pc == K.Read ticks}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (hist:RT.trace) (net app:Bytes.bytes) :
  Lemma (requires G.parses 16640 x.tools.parser /\
    (forall seq. seq <= x.b.actions ==> x.tools.opener seq == S.open_record g.alg seq In.capacity) /\
    (forall (n:nat{n < r}). selected x n) /\
    (let ep = cell.local in let input = Bytes.take (min offered (Bytes.length cell.pending)) cell.pending in
     forall (v:E.local{v == ep /\ E.reads v}). x.k.drive N.Client ep st.world.rng input cap
       (min x.b.per_drive st.world.work_left) ==
       Dist.Return (E.read v hist input cap g.profile.width g.profile.other net app)))
    (ensures (let cut = I.DriveAt st.world g.client offered cap r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r) <=.
        value x rd w seen (F.reader r) cut)) =
  let cut = I.DriveAt st.world g.client offered cap r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w rd)) cut in
  let inner = Mon.boundary (Mask.redact g.client g.server x.blank z.cut) in
  J.client_selected g None rd st cell;
  frame g.client g.server x.blank st.world cell offered cap r;
  let Some f = Frame.select g.client g.server x.blank inner in
  let ep = cell.local in let cs = ep.conn in
  J.prepared g rd ep; J.enabled g rd ep (Bytes.length net) 0;
  let Some reader = V.prepare rd.pc (Atlas.KeySchedule.ActivePairReceiveState.view cs) rd.physical' rd.ahead' in
  let pad = F.reader r - 3 in
  let y = make_network x w f reader pad in
  assert (y.client == g.client /\ y.server == g.server /\ y.k == x.k /\ y.b == x.b /\ y.a == x.adv);
  assert (y.width == g.profile.width /\ y.f.offered == offered /\ y.f.cap == cap /\ y.f.remaining == r);
  let n = min y.f.offered (Bytes.length cell.pending) in let input = Bytes.take n cell.pending in
  let work = min y.b.per_drive st.world.work_left in let act = N.Drive y.client y.f.offered y.f.cap in
  let q = E.read cell.local hist input y.f.cap y.width g.profile.other net app in
  let u = T.driven y.k st y.client cell n y.f.cap work act q in
  assert (x.k.drive N.Client ep st.world.rng input cap work == Dist.Return q);
  deterministic x.b x.k x.adv st g.client cell offered cap r q;
  J.opening g rd ep x.b.actions x.tools.opener;
  scores x w f reader pad seen (Network.post y x.mac cs) (F.reader r) z;
  assert (y.hash == x.hash);
  if q.milestones = [] && q.outcome = N.Running then (
    JointRead.committed g rd w y st cell hist g.profile.other net app x.mac;
    let rd' = Network.post y x.mac cs in
    assert (J.joint g None rd' w u);
    length_cons (Cut.Ran y.client cell input y.f.cap work q) st.past u.past;
    after_step x rd rd' w w seen st act (Cut.Ran g.client cell input cap work q) u;
    smaller x r rd' w seen u;
    assert (Later.smaller_drives y.client y.server x.i x.j g.handle seen y.b y.k y.a y.hash y.f.remaining u
      (Wait.score y.client y.server y.blank (Wait.clean (y.resume rd')) (fun st -> y.out st) x.handler x.store (x.mac x.fin) seen)));
  Network.selected y z x.tools.writer x.other pad (F.reader r) x.i x.j st cell hist g.profile.other net app
    x.handler x.mac x.fin x.store seen;
  assert (D.resume x.b x.k x.adv (D.DriveAt st g.client offered cap r) == T.run x.b x.k x.adv r u);
  let choose = M.choose y.client y.server y.blank y.b y.k y.a y.width y.p y.checks y.op x.tools.writer x.other in
  finish x.b x.k x.adv (Hit.hit y.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r)
    (T.run y.b y.k y.a y.f.remaining u)
    (R.run (Run.run choose y.hash y.key y.iv (F.reader r) (M.Boundary z)) x.handler x.store (x.mac x.fin) seen)
    (value x rd w seen (F.reader r) cut)

module Check = Atlas.KeySchedule.ActiveReceiveCheck
module Drain = Atlas.KeySchedule.ActivePairDrainDrive
module Continue = Atlas.KeySchedule.ActivePairReaderContinuation
module View = Atlas.KeySchedule.ActivePairReceiveState
module Receive = Atlas.KeySchedule.ActiveReceiveDrive

private let test (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (ep:E.local{J.installed g rd ep})
  (v:V.reader{v.pre == View.view ep.conn}) :
  Lemma (let keys = ep.conn.cs_model.model_handshake.hs_keys in
    x.fin == TLS13.Keys.finished_key (Some?.v keys.ks_server_handshake_traffic).traffic_secret /\
    Receive.test x.hash x.mac ep.conn == Check.verified x.mac x.fin (x.hash (V.transcript v))) =
  assert ((Some?.v ep.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret == g.ks);
  assert (x.fin == TLS13.Keys.finished_key g.ks);
  assert (V.transcript v == ep.conn.cs_model.model_handshake.hs_transcript)

private let local_scores (#g:J.issued) (#db:Type0) (x:context g db) (w:W.progress) (rd:V.result)
  (pad turns:nat) (seen:list Mac.word) (z:Bnd.boundary E.local{z.server_state == w}) :
  Lemma (let choose = M.choose g.client g.server x.blank x.b x.k x.adv g.profile.width x.tools.parser
    x.tools.checks x.tools.opener x.tools.writer x.other in
    let go (v:Bnd.boundary E.local) = Run.run choose x.hash x.key x.iv pad (M.Boundary v) in
    Wait.score g.client g.server x.blank (Wait.clean (Bnd.client_next z.server_state rd)) (fun st -> go st)
      x.handler x.store (x.mac x.fin) seen == value x rd w seen pad /\
    Run.run choose x.hash x.key x.iv turns (M.Boundary z) == program x turns z) =
  [@@FStar.Attributes.inline_let_vc] let choose = M.choose g.client g.server x.blank x.b x.k x.adv g.profile.width
    x.tools.parser x.tools.checks x.tools.opener x.tools.writer x.other in
  assert (choose == chooser x) by (FStar.Tactics.norm [delta_only [`%chooser]; iota; zeta]; FStar.Tactics.smt ());
  assert (Wait.score g.client g.server x.blank (Wait.clean (Bnd.client_next z.server_state rd))
    (fun st -> Run.run choose x.hash x.key x.iv pad (M.Boundary st)) x.handler x.store (x.mac x.fin) seen ==
    value x rd w seen pad) by (FStar.Tactics.norm [delta_only [`%value; `%program; `%chooser]; iota; zeta]; FStar.Tactics.smt ());
  assert (Run.run choose x.hash x.key x.iv turns (M.Boundary z) == program x turns z)
    by (FStar.Tactics.norm [delta_only [`%program; `%chooser]; iota; zeta]; FStar.Tactics.smt ())

let drain (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local{valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\
    L.length st.past+1+r <= x.b.actions /\ st.world.work_left > 0})
  (cell:N.cell E.local{st.world.at g.client == Some cell /\ cell.live})
  (ticks:pos{rd.pc == K.Drain ticks}) (offered:nat) (cap:nat{cap <= st.world.output_left}) (hist:RT.trace) :
  Lemma (requires G.parses 16640 x.tools.parser /\ (forall (n:nat{n < r}). selected x n) /\
    (let ep = cell.local in let n = min offered (Bytes.length cell.pending) in
     forall (v:E.local{v == ep /\ E.synchronized v /\ TLS13.Spec.StateMachine.Reachability.connection_state_consistent v.conn /\
       v.pc == E.Client (K.Drain ticks) /\ FStar.SizeT.fits ticks}).
       x.k.drive N.Client ep st.world.rng (Bytes.take n cell.pending) cap (min x.b.per_drive st.world.work_left) ==
       Dist.Return (E.client_drain v hist n cap)))
    (ensures (let cut = I.DriveAt st.world g.client offered cap r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r) <=.
        value x rd w seen (F.reader r) cut)) =
  let cut = I.DriveAt st.world g.client offered cap r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w rd)) cut in
  let inner = Mon.boundary (Mask.redact g.client g.server x.blank z.cut) in
  J.client_selected g None rd st cell;
  frame g.client g.server x.blank st.world cell offered cap r;
  let Some f = Frame.select g.client g.server x.blank inner in
  let ep = cell.local in let cs = ep.conn in J.prepared g rd ep;
  let Some reader = V.prepare rd.pc (View.view cs) rd.physical' rd.ahead' in
  let n = min f.offered (Bytes.length cell.pending) in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.client f.offered f.cap in
  let q = E.client_drain cell.local hist n f.cap in let u = T.driven x.k st g.client cell n f.cap work act q in
  assert (x.k.drive N.Client ep st.world.rng input cap work == Dist.Return q);
  deterministic x.b x.k x.adv st g.client cell offered cap r q;
  let check = Check.verified x.mac x.fin (x.hash (V.transcript reader)) in
  let post = V.drain_result reader (Check.eval (Check.pending x.tools.parser cs) check) in
  test x rd ep reader;
  let pad = F.reader r - 3 in
  local_scores x w post pad (F.reader r) seen z;
  if q.milestones = [] && q.outcome = N.Running then (
    Continue.drain g rd ep reader hist n f.cap x.tools.parser x.hash x.mac;
    assert (Receive.test x.hash x.mac cs == check);
    assert (V.sequence_bound reader.pre.seq post);
    (match post.projection with | Some _ | None -> ());
    J.client_step g None post w x.k x.b st cell f.offered f.cap q;
    length_cons (Cut.Ran g.client cell input f.cap work q) st.past u.past;
    after_step x rd post w w seen st act (Cut.Ran g.client cell input f.cap work q) u;
    smaller x r post w seen u);
  Drain.selected g.client g.server x.blank x.i x.j x.b x.k x.adv st cell f reader hist g.profile.width
    x.tools.parser x.tools.checks x.tools.opener z x.tools.writer x.other x.hash x.mac x.fin x.key x.iv
    pad (F.reader r) x.handler x.store seen;
  finish x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r)
    (T.run x.b x.k x.adv f.remaining u) (R.run (program x (F.reader r) z) x.handler x.store (x.mac x.fin) seen)
    (value x rd w seen (F.reader r) cut)

module Dispatch = Atlas.KeySchedule.ActivePairReaderDispatch
module Local = Atlas.KeySchedule.ActivePairLocalDrive
module C = TLS13.Crypto.Spec
module Cert = Atlas.KeySchedule.ClientCertificate
module Sig = Atlas.KeySchedule.ClientSignature
module Prefix = Atlas.KeySchedule.ActivePrefix
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module Raw = TLS13.Crypto.RawKey
module Bounds = TLS13.Impl.ConnectionState.Bounds

let provisioned (#g:J.issued) (#db:Type0) (x:context g db) (point:N.point) (capacity:nat) =
  let cfg = g.profile.cfg in let checks = x.tools.checks in
  Cert.realizes Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
    cfg.config_validation_time.seconds_since_epoch capacity checks.chain_verifier /\
  C.certificate_raw_public_key checks.credential == Some (Raw.RawP256 point) /\
  (forall t. checks.cv_input t == Prefix.input_spec t) /\
  Sig.realizes (Bytes.length checks.credential) 130 Prefix.signature_limit checks.signature_verifier /\
  (forall peer. Origin.validated cfg peer ==> C.certificate_raw_public_key peer.TLS13.X509.Spec.leaf_public_key ==
    Some (Raw.RawP256 point))

private let local_action (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result)
  (ep:E.local{J.installed g rd ep}) (v:V.reader{V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' == Some v /\
    ep.pc == E.Client (K.Tick v.ticks)}) (net app:Bytes.bytes) (hist:RT.trace) (input:Bytes.bytes) (cap:nat)
  (capacity:nat{capacity <= Bounds.max_public_key_len}) (pt:N.point{provisioned x pt capacity}) :
  Lemma (let n = Bytes.length input in
    Dispatch.enabled ep (Bytes.length net) v.operation /\
    (let q = Dispatch.drive ep net app v.operation hist input cap g.profile.width g.profile.other capacity in
     match V.local_post v x.tools.checks with | None -> False | Some post ->
       v.operation <> V.NetworkRead /\ Local.matches q post /\
       (q.outcome == N.Running ==> J.installed g post q.local' /\ V.sequence_bound v.pre.seq post))) =
  let n = Bytes.length input in let checks = x.tools.checks in
  J.prepared g rd ep; J.enabled g rd ep (Bytes.length net) capacity;
  match v.operation with
  | V.ValidateChain ->
    Local.chain ep v hist net capacity n cap checks;
    J.chain_post g rd v.ticks ep hist net capacity n cap (V.validate_chain v checks)
  | V.VerifyCV ->
    Local.signature ep v hist net n cap pt checks;
    J.cv_post g rd v.ticks ep hist net n cap (V.verify_cv v checks)
  | V.ProbeRead ->
    (if V.passive v.pre.meta.control then Local.probe ep v hist (Bytes.length net) n cap
     else Local.probe_after_install ep v hist (Bytes.length net) n cap);
    J.probe_post g rd v.ticks ep hist (Bytes.length net) n cap (V.probe v)
  | V.NetworkRead | V.LocalDrain -> false_elim ()

let tick (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local{valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\
    L.length st.past+1+r <= x.b.actions /\ st.world.work_left > 0})
  (cell:N.cell E.local{st.world.at g.client == Some cell /\ cell.live})
  (ticks:pos{rd.pc == K.Tick ticks}) (offered:nat) (cap:nat{cap <= st.world.output_left}) (hist:RT.trace)
  (net app:Bytes.bytes) (capacity:nat{capacity <= Bounds.max_public_key_len}) (pt:N.point{provisioned x pt capacity})
  (action:option TLS13.Impl.Client.Types.next_local_action{Dispatch.decision cell.local (Bytes.length net) action}) :
  Lemma (requires (forall (n:nat{n < r}). selected x n) /\
    (let ep = cell.local in let input = Bytes.take (min offered (Bytes.length cell.pending)) cell.pending in
     forall op. Dispatch.select ep action == Some op /\ Dispatch.enabled ep (Bytes.length net) op ==>
       x.k.drive N.Client ep st.world.rng input cap (min x.b.per_drive st.world.work_left) ==
       Dist.Return (Dispatch.drive ep net app op hist input cap g.profile.width g.profile.other capacity)))
    (ensures (let cut = I.DriveAt st.world g.client offered cap r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r) <=.
        value x rd w seen (F.reader r) cut)) =
  let cut = I.DriveAt st.world g.client offered cap r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w rd)) cut in
  let inner = Mon.boundary (Mask.redact g.client g.server x.blank z.cut) in
  J.client_selected g None rd st cell;
  frame g.client g.server x.blank st.world cell offered cap r;
  let Some f = Frame.select g.client g.server x.blank inner in
  let ep = cell.local in J.prepared g rd ep;
  let Some reader = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  let n = min f.offered (Bytes.length cell.pending) in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.client f.offered f.cap in
  local_action x rd ep reader net app hist input f.cap capacity pt;
  V.local_bound reader x.tools.checks;
  let Some post = V.local_post reader x.tools.checks in
  (match post.projection with | None | Some _ -> ());
  let q = Dispatch.drive ep net app reader.operation hist input f.cap g.profile.width g.profile.other capacity in
  let u = T.driven x.k st g.client cell n f.cap work act q in
  introduce forall peer. Origin.validated g.profile.cfg peer ==>
    C.credential_signature_scheme peer.TLS13.X509.Spec.leaf_public_key == TLS13.Types.Ecdsa_secp256r1_sha256
    with introduce _ ==> _ with (C.lemma_credential_signature_scheme_def peer.TLS13.X509.Spec.leaf_public_key);
  Dispatch.resume g rd x.b x.k x.adv st cell offered cap r hist net app action capacity;
  let pad = F.reader r - 3 in local_scores x w post pad (F.reader r) seen z;
  if q.outcome = N.Running then (
    (match post.projection with | Some _ | None -> ());
    J.client_step g None post w x.k x.b st cell f.offered f.cap q;
    length_cons (Cut.Ran g.client cell input f.cap work q) st.past u.past;
    after_step x rd post w w seen st act (Cut.Ran g.client cell input f.cap work q) u;
    smaller x r post w seen u);
  LR.round g.client g.server x.blank x.b x.k x.adv x.i x.j st cell g.profile.width x.tools.parser x.tools.checks
    x.tools.opener x.tools.writer x.other z f reader post q x.hash x.key x.iv pad (F.reader r)
    x.handler x.mac x.fin x.store seen;
  finish x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r)
    (T.run x.b x.k x.adv f.remaining u) (R.run (program x (F.reader r) z) x.handler x.store (x.mac x.fin) seen)
    (value x rd w seen (F.reader r) cut)

let client (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local{valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\
    L.length st.past+1+r <= x.b.actions}) (offered cap:nat{I.target (Mask.pair g.client g.server) st.world
      (N.Drive g.client offered cap)})
  (hist:RT.trace) (net app:Bytes.bytes) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (pt:N.point{provisioned x pt capacity}) (action:option TLS13.Impl.Client.Types.next_local_action) :
  Lemma (requires G.parses 16640 x.tools.parser /\
    (forall seq. seq <= x.b.actions ==> x.tools.opener seq == S.open_record g.alg seq In.capacity) /\
    (forall (n:nat{n < r}). selected x n) /\
    (match st.world.at g.client with | None -> False | Some cell ->
      let ep = cell.local in let input = Bytes.take (min offered (Bytes.length cell.pending)) cell.pending in
      Dispatch.decision ep (Bytes.length net) action /\
      (forall op. Dispatch.select ep action == Some op /\ Dispatch.enabled ep (Bytes.length net) op ==>
        x.k.drive N.Client ep st.world.rng input cap (min x.b.per_drive st.world.work_left) ==
        Dist.Return (Dispatch.drive ep net app op hist input cap g.profile.width g.profile.other capacity))))
    (ensures (let cut = I.DriveAt st.world g.client offered cap r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.client offered cap r) <=.
        value x rd w seen (F.reader r) cut)) =
  let Some cell = st.world.at g.client in let ep = cell.local in
  J.client_selected g None rd st cell;
  J.prepared g rd ep; J.enabled g rd ep (Bytes.length net) capacity;
  let Some reader = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  let input = Bytes.take (min offered (Bytes.length cell.pending)) cell.pending in
  let law = x.k.drive N.Client ep st.world.rng input cap (min x.b.per_drive st.world.work_left) in
  match rd.pc with
  | K.Read t ->
    assert (action == None /\ Dispatch.enabled ep (Bytes.length net) V.NetworkRead);
    assert (law == Dist.Return (Dispatch.drive ep net app V.NetworkRead hist input cap g.profile.width g.profile.other capacity));
    network x rd w seen r st cell t offered cap hist net app
  | K.Drain t ->
    assert (action == None /\ Dispatch.enabled ep (Bytes.length net) V.LocalDrain);
    assert (law == Dist.Return (Dispatch.drive ep net app V.LocalDrain hist input cap g.profile.width g.profile.other capacity));
    assert (law == Dist.Return (E.client_drain ep hist (Bytes.length input) cap));
    assert (Bytes.length input == min offered (Bytes.length cell.pending));
    drain x rd w seen r st cell t offered cap hist
  | K.Tick t -> tick x rd w seen r st cell t offered cap hist net app capacity pt action
  | K.Stop _ -> false_elim ()

noeq type reader_inputs = {
  history:RT.trace; network:Bytes.bytes; application:Bytes.bytes;
  capacity:n:nat{n <= Bounds.max_public_key_len}; point:N.point;
  action:option TLS13.Impl.Client.Types.next_local_action
}

let dispatches (#g:J.issued) (#db:Type0) (x:context g db) (st:T.state E.local)
  (offered cap:nat) (v:reader_inputs) =
  provisioned x v.point v.capacity /\
  (match st.world.at g.client with | None -> False | Some cell ->
   let ep = cell.local in let input = Bytes.take (min offered (Bytes.length cell.pending)) cell.pending in
   Dispatch.decision ep (Bytes.length v.network) v.action /\
   (forall op. Dispatch.select ep v.action == Some op /\ Dispatch.enabled ep (Bytes.length v.network) op ==>
     x.k.drive N.Client ep st.world.rng input cap (min x.b.per_drive st.world.work_left) ==
     Dist.Return (Dispatch.drive ep v.network v.application op v.history input cap g.profile.width g.profile.other v.capacity)))

let case_at (#g:J.issued) (#db:Type0) (x:context g db) (r:nat) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (st:T.state E.local) (sid:N.sid) (o c:nat) =
  valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\ L.length st.past+1+r <= x.b.actions /\
  I.target (Mask.pair g.client g.server) st.world (N.Drive sid o c)

let server_step (#g:J.issued) (#db:Type0) (x:context g db) (r:nat) =
  forall rd w seen (st:T.state E.local) o c. case_at x r rd w seen st g.server o c ==>
    JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) <=.
      value x rd w seen (F.reader r) (I.DriveAt st.world g.server o c r)

let rec installed (#g:J.issued) (#db:Type0) (x:context g db) (fuel:nat) :
  Lemma (requires G.parses 16640 x.tools.parser /\
    (forall seq. seq <= x.b.actions ==> x.tools.opener seq == S.open_record g.alg seq In.capacity) /\
    (forall r rd w seen st o c. r <= fuel /\ case_at x r rd w seen st g.client o c ==>
      (exists v. dispatches x st o c v)) /\
    (forall (r:nat{r <= fuel}). (forall (n:nat{n < r}). selected x n) ==> server_step x r))
    (ensures selected x fuel) (decreases fuel) =
  introduce forall (r:nat{r < fuel}). selected x r with (installed x r);
  assert (server_step x fuel);
  introduce forall rd w seen (st:T.state E.local) sid o c.
    valid x rd w seen st /\ Await.waiting g.client x.i x.j st /\
    L.length st.past + 1 + fuel <= x.b.actions /\ I.target (Mask.pair g.client g.server) st.world (N.Drive sid o c) ==>
    JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st sid o c fuel) <=.
      value x rd w seen (F.reader fuel) (I.DriveAt st.world sid o c fuel)
    with introduce _ ==> _ with (
      assert (sid == g.client \/ sid == g.server);
      assert (case_at x fuel rd w seen st sid o c);
      if sid = g.client then (
        assert (exists v. dispatches x st o c v);
        eliminate exists v. dispatches x st o c v with
          (client x rd w seen fuel st o c v.history v.network v.application v.capacity v.point v.action)))

module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module WT = Atlas.KeySchedule.ActivePairWriterTurns
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module Inst = Atlas.KeySchedule.ActivePairWriterInstallRound
module WI = Atlas.KeySchedule.ActivePairInstallScore
module Schedule = Atlas.KeySchedule.ActivePairServerTailSchedule

let writer_config (#g:J.issued) (#db:Type0) (x:context g db) : Sel.config E.local g.alg g.handle =
  {client=g.client;server=g.server;blank=x.blank;b=x.b;k=x.k;a=x.adv;width=g.profile.width;p=x.tools.parser;
   checks=x.tools.checks;op=x.tools.opener;tools=x.tools.writer;other=x.other}

private let writer_choose (#g:J.issued) (#db:Type0) (x:context g db) :
  Lemma (Sel.choose (writer_config x) == chooser x) =
  assert (Sel.choose (writer_config x) == chooser x) by
    (FStar.Tactics.norm [delta_only [`%writer_config; `%Sel.choose; `%chooser]; iota; zeta]; FStar.Tactics.trefl ())

private let writer_smaller (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (go:M.state E.local g.client -> R.program g.handle) :
  Lemma (requires go == Run.run (chooser x) x.hash x.key x.iv (F.reader r-3) /\
    Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r st
      (value x rd w seen (F.reader r-3)))
    (ensures Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r st
      (Schedule.score g.client g.server x.blank (fun cut -> R.run (go (M.Boundary (Bnd.server_next rd w cut)))
        x.handler x.store (x.mac x.fin) seen))) =
  let original = value x rd w seen (F.reader r-3) in
  let next = Schedule.score g.client g.server x.blank (fun cut -> R.run (go (M.Boundary (Bnd.server_next rd w cut)))
    x.handler x.store (x.mac x.fin) seen) in
  let same (cut:I.boundary E.local) : Lemma (original cut == next cut) =
    assert (Bnd.client_next w rd (Schedule.visible g.client g.server x.blank cut) ==
      Bnd.server_next rd w (Schedule.visible g.client g.server x.blank cut)) in
  FStar.Classical.forall_intro same

let server_install (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:Inst.install)
  (seen:list Mac.word) (r:nat) (st:T.state E.local) (o c:nat{case_at x r rd (W.Live w) seen st g.server o c}) :
  Lemma (requires (forall (n:nat{n < r}). selected x n) /\
    (match st.world.at g.server with | None -> False | Some cell -> let ep = cell.local in
      let n = min o (Bytes.length cell.pending) in
      forall (v:E.local{v == ep /\ Atlas.KeySchedule.ActiveServerInstallStep.enabled v.conn /\
        (match v.pc with | E.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) -> True | _ -> False)}).
      x.k.drive N.Server ep st.world.rng (Bytes.take n cell.pending) c (min x.b.per_drive st.world.work_left) ==
        Dist.Return (E.server_install v n c)))
    (ensures (let cut = I.DriveAt st.world g.server o c r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) <=.
        value x rd (W.Live w) seen (F.reader r) cut)) =
  let Some cell = st.world.at g.server in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
  Room.ready w;
  let cut = I.DriveAt st.world g.server o c r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next (W.Live w) rd)) cut in
  shadow g.client g.server x.blank st.world;
  let shadow = Mon.erase (Mask.table g.client g.server x.blank st.world) in
  stable g.client g.server x.blank st.world;
  let Some sc = shadow.at g.server in
  let n = min o (Bytes.length cell.pending) in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
  Room.installing g.src g.alg g.kc g.ks g.handle g.ingress w cell.local n c;
  let q = E.server_install cell.local n c in let u = T.driven x.k st g.server cell n c work act q in
  let next = Inst.successor w in
  Atlas.KeySchedule.ActivePairWriterSteps.install g.src g.alg g.kc g.ks w cell.local n c;
  Room.live g.src g.alg g.kc g.ks g.handle g.ingress next q;
  J.server_step g None rd next x.k x.b st cell o c q;
  deterministic x.b x.k x.adv st g.server cell o c r q;
  after_step x rd rd (W.Live w) next seen st act (Cut.Ran g.server cell input c work q) u;
  length_cons (Cut.Ran g.server cell input c work q) st.past u.past;
  smaller x r rd next seen u;
  let pad = F.reader r - 3 in let y = writer_config x in
  introduce forall d. Sel.choose y (M.Between d) == M.sample d with ();
  let run = WT.joined (Sel.choose y) z x.hash x.key x.iv pad (F.reader r) x.handler x.mac x.fin x.store seen () in
  writer_choose x;
  writer_smaller x rd next seen r u run.go;
  assert (y.client == g.client /\ y.server == g.server /\ y.blank == x.blank /\ y.k == x.k /\ y.b == x.b /\ y.a == x.adv);
  assert (z.client_state == rd /\ run.root == program x (F.reader r) z);
  WI.selected y g.src g.kc g.ks w z x.i x.j x.hash st shadow sc cell o c r x.key x.iv x.handler x.mac x.fin x.store seen run;
  finish x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) (T.run x.b x.k x.adv r u)
    (R.run run.root x.handler x.store (x.mac x.fin) seen) (value x rd (W.Live w) seen (F.reader r) cut)

module Output = Atlas.KeySchedule.ActivePairWriterOutputRound
module Seal = Atlas.KeySchedule.ActivePairSealScore
module Encrypted = Atlas.KeySchedule.ActivePairEncryptedFlight
module WS = Atlas.KeySchedule.ActivePairWriterSteps
module Flight = Atlas.KeySchedule.ServerFlight

let server_write (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:Output.writing)
  (chain:Flight.chain{match g.src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (seen:list Mac.word) (r:nat) (st:T.state E.local) (o c:nat{case_at x r rd (W.Live w) seen st g.server o c}) :
  Lemma (requires (forall (n:nat{n < r}). selected x n) /\ Seal.format x.tools.writer w == Output.format w g.alg chain /\
    (match st.world.at g.server with | None -> False | Some cell -> let ep = cell.local in
      let n = WS.offered_length o cell.pending in
      forall (v:E.local{v == ep /\ WS.aligned g.src g.alg g.kc g.ks w v}).
      x.k.drive N.Server ep st.world.rng (Bytes.take n cell.pending) c (min x.b.per_drive st.world.work_left) ==
        Dist.Return (Output.native g.src g.alg g.kc g.ks chain w v n c)))
    (ensures (let cut = I.DriveAt st.world g.server o c r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) <=.
        value x rd (W.Live w) seen (F.reader r) cut)) =
  let Some cell = st.world.at g.server in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
  let cut = I.DriveAt st.world g.server o c r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next (W.Live w) rd)) cut in
  shadow g.client g.server x.blank st.world; stable g.client g.server x.blank st.world;
  let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = s.at g.server in
  let n = WS.offered_length o cell.pending in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
  let q = Output.native g.src g.alg g.kc g.ks chain w cell.local n c in
  let next = Output.successor w (Encrypted.write (Output.format w g.alg chain) w.transcript w.ticks c x.key x.iv) in
  let u = T.driven x.k st g.server cell n c work act q in
  Room.sealing g.src g.alg g.kc g.ks g.handle g.ingress chain w cell.local n c;
  Room.live g.src g.alg g.kc g.ks g.handle g.ingress next q;
  J.server_step g None rd next x.k x.b st cell o c q;
  deterministic x.b x.k x.adv st g.server cell o c r q;
  after_step x rd rd (W.Live w) next seen st act (Cut.Ran g.server cell input c work q) u;
  length_cons (Cut.Ran g.server cell input c work q) st.past u.past;
  smaller x r rd next seen u;
  let y = writer_config x in let pad = F.reader r - 3 in
  introduce forall d. Sel.choose y (M.Between d) == M.sample d with ();
  let run = WT.joined (Sel.choose y) z x.hash x.key x.iv pad (F.reader r) x.handler x.mac x.fin x.store seen () in
  writer_choose x; writer_smaller x rd next seen r u run.go;
  assert (y.client == g.client /\ y.server == g.server /\ y.blank == x.blank /\ y.k == x.k /\ y.b == x.b /\ y.a == x.adv);
  assert (z.client_state == rd /\ run.root == program x (F.reader r) z);
  Seal.selected g.src chain y g.kc g.ks x.i x.j x.hash st cell w z s sc o c r x.key x.iv x.handler x.mac x.fin x.store seen run;
  finish x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) (T.run x.b x.k x.adv r u)
    (R.run run.root x.handler x.store (x.mac x.fin) seen) (value x rd (W.Live w) seen (F.reader r) cut)

module Finished = Atlas.KeySchedule.ActivePairFinishedScore
module Production = Atlas.KeySchedule.ActivePairWriterFinishedRound
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module TW = Atlas.KeySchedule.ActiveTrafficWriter

let server_finished (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:Production.writer)
  (seen:list Mac.word) (r:nat) (st:T.state E.local) (o c:nat{case_at x r rd (W.Live w) seen st g.server o c}) :
  Lemma (requires (forall (n:nat{n < r}). selected x n) /\ TW.correct g.alg 3 x.tools.writer.finished /\
    (match st.world.at g.server with | None -> False | Some cell ->
     let n = Production.available o cell.pending in
     forall (v:E.local{v == cell.local /\ WS.aligned g.src g.alg g.kc g.ks w v /\ SF.enabled v.conn}).
       x.k.drive N.Server cell.local st.world.rng (Bytes.take n cell.pending) c (min x.b.per_drive st.world.work_left) ==
         Dist.Return (E.server_finished_write g.src v n c)))
    (ensures (let cut = I.DriveAt st.world g.server o c r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) <=.
        value x rd (W.Live w) seen (F.reader r) cut)) =
  let Some cell = st.world.at g.server in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
  let cut = I.DriveAt st.world g.server o c r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next (W.Live w) rd)) cut in
  shadow g.client g.server x.blank st.world; stable g.client g.server x.blank st.world;
  let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = s.at g.server in
  let n = Production.available o cell.pending in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
  Room.finish g.src g.alg g.kc g.ks g.handle g.ingress w cell.local n c;
  WS.finished g.src g.alg g.kc g.ks w cell.local;
  let q = E.server_finished_write g.src cell.local n c in
  let next = Production.progress w (SF.tag cell.local.conn) c in
  let u = T.driven x.k st g.server cell n c work act q in
  J.server_step g None rd next x.k x.b st cell o c q;
  deterministic x.b x.k x.adv st g.server cell o c r q;
  after_step x rd rd (W.Live w) next seen st act (Cut.Ran g.server cell input c work q) u;
  length_cons (Cut.Ran g.server cell input c work q) st.past u.past;
  WS.production g.client g.server g.src g.alg g.kc g.ks x.b x.k x.adv st s x.blank cell w o c r g.handle x.hash seen;
  let seen' = x.hash (W.finished_input w)::seen in
  smaller x r rd next seen' u;
  let pad = F.reader r-3 in
  introduce forall d. chooser x (M.Between d) == M.sample d with ();
  let run = WT.joined (chooser x) z x.hash x.key x.iv pad (F.reader r) x.handler x.mac x.fin x.store seen () in
  writer_smaller x rd next seen' r u run.go;
  assert (z.client_state == rd /\ run.root == program x (F.reader r) z);
  Finished.selected g.client g.server x.blank g.src g.alg g.kc g.ks w x.i x.j x.hash x.b x.k x.adv st s sc cell
    g.handle seen o c r z g.profile.width x.tools.parser x.tools.checks x.tools.opener x.tools.writer x.other
    x.mac x.key x.iv x.fin x.handler x.store run;
  finish x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) (T.run x.b x.k x.adv r u)
    (R.run run.root x.handler x.store (x.mac x.fin) seen) (value x rd (W.Live w) seen (F.reader r) cut)

module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module SignQ = Atlas.KeySchedule.ActiveServerSignQuantum
module Generated = Atlas.KeySchedule.ActivePairWriterSign
module SignRound = Atlas.KeySchedule.ActivePairWriterSigningRound
module SignScore = Atlas.KeySchedule.ActivePairSignScore

private let journal_score (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (win:T.state s -> GTot bool) (cut:D.boundary s) :
  Lemma (JS.continued b k a win cut == Atlas.KeySchedule.ActiveGhostScore.probability (D.resume b k a cut) win) = ()

private let after_server (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w pc:W.progress)
  (seen:list Mac.word) (st:T.state E.local{valid x rd w seen st})
  (cell:N.cell E.local{cell.side == N.Server}) (input:Bytes.bytes) (cap work:nat)
  (q:Sign.result (Bytes.length input) cap) (u:T.state E.local{Domain.ready x.k u /\ J.joint g None rd pc u /\
    u.past == Cut.Ran g.server cell input cap work q::st.past}) :
  Lemma (valid x rd pc seen u) =
  let tick = Cut.Ran g.server cell input cap work q in
  Later.carry g.server x.j g.handle seen st.past tick;
  Gate.fixed [P.tick E.project tick] (P.trace E.project st.past) x.i;
  assert (P.trace E.project u.past == P.tick E.project tick :: P.trace E.project st.past)

let server_sign (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.writer{w.phase == W.Sign /\ W.ready w})
  (chain:Flight.chain{match g.src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (seen:list Mac.word) (r:nat) (st:T.state E.local) (o c:nat{case_at x r rd (W.Live w) seen st g.server o c}) :
  Lemma (requires (forall (n:nat{n < r}). selected x n) /\ x.tools.writer.signer == g.src.signer /\
    (forall t. x.tools.writer.input t == Prefix.input_spec t) /\
    (match st.world.at g.server with | None -> False | Some cell ->
     let n = WS.offered_length o cell.pending in
     forall (v:Sign.endpoint{v == cell.local /\ Sign.ready v w.ticks g.src chain /\
       Bytes.length v.conn.cs_model.model_handshake.hs_transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit}).
       x.k.drive N.Server cell.local st.world.rng (Bytes.take n cell.pending) c (min x.b.per_drive st.world.work_left) ==
         Sign.native v w.ticks g.src chain n c (SignQ.concrete v.conn w.ticks n c)
           x.tools.writer.input (x.tools.writer.policy st.world.rng 32)))
    (ensures (let cut = I.DriveAt st.world g.server o c r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) <=.
        value x rd (W.Live w) seen (F.reader r) cut)) =
  let Some cell = st.world.at g.server in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
  let cut = I.DriveAt st.world g.server o c r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next (W.Live w) rd)) cut in
  shadow g.client g.server x.blank st.world; stable g.client g.server x.blank st.world;
  let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = s.at g.server in
  let n = WS.offered_length o cell.pending in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in
  let pad = F.reader r-3 in let y = writer_config x in
  introduce forall d. Sel.choose y (M.Between d) == M.sample d with ();
  let run = WT.joined (Sel.choose y) z x.hash x.key x.iv pad (F.reader r) x.handler x.mac x.fin x.store seen () in
  writer_choose x;
  assert (z.client_state == rd /\ run.root == program x (F.reader r) z);
  let one (q:Sign.result n c) (pc:W.progress) :
    Lemma (Generated.generated g.src w cell.local q pc /\ WS.continues g.src g.alg g.kc g.ks q pc ==>
      Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r
        (SignRound.committed x.b x.k st g.server cell o c q)
        (Schedule.score g.client g.server x.blank (fun cut -> R.run (run.go (M.Boundary (Bnd.server_next rd pc cut)))
          x.handler x.store (x.mac x.fin) seen))) =
    if Generated.generated g.src w cell.local q pc /\ WS.continues g.src g.alg g.kc g.ks q pc then (
      Room.signing g.src g.alg g.kc g.ks g.handle g.ingress chain w cell.local q pc;
      Room.live g.src g.alg g.kc g.ks g.handle g.ingress pc q;
      J.server_step g None rd pc x.k x.b st cell o c q;
      let u = SignRound.committed x.b x.k st g.server cell o c q in
      Domain.server x.b x.k st g.server cell o c q;
      length_cons (Cut.Ran g.server cell input c work q) st.past u.past;
      after_server x rd (W.Live w) pc seen st cell input c work q u;
      smaller x r rd pc seen u;
      writer_smaller x rd pc seen r u run.go) in
  FStar.Classical.forall_intro_2 one;
  assert (y.client == g.client /\ y.server == g.server /\ y.blank == x.blank /\ y.k == x.k /\ y.b == x.b /\ y.a == x.adv);
  SignScore.selected g.src y g.kc g.ks x.i x.j x.hash st cell w chain z s sc o c r x.key x.iv x.handler x.mac x.fin x.store seen run;
  let d = Sign.native cell.local w.ticks g.src chain n c (SignQ.concrete cell.local.conn w.ticks n c)
    x.tools.writer.input (x.tools.writer.policy st.world.rng 32) in
  SignRound.resume x.b x.k x.adv r st g.server cell o c x.hash x.i x.j d;
  let root = R.run run.root x.handler x.store (x.mac x.fin) seen in
  let expected = Atlas.KeySchedule.ActiveGhostScore.expect d (SignRound.score x.b x.k x.adv r st g.server cell o c x.hash x.i x.j) in
  assert (y.tools == x.tools.writer);
  assert (expected <=. root);
  assert (root == value x rd (W.Live w) seen (F.reader r) cut);
  journal_score x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r);
  assert (JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) == expected)

module Tail = Atlas.KeySchedule.ActivePairTailScore
module TailSteps = Atlas.KeySchedule.ActivePairServerTailSteps
module Decoder = Atlas.KeySchedule.RecordRead
module Builder = Atlas.KeySchedule.Finished
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module Enc = Atlas.KeySchedule.Encoding

private let tail_post (g:J.issued) (pc:W.progress) (#n #c:nat) (q:N.quantum E.local N.Server n c) :
  Lemma (requires (match pc with | W.Closed -> q.outcome <> N.Running
    | W.AwaitClient t -> q.outcome == N.Running /\ TailSteps.aligned g.alg g.kc t q.local' | _ -> False))
    (ensures Room.running g.src g.alg g.kc g.ks g.handle g.ingress pc q) =
  match pc with | W.Closed | W.AwaitClient _ -> () | _ -> false_elim ()

let server_tail (#g:J.issued) (#db:Type0) (x:context g db) (rd:V.result) (w:W.progress{not (W.Live? w)})
  (decoder:Decoder.message_decoder{Decoder.message_realizes Atlas.KeySchedule.ActiveServerInput.capacity g.alg 0 decoder})
  (builder:Builder.builder{Builder.realizes Atlas.KeySchedule.ActiveTranscriptBounds.limit builder})
  (hist:RT.trace) (net app:Bytes.bytes) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r rd w seen st g.server o c}) :
  Lemma (requires (forall (n:nat{n < r}). selected x n) /\
    (forall (z:Bnd.boundary E.local). x.other z == Turns.server_tail g.client z (W.tail_schedule g.client g.server
      x.blank x.b x.k x.adv g.profile.width (FStar.SizeT.v g.profile.other) g.ingress decoder builder (Enc.encode g.kc) z.server_state z.cut)) /\
    (match st.world.at g.server,W.tail_cursor g.ingress w with | Some cell,Some v ->
      let input = Bytes.take (min o (Bytes.length cell.N.pending)) cell.N.pending in
      (forall (ep:E.local{ep == cell.N.local /\ TailSteps.aligned g.alg g.kc v ep}).
        x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) ==
        Dist.Return (TailSteps.native g.alg g.kc v ep hist input c g.profile.width g.profile.other net app)) | _ -> True))
    (ensures (let cut = I.DriveAt st.world g.server o c r in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) <=.
        value x rd w seen (F.reader r) cut)) =
  let Some cell = st.world.at g.server in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress w) st st cell;
  let Some v = W.tail_cursor g.ingress w in
  let cut = I.DriveAt st.world g.server o c r in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w rd)) cut in
  shadow g.client g.server x.blank st.world; stable g.client g.server x.blank st.world;
  let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in
  let n = WS.offered_length o cell.pending in let input = Bytes.take n cell.pending in
  let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
  let q = TailSteps.native g.alg g.kc v cell.local hist input c g.profile.width g.profile.other net app in
  let u = T.driven x.k st g.server cell n c work act q in
  Domain.server x.b x.k st g.server cell o c q;
  deterministic x.b x.k x.adv st g.server cell o c r q;
  let y = writer_config x in let pad = F.reader r-3 in
  let run = WT.joined_single (Sel.choose y) z x.hash x.key x.iv pad (F.reader r) x.handler x.mac x.fin x.store seen in
  writer_choose x;
  assert (z.client_state == rd /\ run.start == program x (F.reader r) z);
  let one (pc:W.progress) : Lemma (requires (match pc with | W.Closed -> q.outcome <> N.Running
    | W.AwaitClient t -> q.outcome == N.Running /\ TailSteps.aligned g.alg g.kc t q.local' | _ -> False))
    (ensures Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r u
      (Schedule.score g.client g.server x.blank (fun cut -> R.run (run.next (Tail.resume z pc cut))
        x.handler x.store (x.mac x.fin) seen))) =
    tail_post g pc q;
    J.server_step g None rd pc x.k x.b st cell o c q;
    after_server x rd w pc seen st cell input c work q u;
    length_cons (Cut.Ran g.server cell input c work q) st.past u.past;
    smaller x r rd pc seen u;
    writer_smaller x rd pc seen r u run.next;
    introduce forall (cut:I.boundary E.local). Tail.resume #g.client z pc cut == M.Boundary (Bnd.server_next rd pc cut) with () in
  introduce forall pc. Tail.successor g.alg g.kc q pc ==>
    Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r u
      (Schedule.score g.client g.server x.blank (fun cut -> R.run (run.next (Tail.resume z pc cut))
        x.handler x.store (x.mac x.fin) seen)) with introduce _ ==> _ with
          (match pc with | W.Closed | W.AwaitClient _ -> one pc | _ -> false_elim ());
  assert (y.client == g.client /\ y.server == g.server /\ y.blank == x.blank /\ y.k == x.k /\ y.b == x.b /\ y.a == x.adv);
  Tail.selected y g.ingress g.profile.other g.kc decoder builder x.i x.j x.hash st cell z v s o c r hist net app
    x.key x.iv x.handler x.mac x.fin x.store seen run;
  finish x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (D.DriveAt st g.server o c r) (T.run x.b x.k x.adv r u)
    (R.run run.start x.handler x.store (x.mac x.fin) seen) (value x rd w seen (F.reader r) cut)
