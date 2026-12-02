module Atlas.KeySchedule.ActivePairPendingKeys

#set-options "--z3rlimit_factor 4"

open FStar.Real
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module Installed = Atlas.KeySchedule.ActivePairInstalledKernel
module J = Atlas.KeySchedule.ActivePairJointState
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Pos = Atlas.KeySchedule.ActivePairPositions
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Journal = Atlas.KeySchedule.ActivePairJournalCut
module Cut = Atlas.KeySchedule.ActiveCut
module Entry = Atlas.KeySchedule.ActivePairJointEntry
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Gate = Atlas.KeySchedule.ActivePairGate
module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module I = Atlas.KeySchedule.ActivePairInterleaving
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairWriterState
module S = Atlas.KeySchedule.ActivePairClientSetup
module Keys = Atlas.KeySchedule.ActivePairSetupInstall
module Dispatch = Atlas.KeySchedule.ActiveClientKeyDispatch
module X = Atlas.KeySchedule.X25519
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Mac = Atlas.KeySchedule.ActiveFinished
module D = SSProve.Distribution
module L = FStar.List.Tot

let valid (#g:J.issued) (#db:Type0) (x:A.context g db) (pc:S.cursor) (old:V.result) (w:W.progress)
  (seen:list Mac.word) (st:T.state E.local) =
  J.joint g (Some pc) old w st /\ Domain.ready x.k st /\ x.j < L.length st.past /\
  Pos.start g.client x.i (Trace.trace E.project st.past) == Some x.start /\
  Hist.covered g.handle st.past seen /\ Peer.issued g.server x.j g.handle (Trace.trace E.project st.past)

let promoted (#g:J.issued) (#db:Type0) (x:A.context g db) (rd old:V.result) (w:W.progress)
  (seen:list Mac.word) (st:T.state E.local{valid x (S.Installed rd) old w seen st}) :
  Lemma (A.valid x rd w seen st) =
  match Journal.last g.client st with | Some (N.Client,_,_,_) -> () | _ -> false_elim ()

let case_at (#g:J.issued) (#db:Type0) (x:A.context g db) (r:nat) (pc:S.cursor) (old:V.result) (w:W.progress)
  (seen:list Mac.word) (st:T.state E.local) (id:N.sid) (o c:nat) =
  valid x pc old w seen st /\ Await.waiting g.client x.i x.j st /\ L.length st.past+1+r <= x.b.actions /\
  I.target (Mask.pair g.client g.server) st.world (N.Drive id o c)

let next_at (#g:J.issued) (#db:Type0) (x:A.context g db) (pc:S.cursor) (old:V.result) (w:W.progress)
  (seen:list Mac.word) (fuel:nat)
  (post:T.state E.local{valid x pc old w seen post /\ L.length post.past+fuel <= x.b.actions})
  (st:T.state E.local) (id:N.sid) (o c r:nat) :
  Lemma (requires (let z = Journal.DriveAt st id o c r in
    Cut.branch (Journal.until (Mask.pair g.client g.server) x.b x.k x.adv fuel post) z /\
    Later.facts g.client g.server x.j g.handle seen fuel post z /\ Await.waiting g.client x.i x.j st))
    (ensures case_at x r pc old w seen st id o c) =
  Entry.later g (Some pc) old w x.b x.k x.adv x.i x.j x.start seen fuel post st id o c r

let checked_step (#g:J.issued) (#db:Type0) (x:A.context g db) (pre pc:S.cursor)
  (old:V.result) (w w':W.progress) (seen:list Mac.word) (st:T.state E.local{valid x pre old w seen st})
  (tick:Cut.tick E.local) (act:N.action)
  (u:T.state E.local{u.past == tick::st.past /\ T.step x.b x.k st act == D.Return u /\ J.joint g (Some pc) old w' u}) :
  Lemma (valid x pc old w' seen u /\ L.length u.past == 1 + L.length st.past) =
  Domain.step x.b x.k st act;
  Gate.fixed [Trace.tick E.project tick] (Trace.trace E.project st.past) x.i;
  Later.carry g.server x.j g.handle seen st.past tick

let keys (#g:J.issued) (#db:Type0) (x:A.context g db) (f:X.functions{X.realizes f})
  (phase:S.phase{phase <> S.Derive}) (ticks:pos) (physical:B.bytes) (ahead:V.pending)
  (old:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r (S.Keys phase ticks physical ahead) old w seen st g.client o c})
  (hist:RT.trace) (net:B.bytes) :
  Ghost (N.quantum E.local N.Client (min o (B.length (Some?.v (st.world.at g.client)).pending)) c)
    (requires (let ep = (Some?.v (st.world.at g.client)).local in let fifo = (Some?.v (st.world.at g.client)).pending in
      let n = min o (B.length fifo) in
      forall (op:Dispatch.op). Dispatch.select ep == Some op /\ Dispatch.enabled ep net op ==>
        x.k.drive N.Client ep st.world.rng (B.take n fifo) c (min x.b.per_drive st.world.work_left) ==
          D.Return (Dispatch.drive f ep net op hist n c)))
    (ensures fun q ->
      let cell = Some?.v (st.world.at g.client) in let n = min o (B.length cell.pending) in
      cell.side == N.Client /\ cell.live /\ c <= st.world.output_left /\
      (let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.client o c in
       let u = T.driven x.k st g.client cell n c work act q in
       let pc,status = S.key_next g.profile.cfg g.raw phase ticks physical ahead in
       x.k.drive N.Client cell.local st.world.rng (B.take n cell.pending) c work == D.Return q /\
       q.outcome == status /\ q.draws == [] /\ q.emitted == B.empty /\ q.consumed == 0 /\ q.milestones == [] /\
       valid x pc old w seen u /\ L.length u.past+r <= x.b.actions)) =
  let Some cell = st.world.at g.client in let ep = cell.local in
  let pre = S.Keys phase ticks physical ahead in J.client_selected g (Some pre) old st cell;
  let origin = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_state
    (fun s -> J.origin g s /\ Keys.aligned s phase ticks physical ahead ep) in
  let n = min o (B.length cell.pending) in let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.client o c in
  Dispatch.installed f g.profile.cfg g.raw origin phase ticks ep net hist n c;
  let Some op = Dispatch.select ep in
  let q = Keys.run g.profile.cfg g.raw origin phase ticks physical ahead ep hist net n c in
  assert (x.k.drive N.Client ep st.world.rng (B.take n cell.pending) c work == D.Return q);
  Dispatch.resume f g.profile.cfg g.raw origin phase ticks x.b x.k x.adv st g.client cell o c r net hist;
  let u = T.driven x.k st g.client cell n c work act q in
  let pc,status = S.key_next g.profile.cfg g.raw phase ticks physical ahead in
  J.key_successor g origin old phase ticks physical ahead q.local';
  (match phase with | S.Probe -> () | S.DrainKeys _ -> if ticks = 1 then () | S.Install _ -> () | S.Derive -> false_elim ());
  J.client_step g (Some pc) old w x.k x.b st cell o c q;
  checked_step x pre pc old w w seen st (Cut.Ran g.client cell (B.take n cell.pending) c work q) act u; q

module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Ans = Atlas.KeySchedule.ActivePairIdealReads
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Checked = Atlas.KeySchedule.ActivePairCheckedMachine
module Bnd = Atlas.KeySchedule.ActivePairFlightBoundary
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module JS = Atlas.KeySchedule.ActivePairJournalScore
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Run = Atlas.KeySchedule.ActiveTargetInteraction
module F = Atlas.KeySchedule.ActivePairRoundFuel
module Score = Atlas.KeySchedule.ActivePairPendingScore
module SZ = FStar.SizeT

noeq type online (g:J.issued) = {
  tools:Installed.tools g; prior:Prefix.local;
  plan:p:Plan.plan{p.server == g.server /\ CS.aead_alg_of_cipher_suite p.header.suite == g.alg};
  out:h:Hello.receipt{Some? h.issued /\ snd (Some?.v h.issued) == g.raw};
  nodes:n:Nodes.nodes{Sc.server n == g.handle}; kc:Ans.answer
}

let underlying (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) =
  let p = g.profile in let plan = y.plan in
  let tail = Online.tail g.client x.blank x.b x.k x.adv p.width plan (SZ.v p.other) y.tools.decoder y.tools.builder in
  Checked.flight g.client g.server x.blank x.b x.k x.adv (Prefix.prior p.cfg y.prior) plan.ticks plan.weight
    plan.build plan.ready plan.room p.width x.tools.parser x.tools.checks x.tools.opener x.tools.writer tail plan.cut

let wraps (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) =
  let p = g.profile in Online.finish g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width
    y.prior y.plan (SZ.v p.other) y.tools.decoder y.tools.builder x.tools

let canonical (#g:J.issued) (#db:Type0) (x:A.context g db) (old:V.result) (w:W.progress) (cut:I.boundary E.local) =
  Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w old)) cut

let dispatch (#g:J.issued) (#db:Type0) (x:A.context g db) (f:X.functions{X.realizes f}) (st:T.state E.local)
  (o c:nat) (hist:RT.trace) (net:B.bytes) =
  match st.world.at g.client with | None -> False | Some cell ->
    let n = min o (B.length cell.pending) in
    forall (op:Dispatch.op). Dispatch.select cell.local == Some op /\ Dispatch.enabled cell.local net op ==>
      x.k.drive N.Client cell.local st.world.rng (B.take n cell.pending) c (min x.b.per_drive st.world.work_left) ==
        D.Return (Dispatch.drive f cell.local net op hist n c)

let probe (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g)
  (f:X.functions{X.realizes f}) (ticks:pos) (physical:B.bytes) (ahead:V.pending)
  (old:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r (S.Keys S.Probe ticks physical ahead) old w seen st g.client o c})
  (hist:RT.trace) (net:B.bytes) (turns:nat{F.reader r <= turns}) :
  Lemma (requires dispatch x f st o c hist net /\ (forall (n:nat{n < r}). A.selected x n) /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures (match wraps x y with | None -> True | Some flight ->
      let pc = S.Keys S.Probe ticks physical ahead in let z = canonical x old w (I.DriveAt st.world g.client o c r) in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.client o c r) <=.
        R.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns
          (Online.pending pc (Checked.retain y.kc (M.Boundary z)))) x.handler x.store (x.mac x.fin) seen)) =
  match underlying x y with | None -> () | Some v ->
    let p = g.profile in let Some cell = st.world.at g.client in
    let q = keys x f S.Probe ticks physical ahead old w seen r st o c hist net in
    let post = T.driven x.k st g.client cell (min o (B.length cell.pending)) c (min x.b.per_drive st.world.work_left)
      (N.Drive g.client o c) q in
    let S.Installed rd,_ = S.key_next p.cfg g.raw S.Probe ticks physical ahead in
    promoted x rd old w seen post;
    let z = canonical x old w (I.DriveAt st.world g.client o c r) in
    let shadow = Mon.erase (Mask.table g.client g.server x.blank st.world) in
    A.shadow g.client g.server x.blank st.world;
    let flight = Online.wrap g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior v in
    assert (wraps x y == Some flight);
    Installed.resumed x y.tools y.prior y.plan y.out y.nodes y.kc rd z seen r post;
    Score.keys g.client g.server x.blank x.b x.k x.adv p y.prior v y.out y.nodes y.kc g.raw S.Probe ticks physical ahead
      x.i x.j st shadow cell o c r z q x.hash x.key x.iv x.handler x.mac x.fin x.store seen (F.reader r-3) turns

module Round = Atlas.KeySchedule.ActivePairSetupRound
module Schedule = Atlas.KeySchedule.ActivePairServerTailSchedule
module Turns = Atlas.KeySchedule.ActivePairSetupTurns

let bounded (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) (pc:S.cursor) (old:V.result)
  (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local) (sid:N.sid) (o c n:nat) =
    match wraps x y with | None -> True | Some flight ->
      let z = canonical x old w (I.DriveAt st.world sid o c r) in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) <=.
        R.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv n
          (Some pc,(y.kc,M.Boundary z))) x.handler x.store (x.mac x.fin) seen

let selected (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) (r:nat) =
  forall (pc:S.cursor) old w seen (st:T.state E.local) sid o c (n:nat{F.reader r <= n}).
    case_at x r pc old w seen st sid o c ==> bounded x y pc old w seen r st sid o c n

let resumed (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) (pc:S.cursor)
  (z:Bnd.boundary E.local) (seen:list Mac.word) (remaining:nat)
  (post:T.state E.local{valid x pc z.client_state z.server_state seen post /\ L.length post.past + remaining <= x.b.actions}) :
  Lemma (requires forall (r:nat{r < remaining}). selected x y r)
    (ensures (match wraps x y with | None -> True | Some flight ->
      let go = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader remaining-3) in
      Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash remaining post
        (Schedule.score g.client g.server x.blank (Round.value z y.kc go x.handler x.store (x.mac x.fin) seen pc)))) =
  match wraps x y with | None -> () | Some flight ->
    let mask = Mask.pair g.client g.server in let pad = F.reader remaining-3 in
    let go = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv pad in
    let score = Schedule.score g.client g.server x.blank (Round.value z y.kc go x.handler x.store (x.mac x.fin) seen pc) in
    introduce forall (st:T.state E.local) sid o c (r:nat{r < remaining}).
      Cut.branch (Journal.until mask x.b x.k x.adv remaining post) (Journal.DriveAt st sid o c r) /\
      Later.facts g.client g.server x.j g.handle seen remaining post (Journal.DriveAt st sid o c r) /\ Await.waiting g.client x.i x.j st ==>
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) <=. score (I.DriveAt st.world sid o c r)
      with introduce _ ==> _ with (
        next_at x pc z.client_state z.server_state seen remaining post st sid o c r;
        F.reader_next remaining r;
        assert (selected x y r);
        assert (bounded x y pc z.client_state z.server_state seen r st sid o c pad);
        let cut = I.DriveAt st.world sid o c r in
        let actual = canonical x z.client_state z.server_state cut in
        assert (JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) <=.
          R.run (go (Some pc,(y.kc,M.Boundary actual))) x.handler x.store (x.mac x.fin) seen);
        assert (Turns.resume #E.local #Ans.answer #g.client z y.kc pc (Schedule.visible g.client g.server x.blank cut) ==
          (Some pc,(y.kc,M.Boundary actual))))

let install_or_drain (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g)
  (f:X.functions{X.realizes f}) (phase:S.phase{S.Install? phase \/ S.DrainKeys? phase})
  (ticks:pos) (physical:B.bytes) (ahead:V.pending)
  (old:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r (S.Keys phase ticks physical ahead) old w seen st g.client o c})
  (hist:RT.trace) (net:B.bytes) (turns:nat{F.reader r <= turns}) :
  Lemma (requires dispatch x f st o c hist net /\ (forall (n:nat{n < r}). selected x y n))
    (ensures (match wraps x y with | None -> True | Some flight ->
      let pc = S.Keys phase ticks physical ahead in let z = canonical x old w (I.DriveAt st.world g.client o c r) in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.client o c r) <=.
        R.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns
          (Online.pending pc (Checked.retain y.kc (M.Boundary z)))) x.handler x.store (x.mac x.fin) seen)) =
  match underlying x y with | None -> () | Some v ->
    let p = g.profile in let Some cell = st.world.at g.client in
    let q = keys x f phase ticks physical ahead old w seen r st o c hist net in
    let post = T.driven x.k st g.client cell (min o (B.length cell.pending)) c (min x.b.per_drive st.world.work_left)
      (N.Drive g.client o c) q in
    let next,_ = S.key_next p.cfg g.raw phase ticks physical ahead in
    let z = canonical x old w (I.DriveAt st.world g.client o c r) in
    let shadow = Mon.erase (Mask.table g.client g.server x.blank st.world) in
    A.shadow g.client g.server x.blank st.world;
    let flight = Online.wrap g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior v in
    assert (wraps x y == Some flight);
    (if q.outcome = N.Running then resumed x y next z seen r post);
    Score.keys g.client g.server x.blank x.b x.k x.adv p y.prior v y.out y.nodes y.kc g.raw phase ticks physical ahead
      x.i x.j st shadow cell o c r z q x.hash x.key x.iv x.handler x.mac x.fin x.store seen (F.reader r-3) turns

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module OS = Atlas.KeySchedule.ActivePairOfferSteps
module O = Atlas.KeySchedule.ActivePairOfferCursor
module Offer = Atlas.KeySchedule.ActivePairSetupOffer
module Handle = Atlas.KeySchedule.ActiveFinishedInstall
module Enc = Atlas.KeySchedule.Encoding

let located (#g:J.issued) (#db:Type0) (x:A.context g db) (pc:S.cursor) (old:V.result)
  (w:W.progress) (seen:list Mac.word) (st:T.state E.local{valid x pc old w seen st}) (u v:nat) :
  Lemma (requires g.handle == Handle.address u v (Enc.from_bytes g.raw))
    (ensures Offer.located g.client g.server x.i x.j u v g.raw st) =
  let ts = Trace.trace E.project st.past in
  match Pos.at x.i ts with | Some (Cut.Ran _ _ _ _ _ _) -> () | _ -> false_elim ()

private let aligned_next (g:J.issued) (next:Prefix.local) (rd:V.result) (ep:E.local)
  (pc:S.cursor{S.resume g.raw next == Some pc}) (n:nat) :
  Lemma (requires U.aligned g.profile next ep /\ E.status ep.pc == N.Running)
    (ensures J.pending g pc rd ep /\ J.sequence (Some pc) rd n) =
  match next.progress with
  | Prefix.Prefix O.Closed -> false_elim ()
  | Prefix.Prefix (O.Live _ _ _) -> ()
  | Prefix.Received sh raw ticks _ ->
    introduce exists (v:Prefix.local). Prefix.Received? v.progress /\ U.aligned g.profile v ep /\ S.resume g.raw v == Some pc
      with next and ()

private let last_driven (#g:J.issued) (#db:Type0) (x:A.context g db) (st:T.state E.local)
  (o c:nat{c <= st.world.output_left})
  (cell:N.cell E.local{st.world.at g.client == Some cell /\ cell.side == N.Client /\ st.world.work_left > 0 /\ cell.live})
  (q:N.quantum E.local N.Client (min o (B.length cell.pending)) c) :
  Lemma (let post = T.driven x.k st g.client cell (min o (B.length cell.pending)) c
    (min x.b.per_drive st.world.work_left) (N.Drive g.client o c) q in
    Journal.last g.client post == Some (N.Client,cell.intended,q.local',q.outcome = N.Running)) = ()

let offer (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g)
  (u v:nat{g.handle == Handle.address u v (Enc.from_bytes g.raw)}) (pre:Prefix.local)
  (old:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r (S.Offer pre) old w seen st g.client o c}) (turns:nat{F.reader r <= turns}) :
  Lemma (requires U.dispatch g.profile x.k /\ (forall (n:nat{n < r}). selected x y n))
    (ensures (match wraps x y with | None -> True | Some flight ->
      let z = canonical x old w (I.DriveAt st.world g.client o c r) in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.client o c r) <=.
        R.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns
          (Online.pending (S.Offer pre) (Checked.retain y.kc (M.Boundary z)))) x.handler x.store (x.mac x.fin) seen)) =
  match underlying x y with | None -> () | Some base ->
    let p = g.profile in let Some cell = st.world.at g.client in let ep = cell.local in
    J.client_selected g (Some (S.Offer pre)) old st cell;
    let Prefix.Prefix (O.Live phase ticks start) = pre.progress in
    assert (pre == OS.live phase ticks start ep);
    located x (S.Offer pre) old w seen st u v;
    let z = canonical x old w (I.DriveAt st.world g.client o c r) in
    let shadow = Mon.erase (Mask.table g.client g.server x.blank st.world) in
    A.shadow g.client g.server x.blank st.world;
    let flight = Online.wrap g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior base in
    assert (wraps x y == Some flight);
    let go = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3) in
    let n = min o (B.length cell.pending) in let input = B.take n cell.pending in
    let work = min x.b.per_drive st.world.work_left in
    let q = OS.native p.cfg p.ser p.network phase ticks start ep p.parser p.clear [] input c p.width p.other p.net p.app in
    let act = N.Drive g.client o c in let post = T.driven x.k st g.client cell n c work act q in
    let test = Round.value z y.kc go x.handler x.store (x.mac x.fin) seen in
    let schedule = S.schedule g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width g.raw in
    Offer.round g.client g.server x.blank x.i x.j u v g.raw p x.b x.k x.adv x.hash st shadow cell phase ticks start o c r test;
    last_driven x st o c cell q;
    let transport () : Lemma (match schedule (S.Offer (OS.live phase ticks start cell.local)) z.cut with
      | None -> True | Some (pc,_) -> q.outcome == N.Running ==>
        Later.smaller_drives g.client g.server x.i x.j (Sc.server y.nodes) seen x.b x.k x.adv x.hash r post
          (Schedule.score g.client g.server x.blank (test pc))) =
     match schedule (S.Offer pre) z.cut with
     | None -> () | Some (pc,_) -> if q.outcome = N.Running then (
       let next = FStar.IndefiniteDescription.indefinite_description_ghost Prefix.local
         (fun a -> U.tracked g.client p a post /\ S.resume g.raw a == Some pc) in
       assert (Journal.last g.client post == Some (N.Client,cell.intended,q.local',true));
       aligned_next g next old q.local' pc (L.length st.past+1);
       J.client_step g (Some pc) old w x.k x.b st cell o c q;
       checked_step x (S.Offer pre) pc old w w seen st (Cut.Ran g.client cell input c work q) act post;
       resumed x y pc z seen r post) in
    transport ();
    Score.offer g.client g.server x.blank x.b p x.k x.adv y.prior base y.out y.nodes y.kc g.raw
      x.i x.j u v st shadow cell phase ticks start o c r z x.hash x.key x.iv x.handler x.mac x.fin x.store seen (F.reader r-3) turns

module Cr = TLS13.Crypto.Spec
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module DH = Atlas.KeySchedule.DH
module Mat = Atlas.KeySchedule.Derivations
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module SK = Atlas.KeySchedule.ActivePairServerInstall
module CK = Atlas.KeySchedule.ActivePairClientKeys
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Hdr = Atlas.KeySchedule.ActivePairHello
module Clock = Atlas.KeySchedule.ActiveClientClock
module Chain = Atlas.KeySchedule.ActiveSessionChain

let material (g:J.issued) (f:X.functions) (client server:Cr.x25519_private) =
  let u = DH.encode (f.public client) in let v = DH.encode (f.public server) in let t = Enc.from_bytes g.raw in
  let shared = f.shared client (f.public server) in
  Some? shared /\ g.handle == Handle.address u v t /\
  (let kc,ks = HK.answers (Nodes.make_nodes u v t t) (Mat.atlas (Some?.v shared) g.raw g.raw) in
   g.kc == SK.decode kc /\ g.ks == SK.decode ks)

let checkpoint (g:J.issued) (hs:CS.handshake_state) =
  Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some g.raw /\ CS.negotiated_aead_alg hs == g.alg

let refresh_material (g:J.issued) (f:X.functions{X.realizes f}) (client:Cr.x25519_private) (ticks:pos)
  (ep:Mix.endpoint g.src ticks{Hdr.classical ep.conn client /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (draw:B.bytes_of_len 128) (av cap:nat) :
  Lemma (requires (let out = Hello.native g.src ticks ep av cap (Some draw) in
    g.alg == CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite /\ Some? out.issued /\
    (let v,raw = Some?.v out.issued in let u = DH.encode (f.public client) in let t = Enc.from_bytes raw in
     let shared = f.shared client (f.public (Hello.exponent draw)) in
     g.raw == raw /\ g.handle == Handle.address u v t /\ Some? shared /\
     (let kc,ks = HK.answers (Nodes.make_nodes u v t t) (Mat.atlas (Some?.v shared) raw raw) in
      g.kc == SK.decode kc /\ g.ks == SK.decode ks))))
    (ensures material g f client (Hello.exponent draw) /\
      checkpoint g (Mix.issue g.src ticks ep av cap (Some draw)).local'.conn.cs_model.model_handshake) =
  Hello.agrees g.src ticks ep av cap f client (Hdr.builder (Hdr.header_of ep.conn)) (Some draw)

private let dh_success (g:J.issued) (origin:CS.connection_state{J.origin g origin}) (rd:V.result)
  (ticks:pos) (physical:B.bytes) (ahead:V.pending) (n c:nat)
  (q:N.quantum E.local N.Client n c{Keys.aligned origin (S.DrainKeys 0) ticks physical ahead q.local' /\
    q.outcome == E.status q.local'.pc}) :
  Lemma (q.outcome == N.Running /\ J.pending g (S.Keys (S.DrainKeys 0) ticks physical ahead) rd q.local') =
  assert (q.local'.pc == E.Client (Clock.Drain ticks));
  introduce exists (s:CS.connection_state). J.origin g s /\ Keys.aligned s (S.DrainKeys 0) ticks physical ahead q.local'
    with origin and ()

private let deterministic (#g:J.issued) (#db:Type0) (x:A.context g db) (st:T.state E.local)
  (o c:nat{c <= st.world.output_left})
  (cell:N.cell E.local{st.world.at g.client == Some cell /\ cell.side == N.Client /\ st.world.work_left > 0 /\ cell.live})
  (q:N.quantum E.local N.Client (min o (B.length cell.pending)) c) :
  Lemma (requires (let n = min o (B.length cell.pending) in x.k.drive N.Client cell.local st.world.rng
    (B.take n cell.pending) c (min x.b.per_drive st.world.work_left) == D.Return q))
    (ensures (let n = min o (B.length cell.pending) in let act = N.Drive g.client o c in
      T.step x.b x.k st act == D.Return (T.driven x.k st g.client cell n c (min x.b.per_drive st.world.work_left) act q))) =
  T.driven_step x.b x.k st g.client o c cell

let derive (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g)
  (f:X.functions{X.realizes f}) (client server:Cr.x25519_private{material g f client server})
  (hs:CS.handshake_state{checkpoint g hs}) (ticks:pos) (physical:B.bytes) (ahead:V.pending)
  (old:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r (S.Keys S.Derive ticks physical ahead) old w seen st g.client o c})
  (hist:RT.trace) (net:B.bytes) (turns:nat{F.reader r <= turns}) :
  Lemma (requires x.start.start_client_key_share_public == f.public client /\ x.start.start_client_key_share_private == Some client /\
    dispatch x f st o c hist net /\ (forall (n:nat{n < r}). selected x y n))
    (ensures (match wraps x y with | None -> True | Some flight ->
      let z = canonical x old w (I.DriveAt st.world g.client o c r) in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.client o c r) <=.
        R.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns
          (Online.pending (S.Keys S.Derive ticks physical ahead) (Checked.retain y.kc (M.Boundary z))))
          x.handler x.store (x.mac x.fin) seen)) =
  match underlying x y with | None -> () | Some base ->
    let p = g.profile in let pc = S.Keys S.Derive ticks physical ahead in
    let flight = Online.wrap g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior base in
    assert (wraps x y == Some flight);
    let z = canonical x old w (I.DriveAt st.world g.client o c r) in
    let charge = JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.client o c r) in
    let here = Online.pending pc (Checked.retain y.kc (M.Boundary z)) in
    R.range (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns here) x.handler x.store (x.mac x.fin) seen;
    if 0.0R <. charge then (
      let Some cell = st.world.at g.client in let ep = cell.local in
      J.client_selected g (Some pc) old st cell;
      let recv = FStar.IndefiniteDescription.indefinite_description_ghost Prefix.local
        (fun a -> Prefix.Received? a.progress /\ U.aligned p a ep /\ S.resume g.raw a == Some pc) in
      assert (Chain.slot st.world st.past g.client);
      assert (Journal.last g.client st == Some (N.Client,cell.intended,ep,true));
      located x pc old w seen st (DH.encode (f.public client)) (DH.encode (f.public server));
      let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o cell.pending in let work = min x.b.per_drive st.world.work_left in
      Offer.derive g.client g.server x.i x.j p g.raw f client server x.start recv x.hash x.b x.k x.adv r st hist net n c o;
      let Prefix.Received _ _ _ _ = recv.progress in
      Dispatch.derive f ticks ep net hist n c;
      let q = E.client_dh f ep hist net n c in let origin = q.local'.conn in
      Atlas.KeySchedule.ActiveFlightEncoding.hello_agreement origin.cs_model.model_handshake hs;
      assert (J.origin g origin);
      let next = S.Keys (S.DrainKeys 0) ticks physical ahead in
      assert (Keys.aligned origin (S.DrainKeys 0) ticks physical ahead q.local');
      dh_success g origin old ticks physical ahead n c q;
      let act = N.Drive g.client o c in let input = B.take n cell.pending in
      assert (x.k.drive N.Client ep st.world.rng input c work == D.Return q);
      deterministic x st o c cell q;
      let post = T.driven x.k st g.client cell n c work act q in
      J.client_step g (Some next) old w x.k x.b st cell o c q;
      checked_step x pc next old w w seen st (Cut.Ran g.client cell input c work q) act post;
      let shadow = Mon.erase (Mask.table g.client g.server x.blank st.world) in
      A.shadow g.client g.server x.blank st.world;
      resumed x y next z seen r post;
      Score.keys g.client g.server x.blank x.b x.k x.adv p y.prior base y.out y.nodes y.kc g.raw S.Derive ticks physical ahead
        x.i x.j st shadow cell o c r z q x.hash x.key x.iv x.handler x.mac x.fin x.store seen (F.reader r-3) turns)

let client (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) (f:X.functions{X.realizes f})
  (sk peer:Cr.x25519_private{material g f sk peer}) (hs:CS.handshake_state{checkpoint g hs})
  (pc:S.cursor) (old:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{case_at x r pc old w seen st g.client o c}) (turns:nat{F.reader r <= turns}) :
  Lemma (requires x.start.start_client_key_share_public == f.public sk /\ x.start.start_client_key_share_private == Some sk /\
    U.dispatch g.profile x.k /\ (S.Keys? pc ==> exists hist net. dispatch x f st o c hist net) /\
    (forall (n:nat{n < r}). selected x y n /\ A.selected x n) /\ A.selected x r /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures (match wraps x y with | None -> True | Some flight ->
      let z = canonical x old w (I.DriveAt st.world g.client o c r) in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.client o c r) <=.
        R.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns
          (Some pc,(y.kc,M.Boundary z))) x.handler x.store (x.mac x.fin) seen)) =
  match pc with
  | S.Offer pre -> offer x y (DH.encode (f.public sk)) (DH.encode (f.public peer)) pre old w seen r st o c turns
  | S.Closed ->
    let Some cell = st.world.at g.client in J.client_selected g (Some pc) old st cell
  | S.Installed rd ->
    promoted x rd old w seen st;
    Installed.handoff x y.tools y.prior y.plan y.out y.nodes y.kc rd old w seen st g.client o c r turns
  | S.Keys phase ticks physical ahead ->
    eliminate exists hist net. dispatch x f st o c hist net with (
      match phase with
      | S.Derive -> derive x y f sk peer hs ticks physical ahead old w seen r st o c hist net turns
      | S.Probe -> probe x y f ticks physical ahead old w seen r st o c hist net turns
      | S.Install _ | S.DrainKeys _ -> install_or_drain x y f phase ticks physical ahead old w seen r st o c hist net turns)

let closed (#g:J.issued) (#db:Type0) (x:A.context g db) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local) (sid:N.sid)
  (o c:nat{case_at x r S.Closed rd w seen st sid o c}) :
  Lemma (JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) == 0.0R) =
  let act = N.Drive sid o c in let d = T.follow x.b x.k st (T.run x.b x.k x.adv r) (Some act) in
  Domain.forced x.b x.k x.adv r st act;
  D.supported_mono d (Peer.extends_checked st) (Gate.extends st.past);
  Trace.last E.project g.client st.past;
  (match Journal.last g.client st with | Some (N.Client,_,_,_) -> () | _ -> false_elim ());
  Peer.closed_on g.client x.i x.j x.hash st d;
  assert (JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) ==
    Atlas.KeySchedule.ActiveGhostScore.probability d (Hit.hit x.hash (x.i,x.j))) by
    (FStar.Tactics.norm [delta_only [`%JS.continued;`%Journal.resume]; iota; zeta]; FStar.Tactics.smt ())

let server_step (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) (r:nat) =
  forall (pc:Score.pending) old w seen st o c (n:nat{F.reader r <= n}).
    case_at x r pc old w seen st g.server o c ==> bounded x y pc old w seen r st g.server o c n

let rec pending (#g:J.issued) (#db:Type0) (x:A.context g db) (y:online g) (f:X.functions{X.realizes f})
  (sk peer:Cr.x25519_private{material g f sk peer}) (hs:CS.handshake_state{checkpoint g hs}) (fuel:nat) :
  Lemma (requires x.start.start_client_key_share_public == f.public sk /\ x.start.start_client_key_share_private == Some sk /\
    U.dispatch g.profile x.k /\ (forall (r:nat{r <= fuel}). A.selected x r) /\
    (forall r pc old w seen st o c. r <= fuel /\ S.Keys? pc /\ case_at x r pc old w seen st g.client o c ==>
      (exists hist net. dispatch x f st o c hist net)) /\
    (forall (r:nat{r <= fuel}). (forall (n:nat{n < r}). selected x y n) ==> server_step x y r) /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures selected x y fuel) (decreases fuel) =
  introduce forall (r:nat{r < fuel}). selected x y r with (pending x y f sk peer hs r);
  assert (server_step x y fuel);
  let one (pc:S.cursor) old w seen st sid o c (n:nat{F.reader fuel <= n}) :
    Lemma (case_at x fuel pc old w seen st sid o c ==> bounded x y pc old w seen fuel st sid o c n) =
    introduce _ ==> _ with (
      assert (sid == g.client \/ sid == g.server);
      if sid = g.client then client x y f sk peer hs pc old w seen fuel st o c n else
      match pc with
      | S.Keys _ _ _ _ | S.Offer _ -> ()
      | S.Installed rd -> promoted x rd old w seen st;
        Installed.handoff x y.tools y.prior y.plan y.out y.nodes y.kc rd old w seen st sid o c fuel n
      | S.Closed ->
        closed x old w seen fuel st sid o c;
        match wraps x y with | None -> () | Some flight ->
          let z = canonical x old w (I.DriveAt st.world sid o c fuel) in
          R.range (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv n (Some pc,(y.kc,M.Boundary z)))
            x.handler x.store (x.mac x.fin) seen) in
  introduce forall (pc:S.cursor) old w seen (st:T.state E.local) sid o c (n:nat{F.reader fuel <= n}).
    case_at x fuel pc old w seen st sid o c ==> bounded x y pc old w seen fuel st sid o c n
    with (one pc old w seen st sid o c n)
