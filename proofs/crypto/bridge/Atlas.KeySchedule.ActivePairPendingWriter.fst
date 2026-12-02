module Atlas.KeySchedule.ActivePairPendingWriter

#set-options "--z3rlimit_factor 4"

module Domain = Atlas.KeySchedule.ActivePairContinuationDomain

open FStar.Real
module P = Atlas.KeySchedule.ActivePairPendingKeys
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module J = Atlas.KeySchedule.ActivePairJointState
module Score = Atlas.KeySchedule.ActivePairPendingScore
module R = Atlas.KeySchedule.ActiveFinishedRouter
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Run = Atlas.KeySchedule.ActiveTargetInteraction
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairWriterState
module Bnd = Atlas.KeySchedule.ActivePairFlightBoundary
module Wait = Atlas.KeySchedule.ActivePairServerTailSchedule
module Mac = Atlas.KeySchedule.ActiveFinished
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module M = Atlas.KeySchedule.ActivePairFlightMachine
module F = Atlas.KeySchedule.ActivePairRoundFuel
module L = FStar.List.Tot
module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Checked = Atlas.KeySchedule.ActivePairCheckedMachine
module I = Atlas.KeySchedule.ActivePairInterleaving
module H = Atlas.KeySchedule.ActivePairHelloGame
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Round = Atlas.KeySchedule.ActivePairSetupRound
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module Ans = Atlas.KeySchedule.ActivePairIdealReads
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT

let smaller (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (old:V.result) (next:W.progress) (seen:list Mac.word) (r:nat)
  (post:T.state E.local{P.valid x pc old next seen post /\ L.length post.past+r <= x.b.actions})
  (go:M.state E.local g.client -> R.program g.handle) :
  Lemma (requires (forall (n:nat{n < r}). P.selected x y n) /\
    (match P.wraps x y with | None -> False | Some flight ->
      forall m. go m == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3) (Online.pending pc (Checked.retain y.kc m))))
    (ensures Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r post
      (Wait.score g.client g.server x.blank (fun cut -> R.run (go (M.Boundary (Bnd.server_next old next cut)))
        x.handler x.store (x.mac x.fin) seen))) =
  let Some flight = P.wraps x y in
  let z = Bnd.server_next old next (I.Ended post.world) in
  P.resumed x y pc z seen r post;
  let run = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3) in
  let src = Wait.score g.client g.server x.blank (Round.value z y.kc run x.handler x.store (x.mac x.fin) seen pc) in
  let dst = Wait.score g.client g.server x.blank (fun cut -> R.run (go (M.Boundary (Bnd.server_next old next cut)))
    x.handler x.store (x.mac x.fin) seen) in
  let same (cut:I.boundary E.local) : Lemma (src cut == dst cut) =
    let v = Wait.visible g.client g.server x.blank cut in
    assert (Turns.resume #E.local #Ans.answer #g.client z y.kc pc v == Online.pending pc (Checked.retain y.kc (M.Boundary (Bnd.server_next old next v)))) in
  FStar.Classical.forall_intro same

module Room = Atlas.KeySchedule.ActivePairWriterRoom
module Inst = Atlas.KeySchedule.ActivePairWriterInstallRound
module WI = Atlas.KeySchedule.ActivePairInstallScore
module Steps = Atlas.KeySchedule.ActivePairWriterSteps
module Q = Atlas.KeySchedule.ActivePairWriterDispatch
module Kernel = Atlas.KeySchedule.ActivePairInstalledKernel
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Cut = Atlas.KeySchedule.ActiveCut
module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module WT = Atlas.KeySchedule.ActivePairWriterTurns
module JS = Atlas.KeySchedule.ActivePairJournalScore
module Journal = Atlas.KeySchedule.ActivePairJournalCut
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActiveGhostScore

let exec (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (z:Bnd.boundary E.local{not (Atlas.KeySchedule.ActivePairClientSetup.selected g.client z.cut)})
  (seen:list Mac.word) (r:nat) (turns:nat{F.reader r <= turns}) :
  Pure (WT.execution E.local db g.client g.handle g.alg (Sel.choose (A.writer_config x)) z x.hash x.key x.iv x.handler x.mac x.fin x.store seen)
    (requires Some? (P.underlying x y) /\ x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan
      (SZ.v g.profile.other) y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures fun run -> match P.wraps x y with | None -> False | Some flight ->
      (forall m. run.go m == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3) (Online.pending pc (Checked.retain y.kc m))) /\
      run.root == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns (Online.pending pc (Checked.retain y.kc (M.Boundary z)))) =
  let p = g.profile in let Some base = P.underlying x y in
  let tail = Online.tail g.client x.blank x.b x.k x.adv p.width y.plan (SZ.v p.other) y.tools.decoder y.tools.builder in
  assert (Sc.server y.nodes == g.handle);
  assert (Sel.choose (A.writer_config x) == A.chooser x) by
    (FStar.Tactics.norm [delta_only [`%A.writer_config; `%Sel.choose; `%A.chooser]; iota; zeta]; FStar.Tactics.trefl ());
  assert (A.chooser x == M.choose g.client g.server x.blank x.b x.k x.adv g.profile.width x.tools.parser x.tools.checks
    x.tools.opener x.tools.writer x.other) by (FStar.Tactics.trefl ());
  [@@FStar.Attributes.inline_let_vc] let flight = Online.wrap g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior base in
  assert (P.wraps x y == Some flight);
  let run = Score.execution g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width
    y.prior x.tools tail base pc y.out y.nodes y.kc z x.hash x.key x.iv (F.reader r-3) turns x.handler x.mac x.fin x.store seen in
  let go (m:M.state E.local g.client) = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3)
    (Online.pending pc (Checked.retain y.kc m)) in
  introduce forall (m:M.state E.local g.client). run.go m == go m with ();
  run

private let compare (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (win:T.state s -> GTot bool)
  (cut:Journal.boundary s) (law:D.dist (T.state s)) (bound:real) :
  Lemma (requires Journal.resume b k a cut == law /\ G.probability law win <=. bound)
    (ensures JS.continued b k a win cut <=. bound) = ()

let finish (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:W.progress) (seen:list Mac.word) (st:T.state E.local) (o c r turns:nat)
  (law:D.dist (T.state E.local)) (root:R.program g.handle) :
  Lemma (requires (let win = Hit.hit x.hash (x.i,x.j) in
    Journal.resume x.b x.k x.adv (Journal.DriveAt st g.server o c r) == law /\
    G.probability law win <=. R.run root x.handler x.store (x.mac x.fin) seen /\
    (match P.wraps x y with | None -> True | Some flight ->
      let z = P.canonical x rd w (I.DriveAt st.world g.server o c r) in
      root == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns (Online.pending pc (Checked.retain y.kc (M.Boundary z))))))
    (ensures P.bounded x y pc rd w seen r st g.server o c turns) =
  compare x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.server o c r) law (R.run root x.handler x.store (x.mac x.fin) seen);
  match P.wraps x y with | None -> () | Some flight ->
    let z = P.canonical x rd w (I.DriveAt st.world g.server o c r) in
    assert (Online.pending pc (Checked.retain y.kc (M.Boundary #E.local #g.client z)) ==
      (Some pc,(y.kc,M.Boundary z))) by (FStar.Tactics.trefl ())

let install (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:Inst.install) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{P.case_at x r pc rd (W.Live w) seen st g.server o c}) (i:Kernel.inputs) (turns:nat{F.reader r <= turns}) :
  Lemma (requires Kernel.agrees x y.tools /\ Kernel.dispatches x y.tools st o c i /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc /\ (forall (n:nat{n < r}). P.selected x y n))
    (ensures P.bounded x y pc rd (W.Live w) seen r st g.server o c turns) =
  match P.underlying x y with | None -> () | Some base ->
    let p = g.profile in let Some cell = st.world.at g.server in let ep = cell.local in
    Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
    Room.ready w;
    let cut = I.DriveAt st.world g.server o c r in let z = P.canonical x rd (W.Live w) cut in
    assert (Sc.server y.nodes == g.handle);
    assert (R.program (Sc.server y.nodes) == R.program g.handle);
    let run = exec x y pc z seen r turns in
    A.shadow g.client g.server x.blank st.world; A.stable g.client g.server x.blank st.world;
    let shadow = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = shadow.at g.server in
    let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in
    let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
    let policy = x.tools.writer.policy st.world.rng 32 in
    Q.flight g.src g.alg g.kc g.ks g.handle g.ingress w ep i.action y.tools.chain input c i.history p.width p.other
      i.net i.app x.tools.writer.input policy;
    let Some op = Q.select ep i.action in
    assert (x.k.drive N.Server ep st.world.rng input c work ==
      Q.drive g.src y.tools.chain ep op input c i.history p.width p.other i.net i.app x.tools.writer.input policy);
    Room.installing g.src g.alg g.kc g.ks g.handle g.ingress w ep n c;
    let q = E.server_install ep n c in let post = T.driven x.k st g.server cell n c work act q in
    let next = Inst.successor w in Steps.install g.src g.alg g.kc g.ks w ep n c;
    Room.live g.src g.alg g.kc g.ks g.handle g.ingress next q;
    J.server_step g (Some pc) rd next x.k x.b st cell o c q;
    A.deterministic x.b x.k x.adv st g.server cell o c r q;
    P.checked_step x pc pc rd (W.Live w) next seen st (Cut.Ran g.server cell input c work q) act post;
    smaller x y pc rd next seen r post run.go;
    let cfg = A.writer_config x in
    assert (cfg.client == g.client /\ cfg.server == g.server /\ cfg.b == x.b /\ cfg.k == x.k /\ cfg.a == x.adv /\ cfg.blank == x.blank);
    WI.selected cfg g.src g.kc g.ks w z x.i x.j x.hash st shadow sc cell o c r x.key x.iv x.handler x.mac x.fin x.store seen run;
    finish x y pc rd (W.Live w) seen st o c r turns (T.run x.b x.k x.adv r post) run.root

module Out = Atlas.KeySchedule.ActivePairWriterOutputRound
module Seal = Atlas.KeySchedule.ActivePairSealScore
module Encrypted = Atlas.KeySchedule.ActivePairEncryptedFlight
module Prod = Atlas.KeySchedule.ActivePairWriterFinishedRound
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module Finished = Atlas.KeySchedule.ActivePairFinishedScore

private let shadow_cell (#g:J.issued) (#db:Type0) (x:A.context g db) (world:N.world E.local)
  (cell:N.cell E.local{world.at g.server == Some cell /\ cell.live /\ cell.side == N.Server}) :
  Lemma (let s = Mon.erase (Mask.table g.client g.server x.blank world) in match s.at g.server with
    | None -> False | Some sc -> sc.live /\ sc.side == N.Server /\ sc.pending == cell.pending) = ()

let write (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:Out.writing) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{P.case_at x r pc rd (W.Live w) seen st g.server o c}) (i:Kernel.inputs) (turns:nat{F.reader r <= turns}) :
  Lemma (requires Kernel.agrees x y.tools /\ Kernel.dispatches x y.tools st o c i /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc /\ (forall (n:nat{n < r}). P.selected x y n))
    (ensures P.bounded x y pc rd (W.Live w) seen r st g.server o c turns) =
  match P.underlying x y with | None -> () | Some _ ->
    let p = g.profile in let Some cell = st.world.at g.server in let ep = cell.local in
    Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
    let cut = I.DriveAt st.world g.server o c r in let z = P.canonical x rd (W.Live w) cut in
    assert (Sc.server y.nodes == g.handle /\ R.program (Sc.server y.nodes) == R.program g.handle);
    let run = exec x y pc z seen r turns in
    A.shadow g.client g.server x.blank st.world; A.stable g.client g.server x.blank st.world;
    shadow_cell x st.world cell;
    let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = s.at g.server in
    let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in
    let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
    let chain = y.tools.chain in let policy = x.tools.writer.policy st.world.rng 32 in
    Q.flight g.src g.alg g.kc g.ks g.handle g.ingress w ep i.action chain input c i.history p.width p.other
      i.net i.app x.tools.writer.input policy;
    let Some op = Q.select ep i.action in
    assert (x.k.drive N.Server ep st.world.rng input c work ==
      Q.drive g.src chain ep op input c i.history p.width p.other i.net i.app x.tools.writer.input policy);
    let q = Out.native g.src g.alg g.kc g.ks chain w ep n c in
    let next = Out.successor w (Encrypted.write (Out.format w g.alg chain) w.transcript w.ticks c x.key x.iv) in
    let post = T.driven x.k st g.server cell n c work act q in
    Room.sealing g.src g.alg g.kc g.ks g.handle g.ingress chain w ep n c;
    Room.live g.src g.alg g.kc g.ks g.handle g.ingress next q;
    J.server_step g (Some pc) rd next x.k x.b st cell o c q;
    A.deterministic x.b x.k x.adv st g.server cell o c r q;
    P.checked_step x pc pc rd (W.Live w) next seen st (Cut.Ran g.server cell input c work q) act post;
    smaller x y pc rd next seen r post run.go;
    let cfg = A.writer_config x in
    assert (cfg.client == g.client /\ cfg.server == g.server /\ cfg.b == x.b /\ cfg.k == x.k /\ cfg.a == x.adv /\ cfg.blank == x.blank);
    Seal.selected g.src chain cfg g.kc g.ks x.i x.j x.hash st cell w z s sc o c r x.key x.iv x.handler x.mac x.fin x.store seen run;
    finish x y pc rd (W.Live w) seen st o c r turns (T.run x.b x.k x.adv r post) run.root

private let finish_dispatch (#g:J.issued) (#db:Type0) (x:A.context g db) (t:Kernel.tools g{Kernel.agrees x t})
  (w:Prod.writer) (st:T.state E.local) (o c:nat) (i:Kernel.inputs{Kernel.dispatches x t st o c i})
  (cell:N.cell E.local{st.world.at g.server == Some cell /\ Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w) cell.local}) :
  Lemma (let ep = cell.local in let n = Prod.available o cell.pending in let input = B.take n cell.pending in
    SF.enabled ep.conn /\ (let q = E.server_finished_write g.src ep n c in
      x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) == D.Return q /\
      Room.running g.src g.alg g.kc g.ks g.handle g.ingress (Prod.progress w (SF.tag ep.conn) c) q)) =
  let ep = cell.local in let n = Prod.available o cell.pending in let input = B.take n cell.pending in
  let p = g.profile in let fail = x.tools.writer.policy st.world.rng 32 in
  Q.flight g.src g.alg g.kc g.ks g.handle g.ingress w ep i.action t.chain input c i.history p.width p.other
    i.net i.app x.tools.writer.input fail;
  let Some op = Q.select ep i.action in
  assert (x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) ==
    Q.drive g.src t.chain ep op input c i.history p.width p.other i.net i.app x.tools.writer.input fail);
  Room.finish g.src g.alg g.kc g.ks g.handle g.ingress w ep n c

let finished (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:Prod.writer) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{P.case_at x r pc rd (W.Live w) seen st g.server o c}) (i:Kernel.inputs) (turns:nat{F.reader r <= turns}) :
  Lemma (requires Kernel.agrees x y.tools /\ Kernel.dispatches x y.tools st o c i /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc /\ (forall (n:nat{n < r}). P.selected x y n))
    (ensures P.bounded x y pc rd (W.Live w) seen r st g.server o c turns) =
  match P.underlying x y with | None -> () | Some _ ->
    let p = g.profile in let Some cell = st.world.at g.server in let ep = cell.local in
    Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
    let cut = I.DriveAt st.world g.server o c r in let z = P.canonical x rd (W.Live w) cut in
    assert (Sc.server y.nodes == g.handle /\ R.program (Sc.server y.nodes) == R.program g.handle);
    let run = exec x y pc z seen r turns in
    A.shadow g.client g.server x.blank st.world; A.stable g.client g.server x.blank st.world;
    shadow_cell x st.world cell;
    let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = s.at g.server in
    let n = Prod.available o cell.pending in let input = B.take n cell.pending in
    let work = min x.b.per_drive st.world.work_left in let act = N.Drive g.server o c in
    finish_dispatch x y.tools w st o c i cell;
    Steps.finished g.src g.alg g.kc g.ks w ep;
    let q = E.server_finished_write g.src ep n c in
    let next = Prod.progress w (SF.tag ep.conn) c in let post = T.driven x.k st g.server cell n c work act q in
    J.server_step g (Some pc) rd next x.k x.b st cell o c q;
    A.deterministic x.b x.k x.adv st g.server cell o c r q;
    P.checked_step x pc pc rd (W.Live w) next seen st (Cut.Ran g.server cell input c work q) act post;
    Steps.production g.client g.server g.src g.alg g.kc g.ks x.b x.k x.adv st s x.blank cell w o c r g.handle x.hash seen;
    smaller x y pc rd next (x.hash (W.finished_input w)::seen) r post run.go;
    Finished.selected g.client g.server x.blank g.src g.alg g.kc g.ks w x.i x.j x.hash x.b x.k x.adv st s sc cell
      g.handle seen o c r z p.width x.tools.parser x.tools.checks x.tools.opener x.tools.writer x.other
      x.mac x.key x.iv x.fin x.handler x.store run;
    finish x y pc rd (W.Live w) seen st o c r turns (T.run x.b x.k x.adv r post) run.root

module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module Gen = Atlas.KeySchedule.ActivePairWriterSign
module SR = Atlas.KeySchedule.ActivePairWriterSigningRound
module SS = Atlas.KeySchedule.ActivePairSignScore
module Gate = Atlas.KeySchedule.ActivePairGate
module Trace = Atlas.KeySchedule.ActiveTraceProjection

private let generated (#g:J.issued) (#db:Type0) (x:A.context g db) (pc:Score.pending) (rd:V.result)
  (w next:W.progress) (seen:list Mac.word) (st:T.state E.local{P.valid x pc rd w seen st})
  (cell:N.cell E.local{cell.side == N.Server}) (input:B.bytes) (c work:nat) (q:Sign.result (B.length input) c)
  (post:T.state E.local{Domain.ready x.k post /\ post.past == Cut.Ran g.server cell input c work q::st.past /\ J.joint g (Some pc) rd next post}) :
  Lemma (P.valid x pc rd next seen post /\ L.length post.past == L.length st.past+1) =
  let tick = Cut.Ran g.server cell input c work q in
  Later.carry g.server x.j g.handle seen st.past tick;
  Gate.fixed [Trace.tick E.project tick] (Trace.trace E.project st.past) x.i;
  assert (Trace.trace E.project post.past == Trace.tick E.project tick :: Trace.trace E.project st.past)

private let sign_dispatch (#g:J.issued) (#db:Type0) (x:A.context g db) (t:Kernel.tools g{Kernel.agrees x t})
  (w:W.writer{w.phase == W.Sign /\ W.ready w}) (st:T.state E.local) (o c:nat) (i:Kernel.inputs{Kernel.dispatches x t st o c i})
  (cell:N.cell E.local{st.world.at g.server == Some cell /\ Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w) cell.local}) :
  Lemma (let ep = cell.local in let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in
    Sign.ready ep w.ticks g.src t.chain /\ B.length ep.conn.cs_model.model_handshake.hs_transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) ==
      Sign.native ep w.ticks g.src t.chain n c (SQ.concrete ep.conn w.ticks n c) x.tools.writer.input (x.tools.writer.policy st.world.rng 32)) =
  let ep = cell.local in let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in
  let p = g.profile in let fail = x.tools.writer.policy st.world.rng 32 in
  Q.flight g.src g.alg g.kc g.ks g.handle g.ingress w ep i.action t.chain input c i.history p.width p.other
    i.net i.app x.tools.writer.input fail;
  let Some op = Q.select ep i.action in
  assert (x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) ==
    Q.drive g.src t.chain ep op input c i.history p.width p.other i.net i.app x.tools.writer.input fail);
  Gen.ready g.src g.alg g.kc g.ks w ep t.chain

let sign (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:W.writer{w.phase == W.Sign /\ W.ready w}) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{P.case_at x r pc rd (W.Live w) seen st g.server o c}) (i:Kernel.inputs) (turns:nat{F.reader r <= turns}) :
  Lemma (requires Kernel.agrees x y.tools /\ Kernel.dispatches x y.tools st o c i /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc /\ (forall (n:nat{n < r}). P.selected x y n))
    (ensures P.bounded x y pc rd (W.Live w) seen r st g.server o c turns) =
  match P.underlying x y with | None -> () | Some _ ->
    let p = g.profile in let Some cell = st.world.at g.server in let ep = cell.local in
    Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress (W.Live w)) st st cell;
    let z = P.canonical x rd (W.Live w) (I.DriveAt st.world g.server o c r) in
    assert (Sc.server y.nodes == g.handle /\ R.program (Sc.server y.nodes) == R.program g.handle);
    let run = exec x y pc z seen r turns in
    A.shadow g.client g.server x.blank st.world; A.stable g.client g.server x.blank st.world; shadow_cell x st.world cell;
    let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in let Some sc = s.at g.server in
    let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in let work = min x.b.per_drive st.world.work_left in
    let chain = y.tools.chain in let policy = x.tools.writer.policy st.world.rng 32 in
    sign_dispatch x y.tools w st o c i cell;
    let one (q:Sign.result n c) (next:W.progress) :
      Lemma (Gen.generated g.src w ep q next /\ Steps.continues g.src g.alg g.kc g.ks q next ==>
        Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r (SR.committed x.b x.k st g.server cell o c q)
          (Wait.score g.client g.server x.blank (fun cut -> R.run (run.go (M.Boundary (Bnd.server_next rd next cut)))
            x.handler x.store (x.mac x.fin) seen))) =
      introduce _ ==> _ with (
        Room.signing g.src g.alg g.kc g.ks g.handle g.ingress chain w ep q next;
        Room.live g.src g.alg g.kc g.ks g.handle g.ingress next q;
        J.server_step g (Some pc) rd next x.k x.b st cell o c q;
        let post = SR.committed x.b x.k st g.server cell o c q in
        Domain.server x.b x.k st g.server cell o c q;
        generated x pc rd (W.Live w) next seen st cell input c work q post;
        smaller x y pc rd next seen r post run.go) in
    FStar.Classical.forall_intro_2 one;
    let cfg = A.writer_config x in
    assert (cfg.client == g.client /\ cfg.server == g.server /\ cfg.b == x.b /\ cfg.k == x.k /\ cfg.a == x.adv /\ cfg.blank == x.blank);
    SS.selected g.src cfg g.kc g.ks x.i x.j x.hash st cell w chain z s sc o c r x.key x.iv x.handler x.mac x.fin x.store seen run;
    let d = Sign.native ep w.ticks g.src chain n c (SQ.concrete ep.conn w.ticks n c) x.tools.writer.input policy in
    SR.resume x.b x.k x.adv r st g.server cell o c x.hash x.i x.j d;
    let law = Journal.resume x.b x.k x.adv (Journal.DriveAt st g.server o c r) in
    finish x y pc rd (W.Live w) seen st o c r turns law run.root

module Tail = Atlas.KeySchedule.ActivePairTailScore
module TS = Atlas.KeySchedule.ActivePairServerTailSteps
module TC = Atlas.KeySchedule.ActivePairServerTail

private let single (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (z:Bnd.boundary E.local{not (Atlas.KeySchedule.ActivePairClientSetup.selected g.client z.cut)})
  (seen:list Mac.word) (r:nat) (turns:nat{F.reader r <= turns}) :
  Pure (WT.single E.local db g.client g.handle g.alg (Sel.choose (A.writer_config x)) z x.hash x.key x.iv x.handler x.mac x.fin x.store seen)
    (requires Some? (P.underlying x y) /\ x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan
      (SZ.v g.profile.other) y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures fun run -> match P.wraps x y with | None -> False | Some flight ->
      (forall m. run.next m == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3) (Online.pending pc (Checked.retain y.kc m))) /\
      run.start == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns (Online.pending pc (Checked.retain y.kc (M.Boundary z)))) =
  let p = g.profile in let Some base = P.underlying x y in
  let tail = Online.tail g.client x.blank x.b x.k x.adv p.width y.plan (SZ.v p.other) y.tools.decoder y.tools.builder in
  assert (Sc.server y.nodes == g.handle);
  assert (Sel.choose (A.writer_config x) == A.chooser x) by
    (FStar.Tactics.norm [delta_only [`%A.writer_config; `%Sel.choose; `%A.chooser]; iota; zeta]; FStar.Tactics.trefl ());
  assert (A.chooser x == M.choose g.client g.server x.blank x.b x.k x.adv g.profile.width x.tools.parser x.tools.checks
    x.tools.opener x.tools.writer x.other) by (FStar.Tactics.trefl ());
  [@@FStar.Attributes.inline_let_vc] let flight = Online.wrap g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior base in
  assert (P.wraps x y == Some flight);
  let run = Score.single g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width
    y.prior x.tools tail base pc y.out y.nodes y.kc z x.hash x.key x.iv (F.reader r-3) turns x.handler x.mac x.fin x.store seen in
  introduce forall (m:M.state E.local g.client). run.next m == Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (F.reader r-3)
    (Online.pending pc (Checked.retain y.kc m)) with ();
  run

private let tail_post (g:J.issued) (next:W.progress) (#n #c:nat) (q:N.quantum E.local N.Server n c) :
  Lemma (requires Tail.successor g.alg g.kc q next)
    (ensures Room.running g.src g.alg g.kc g.ks g.handle g.ingress next q) =
  match next with | W.Closed | W.AwaitClient _ -> () | _ -> false_elim ()

let tail (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:W.progress{not (W.Live? w)}) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{P.case_at x r pc rd w seen st g.server o c}) (i:Kernel.inputs) (turns:nat{F.reader r <= turns}) :
  Lemma (requires Kernel.agrees x y.tools /\ Kernel.dispatches x y.tools st o c i /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc /\ (forall (n:nat{n < r}). P.selected x y n))
    (ensures P.bounded x y pc rd w seen r st g.server o c turns) =
  match P.underlying x y with | None -> () | Some _ ->
    let p = g.profile in let Some cell = st.world.at g.server in let ep = cell.local in
    Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress w) st st cell;
    let Some v = W.tail_cursor g.ingress w in
    let z = P.canonical x rd w (I.DriveAt st.world g.server o c r) in
    assert (Sc.server y.nodes == g.handle /\ R.program (Sc.server y.nodes) == R.program g.handle);
    let run = single x y pc z seen r turns in
    A.shadow g.client g.server x.blank st.world; A.stable g.client g.server x.blank st.world;
    let s = Mon.erase (Mask.table g.client g.server x.blank st.world) in
    let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in let work = min x.b.per_drive st.world.work_left in
    let act = N.Drive g.server o c in let policy = x.tools.writer.policy st.world.rng 32 in
    (match v.phase with | TC.Read | TC.Probe | TC.Install -> ());
    Q.after_finished g.src g.alg g.kc v ep i.action y.tools.chain input c i.history p.width p.other i.net i.app x.tools.writer.input policy;
    let Some op = Q.select ep i.action in
    assert (x.k.drive N.Server ep st.world.rng input c work ==
      Q.drive g.src y.tools.chain ep op input c i.history p.width p.other i.net i.app x.tools.writer.input policy);
    let q = TS.native g.alg g.kc v ep i.history input c p.width p.other i.net i.app in
    let post = T.driven x.k st g.server cell n c work act q in
    A.deterministic x.b x.k x.adv st g.server cell o c r q;
    let one (next:W.progress) : Lemma (Tail.successor g.alg g.kc q next ==>
      Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash r post
        (Wait.score g.client g.server x.blank (fun cut -> R.run (run.next (Tail.resume z next cut))
          x.handler x.store (x.mac x.fin) seen))) =
      introduce _ ==> _ with (
      tail_post g next q;
      J.server_step g (Some pc) rd next x.k x.b st cell o c q;
      P.checked_step x pc pc rd w next seen st (Cut.Ran g.server cell input c work q) act post;
      smaller x y pc rd next seen r post run.next;
      introduce forall (cut:I.boundary E.local). Tail.resume #g.client z next cut == M.Boundary (Bnd.server_next rd next cut) with ()) in
    FStar.Classical.forall_intro one;
    let cfg = A.writer_config x in
    assert (cfg.client == g.client /\ cfg.server == g.server /\ cfg.b == x.b /\ cfg.k == x.k /\ cfg.a == x.adv /\ cfg.blank == x.blank);
    Tail.selected cfg g.ingress p.other g.kc y.tools.decoder y.tools.builder x.i x.j x.hash st cell z v s o c r i.history i.net i.app
      x.key x.iv x.handler x.mac x.fin x.store seen run;
    finish x y pc rd w seen st o c r turns (T.run x.b x.k x.adv r post) run.start

let server (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (pc:Score.pending)
  (rd:V.result) (w:W.progress) (seen:list Mac.word) (r:nat) (st:T.state E.local)
  (o c:nat{P.case_at x r pc rd w seen st g.server o c}) (i:Kernel.inputs) (turns:nat{F.reader r <= turns}) :
  Lemma (requires Kernel.agrees x y.tools /\ Kernel.dispatches x y.tools st o c i /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc /\ (forall (n:nat{n < r}). P.selected x y n))
    (ensures P.bounded x y pc rd w seen r st g.server o c turns) =
  let Some cell = st.world.at g.server in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress w) st st cell;
  match w with
  | W.Live v -> Room.ready v;
    (match v.phase with
     | W.InstallWrite | W.InstallRead -> install x y pc rd v seen r st o c i turns
     | W.Certificate | W.CertificateVerify _ | W.Extensions -> write x y pc rd v seen r st o c i turns
     | W.Sign -> sign x y pc rd v seen r st o c i turns
     | W.Finished -> finished x y pc rd v seen r st o c i turns)
  | _ -> tail x y pc rd w seen r st o c i turns

module X = Atlas.KeySchedule.X25519
module Cr = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Parser = Atlas.KeySchedule.ActiveFragment
module In = Atlas.KeySchedule.ActiveClientIngress
module Sibling = Atlas.KeySchedule.ActiveSiblingRecords

let comparison (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (f:X.functions{X.realizes f})
  (sk peer:Cr.x25519_private{P.material g f sk peer}) (hs:CS.handshake_state{P.checkpoint g hs}) (fuel:nat) :
  Lemma (requires x.start.start_client_key_share_public == f.public sk /\ x.start.start_client_key_share_private == Some sk /\
    U.dispatch g.profile x.k /\ Kernel.agrees x y.tools /\ Parser.parses 16640 x.tools.parser /\
    (forall seq. seq <= x.b.actions ==> x.tools.opener seq == Sibling.open_record g.alg seq In.capacity) /\
    (forall r rd w seen st o c. r <= fuel /\ A.case_at x r rd w seen st g.client o c ==> (exists v. A.dispatches x st o c v)) /\
    (forall r rd w seen st o c. r <= fuel /\ A.case_at x r rd w seen st g.server o c ==> (exists i. Kernel.dispatches x y.tools st o c i)) /\
    (forall r pc rd w seen st o c. r <= fuel /\ Setup.Keys? pc /\ P.case_at x r pc rd w seen st g.client o c ==>
      (exists hist net. P.dispatch x f st o c hist net)) /\
    (forall r (pc:Score.pending) rd w seen st o c. r <= fuel /\ P.case_at x r pc rd w seen st g.server o c ==>
      (exists i. Kernel.dispatches x y.tools st o c i)) /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures P.selected x y fuel) =
  introduce forall (n:nat{n <= fuel}). A.selected x n with (Kernel.comparison x y.tools n);
  introduce forall (r:nat{r <= fuel}). (forall (n:nat{n < r}). P.selected x y n) ==> P.server_step x y r
  with introduce _ ==> _ with (
    introduce forall (pc:Score.pending) rd w seen st o c (n:nat{F.reader r <= n}).
      P.case_at x r pc rd w seen st g.server o c ==> P.bounded x y pc rd w seen r st g.server o c n
    with introduce _ ==> _ with (
      assert (exists i. Kernel.dispatches x y.tools st o c i);
      eliminate exists i. Kernel.dispatches x y.tools st o c i with (server x y pc rd w seen r st o c i n)));
  P.pending x y f sk peer hs fuel

module Mid = Atlas.KeySchedule.ActivePairOnlineEntryScore
module Start = Atlas.KeySchedule.ActivePairStartScore
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Prefix = Atlas.KeySchedule.ActivePairOfferWait

let entry (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g)
  (remaining:nat) (turns:pos{F.reader remaining <= turns})
  (post:T.state E.local{P.valid x (Setup.initial y.out y.prior) (Prefix.prior g.profile.cfg y.prior)
    (Bnd.after_hello y.plan.ticks y.out) [] post /\ L.length post.past+remaining <= x.b.actions}) :
  Lemma (requires forall (r:nat{r < remaining}). P.selected x y r)
    (ensures (match P.wraps x y with | None -> True | Some flight ->
      let go = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (turns-1) in
      let test = Mid.value #g.client #db #y.nodes (Setup.initial y.out y.prior) y.kc go x.handler x.store (x.mac x.fin) [] in
      D.supported (Journal.until (Mask.pair g.client g.server) x.b x.k x.adv remaining post)
        (Await.drive g.client x.i x.j x.b x.k x.adv x.hash
          (Start.score g.client g.server x.blank (Prefix.prior g.profile.cfg y.prior) y.plan.ticks y.out test)))) =
  match P.wraps x y with | None -> () | Some flight ->
    let pc = Setup.initial y.out y.prior in let rd = Prefix.prior g.profile.cfg y.prior in let w = Bnd.after_hello y.plan.ticks y.out in
    let go = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (turns-1) in
    let test = Mid.value #g.client #db #y.nodes pc y.kc go x.handler x.store (x.mac x.fin) [] in
    let score = Start.score g.client g.server x.blank rd y.plan.ticks y.out test in
    let mask = Mask.pair g.client g.server in
    introduce forall (st:T.state E.local) sid o c (r:nat{r < remaining}).
      Cut.branch (Journal.until mask x.b x.k x.adv remaining post) (Journal.DriveAt st sid o c r) /\
      Later.facts g.client g.server x.j g.handle [] remaining post (Journal.DriveAt st sid o c r) /\ Await.waiting g.client x.i x.j st ==>
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) <=. score (I.DriveAt st.world sid o c r)
    with introduce _ ==> _ with (
      P.next_at x pc rd w [] remaining post st sid o c r;
      F.reader_next remaining r;
      assert (P.selected x y r);
      assert (P.bounded x y pc rd w [] r st sid o c (turns-1));
      let cut = I.DriveAt st.world sid o c r in
      assert (P.canonical x rd w cut == Bnd.initial_boundary g.client g.server x.blank rd y.plan.ticks y.out cut));
    Later.recursive g.client g.server x.i x.j g.handle [] x.b x.k x.adv x.hash remaining post score

module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Pos = Atlas.KeySchedule.ActivePairPositions
module Addr = Atlas.KeySchedule.ActiveReportHandle
module Hdr = Atlas.KeySchedule.ActivePairHello
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Handle = Atlas.KeySchedule.ActiveFinishedInstall
module HR = Atlas.KeySchedule.ActiveHelloReceipt

private let issue_tick (server:N.sid) (cell:N.cell E.local{cell.side == N.Server}) (input:B.bytes) (c work:nat)
  (q:N.quantum E.local N.Server (B.length input) c) (h:Handle.handle) (past:list (Cut.tick E.local))
  (post:T.state E.local{post.past == Cut.Ran server cell input c work q :: past}) :
  Lemma (requires None? cell.local.conn.cs_model.model_handshake.hs_server_hello /\ Addr.address q.local'.conn.cs_model.model_handshake == Some h)
    (ensures (let t = Trace.tick E.project (Cut.Ran server cell input c work q) in
      Trace.trace E.project post.past == t :: Trace.trace E.project past /\
      Peer.issued server (L.length past) h (Trace.trace E.project post.past) /\ L.length post.past == L.length past+1)) =
  let t = Trace.tick E.project (Cut.Ran server cell input c work q) in
  assert (HR.emitted t == Some {HR.handle=h;side=N.Server;sid=server});
  Trace.logs E.project past

private let start_tick (client:N.sid) (i:nat) (start:CS.handshake_start) (st:T.state E.local{Peer.checked st /\
  i < L.length st.past /\ Pos.start client i (Trace.trace E.project st.past) == Some start})
  (server:N.sid) (cell:N.cell E.local{cell.side == N.Server}) (input:B.bytes) (c work:nat)
  (q:N.quantum E.local N.Server (B.length input) c)
  (post:T.state E.local{post.past == Cut.Ran server cell input c work q :: st.past}) :
  Lemma (Peer.checked post /\ Pos.start client i (Trace.trace E.project post.past) == Some start) =
  let t = Trace.tick E.project (Cut.Ran server cell input c work q) in let ts = Trace.trace E.project st.past in
  assert (Trace.trace E.project post.past == t::ts);
  Trace.logs E.project st.past; Gate.fixed [t] ts i

private let initial_valid (#g:J.issued) (#db:Type0) (x:A.context g db) (pc:Setup.cursor) (rd:V.result) (w:W.progress)
  (st:T.state E.local{J.joint g (Some pc) rd w st /\ Domain.ready x.k st /\ x.j < L.length st.past /\
    Pos.start g.client x.i (Trace.trace E.project st.past) == Some x.start /\
    Peer.issued g.server x.j g.handle (Trace.trace E.project st.past)}) :
  Lemma (P.valid x pc rd w [] st) = ()

let issued_history (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (f:X.functions{X.realizes f})
  (sk:Cr.x25519_private) (st:T.state E.local{Domain.ready x.k st /\ L.length st.past == x.j /\
    Pos.start g.client x.i (Trace.trace E.project st.past) == Some x.start})
  (cell:N.cell E.local{st.world.at g.server == Some cell /\ cell.side == N.Server /\ cell.live})
  (ep:Mix.endpoint g.src y.plan.ticks{ep == cell.local /\ Hdr.classical ep.conn sk /\
    not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (o:nat) (c:nat{c <= st.world.output_left}) (draw:B.bytes_of_len 128) (remaining:nat) :
  Lemma (requires (let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
    let post = T.driven x.k st g.server cell n c (min x.b.per_drive st.world.work_left) (N.Drive g.server o c) q in
    y.out == H.native g.src y.plan.ticks ep n c (Some draw) /\ L.length st.past+1+remaining <= x.b.actions /\
    g.handle == Handle.address (DH.encode (f.public sk)) (fst (Some?.v y.out.issued)) (Enc.from_bytes g.raw) /\
    J.joint g (Some (Setup.initial y.out y.prior)) (Prefix.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) post))
    (ensures (let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
      let post = T.driven x.k st g.server cell n c (min x.b.per_drive st.world.work_left) (N.Drive g.server o c) q in
      P.valid x (Setup.initial y.out y.prior) (Prefix.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) [] post /\
      L.length post.past+remaining <= x.b.actions)) =
  let n = Steps.offered_length o cell.pending in let input = B.take n cell.pending in let work = min x.b.per_drive st.world.work_left in
  let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
  let tick = Cut.Ran g.server cell input c work q in let t = Trace.tick E.project tick in let ts = Trace.trace E.project st.past in
  H.agrees g.src y.plan.ticks ep n c f sk (Hdr.builder (Hdr.header_of ep.conn)) (Some draw);
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send ep.conn;
  assert (Addr.address q.local'.conn.cs_model.model_handshake == Some g.handle);
  Trace.logs E.project st.past; Gate.fixed [t] ts x.i;
  let post = T.driven x.k st g.server cell n c work (N.Drive g.server o c) q in
  issue_tick g.server cell input c work q g.handle st.past post;
  start_tick g.client x.i x.start st g.server cell input c work q post;
  Domain.server x.b x.k st g.server cell o c q;
  initial_valid x (Setup.initial y.out y.prior) (Prefix.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) post
