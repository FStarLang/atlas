module Atlas.KeySchedule.ActiveOfferAcceptanceBoundary

open FStar.Real
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module J = Atlas.KeySchedule.ActivePairJointState
module P = Atlas.KeySchedule.ActivePairPendingKeys
module Writer = Atlas.KeySchedule.ActivePairPendingWriter
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActiveGhostScore
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module W = Atlas.KeySchedule.ActivePairOfferWait
module Bnd = Atlas.KeySchedule.ActivePairFlightBoundary
module F = Atlas.KeySchedule.ActivePairRoundFuel
module Run = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Mid = Atlas.KeySchedule.ActivePairOnlineEntryScore
module On = Atlas.KeySchedule.ActivePairOnlineFlight
module Score = Atlas.KeySchedule.ActivePairStartScore
module C = Atlas.KeySchedule.ActiveOfferRefreshCommit
module Protected = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module D = SSProve.Distribution
module SZ = FStar.SizeT

let value (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (turns:nat) (cut:I.boundary E.local) =
  let p = g.profile in
  let choose = Protected.choose g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.plan
    (SZ.v p.other) y.tools.decoder y.tools.builder x.tools y.out y.nodes in
  let start = Protected.start g.client p.cfg y.prior y.plan.ticks y.out cut y.kc in
  R.run (Run.run choose x.hash x.key x.iv turns start) x.handler x.store (x.mac x.fin) []

private let chooser (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) :
  Lemma (let p = g.profile in match P.wraps x y with | None -> True | Some flight ->
    flight.choose == Protected.choose g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.plan
      (SZ.v p.other) y.tools.decoder y.tools.builder x.tools) =
  match P.underlying x y with | None -> () | Some v ->
    let p = g.profile in
    let flight = On.wrap #g.alg g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior v in
    assert (P.wraps x y == Some flight);
    let tail = On.tail g.client x.blank x.b x.k x.adv p.width y.plan (SZ.v p.other) y.tools.decoder y.tools.builder in
    let alg = TLS13.Spec.StateMachine.aead_alg_of_cipher_suite y.plan.header.suite in
    assert (alg == g.alg);
    let checked server = Atlas.KeySchedule.ActivePairCheckedMachine.checked #E.local #alg g.client server x.blank x.b x.k x.adv
      p.width x.tools.parser x.tools.checks x.tools.opener x.tools.writer tail in
    let wrap server under = On.online_choose #alg g.client server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width under in
    assert (flight.choose == On.online_choose #g.alg g.client g.server x.blank x.b x.k x.adv (SZ.v p.network)
      p.ser p.clear p.cfg p.width v.choose);
    assert (flight.choose == wrap g.server v.choose);
    assert (y.plan.server == g.server /\ v.choose == checked g.server);
    assert (Protected.choose g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.plan
      (SZ.v p.other) y.tools.decoder y.tools.builder x.tools == wrap y.plan.server (checked y.plan.server)) by
      (FStar.Tactics.norm [delta_only [`%Protected.choose]; zeta; iota]; FStar.Tactics.smt ())

let acceptance (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g)
  (remaining:nat) (turns:pos{F.reader remaining <= turns})
  (post:T.state E.local{P.valid x (Setup.initial y.out y.prior) (W.prior g.profile.cfg y.prior)
    (Bnd.after_hello y.plan.ticks y.out) [] post /\ Await.waiting g.client x.i x.j post /\
    FStar.List.Tot.length post.past+remaining <= x.b.actions}) :
  Lemma (requires Some? (P.wraps x y) /\ (forall (r:nat{r < remaining}). P.selected x y r))
    (ensures G.probability (T.run x.b x.k x.adv remaining post) (Hit.hit x.hash (x.i,x.j)) <=.
      D.expect (C.wait g.client g.server x.blank x.b x.k x.adv remaining post.world) (value x y (turns-1))) =
  let p = g.profile in let rd = W.prior p.cfg y.prior in let pc = Setup.initial y.out y.prior in
  let Some flight = P.wraps x y in
  let go = Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (turns-1) in
  let test = Mid.value #g.client #db #y.nodes pc y.kc go x.handler x.store (x.mac x.fin) [] in
  let score = Score.score g.client g.server x.blank rd y.plan.ticks y.out test in
  let mask = Mask.pair g.client g.server in
  Writer.entry x y remaining turns post;
  assert (D.supported (Atlas.KeySchedule.ActivePairJournalCut.until (Mask.pair g.client g.server) x.b x.k x.adv remaining post)
    (Await.drive g.client x.i x.j x.b x.k x.adv x.hash
      (Score.score g.client g.server x.blank (W.prior g.profile.cfg y.prior) y.plan.ticks y.out
        (Mid.value #g.client #db #y.nodes (Setup.initial y.out y.prior) y.kc
          (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv (turns-1)) x.handler x.store (x.mac x.fin) []))));
  let positive w : Lemma (0.0R <=. score (I.Ended w)) =
    let z = Bnd.initial_boundary g.client g.server x.blank rd y.plan.ticks y.out (I.Ended w) in
    R.range (go (On.pending pc (y.kc,Atlas.KeySchedule.ActivePairFlightMachine.Boundary z))) x.handler x.store (x.mac x.fin) [] in
  FStar.Classical.forall_intro positive;
  Await.drives g.client mask x.i x.j x.hash x.b x.k x.adv remaining post score;
  let law = I.until mask x.b x.k x.adv remaining post.world in
  let redact = C.redact g.client g.server x.blank in
  chooser x y;
  let same (z:I.boundary E.local) : Lemma (value x y (turns-1) (redact z) == score z) =
    let init = Protected.start g.client p.cfg y.prior y.plan.ticks y.out (redact z) y.kc in
    assert (init == On.pending pc (y.kc,Atlas.KeySchedule.ActivePairFlightMachine.Boundary
      (Bnd.initial_boundary g.client g.server x.blank rd y.plan.ticks y.out z)));
    assert (value x y (turns-1) (redact z) == R.run (go init) x.handler x.store (x.mac x.fin) []) in
  FStar.Classical.forall_intro same;
  assert (C.wait g.client g.server x.blank x.b x.k x.adv remaining post.world ==
    D.map (C.redact g.client g.server x.blank) (I.until (Mask.pair g.client g.server) x.b x.k x.adv remaining post.world))
    by (FStar.Tactics.trefl ());
  D.expect_map_as law (C.redact g.client g.server x.blank) (value x y (turns-1)) score;
  D.supported_all law (fun z -> score z == score z); G.agrees law score score

module Replay = Atlas.KeySchedule.ActivePairControllerReplay
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Ans = Atlas.KeySchedule.ActivePairIdealReads
module Enc = Atlas.KeySchedule.Encoding
module O = SSProve.Stopped
module N = Atlas.KeySchedule.ActiveHandshake
module Mon = Atlas.KeySchedule.ActivePairMonitorErase

let core_score (#g:J.issued) (x:A.context g TLS.OutputFunctionality.state) (y:P.online g) (ks:Ans.answer)
  (turns:nat) (expand:Tr.expand g.alg) (step:O.handler TLS.Core.request TLS.Core.response TLS.Components.state) db cut =
  let p = g.profile in
  D.probability (O.run (Protected.program g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width
    y.plan (SZ.v p.other) y.tools.decoder y.tools.builder x.tools y.prior y.out y.nodes cut x.hash turns expand x.mac y.kc ks)
    step db) Replay.real_bit

let replay (#g:J.issued) (x:A.context g TLS.OutputFunctionality.state) (y:P.online g) (ks:Ans.answer)
  (remaining:nat) (turns:pos{F.reader remaining <= turns})
  (post:T.state E.local{P.valid x (Setup.initial y.out y.prior) (W.prior g.profile.cfg y.prior)
    (Bnd.after_hello y.plan.ticks y.out) [] post /\ Await.waiting g.client x.i x.j post /\
    FStar.List.Tot.length post.past+remaining <= x.b.actions})
  (copy:N.world E.local{I.agrees (Mask.pair g.client g.server) (Mon.erase post.world) copy})
  (expand:Tr.expand g.alg{forall s l. expand s l == Tr.native g.alg s l})
  (step:O.handler TLS.Core.request TLS.Core.response TLS.Components.state) db :
  Lemma (requires Some? (P.wraps x y) /\ (forall (r:nat{r < remaining}). P.selected x y r) /\
    x.handler == TLS.OutputFunctionality.step /\ x.store == Replay.recorded y.nodes y.kc ks /\
    snd ks /\ (fst ks).TLS.Store.algorithm == Some TLS.Types.SHA256 /\ FStar.List.Tot.length (fst ks).TLS.Store.value == 256 /\
    Enc.decode (fst ks).TLS.Store.value == g.ks)
    (ensures (
      G.probability (T.run x.b x.k x.adv remaining post) (Hit.hit x.hash (x.i,x.j)) <=.
      D.expect (C.wait g.client g.server x.blank x.b x.k x.adv remaining copy) (core_score x y ks (turns-1) expand step db))) =
  let p = g.profile in let law = C.wait g.client g.server x.blank x.b x.k x.adv remaining copy in
  let run = core_score x y ks (turns-1) expand step db in
  let same cut : Lemma (value x y (turns-1) cut == run cut) =
    Protected.real g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.plan (SZ.v p.other)
      y.tools.decoder y.tools.builder x.tools y.prior y.out y.nodes cut x.hash (turns-1) expand x.mac y.kc ks g.ks step db in
  FStar.Classical.forall_intro same;
  D.expect_ext law (value x y (turns-1)) run;
  acceptance x y remaining turns post;
  C.interleave g.client g.server x.blank x.b x.k x.adv remaining post.world copy (value x y (turns-1))

module Route = Atlas.KeySchedule.ActiveOfferBoundaryRoute
module Stamp = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Ref = Atlas.KeySchedule.ActiveOfferRefresh
module Plan = Atlas.KeySchedule.ActivePairRefreshWait
module Nodes = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module CS = TLS13.Spec.StateMachine
module Read = Atlas.KeySchedule.RecordRead

let resumed (#g:J.issued) (x:A.context g TLS.OutputFunctionality.state) (y:P.online g) (ks:Ans.answer)
  (remaining:nat) (turns:pos{F.reader remaining <= turns})
  (post:T.state E.local{P.valid x (Setup.initial y.out y.prior) (W.prior g.profile.cfg y.prior)
    (Bnd.after_hello y.plan.ticks y.out) [] post /\ Await.waiting g.client x.i x.j post /\
    FStar.List.Tot.length post.past+remaining <= x.b.actions})
  (copy:N.world E.local{I.agrees (Mask.pair g.client g.server) (Mon.erase post.world) copy})
  d codec policy (tools:Protected.handlers) (rd:TLS13.Crypto.Spec.aead_alg -> Read.message_decoder)
  (expand:(alg:TLS13.Crypto.Spec.aead_alg -> Tr.expand alg))
  (fallback:Route.after) miss (stamp:Stamp.output) (p:Ref.plan)
  (step:O.handler TLS.Core.request TLS.Core.response TLS.Components.state) db :
  Lemma (requires Some? (P.wraps x y) /\ (forall (r:nat{r < remaining}). P.selected x y r) /\
    x.handler == TLS.OutputFunctionality.step /\ x.store == Replay.recorded y.nodes y.kc ks /\
    snd ks /\ (fst ks).TLS.Store.algorithm == Some TLS.Types.SHA256 /\ FStar.List.Tot.length (fst ks).TLS.Store.value == 256 /\
    Enc.decode (fst ks).TLS.Store.value == g.ks /\ (forall s l. expand g.alg s l == Tr.native g.alg s l) /\
    C.committed x.b x.blank stamp == Some (copy,remaining) /\
    (match snd (fst (fst stamp)) with | Plan.Guessed _ (Some (N.Drive sid _ _)) _ -> sid == g.server | _ -> False) /\
    fst (fst (fst stamp)) == y.prior /\ snd (fst stamp) == Some y.out /\
    Protected.plan_at g.client x.blank d codec policy (snd (fst (fst stamp))) == Some (p,y.plan) /\
    tools y.plan == Some x.tools /\ rd g.alg == y.tools.decoder /\
    y.nodes == Nodes.make_nodes (DH.encode p.peer) (fst (Some?.v y.out.issued)) (Enc.from_bytes g.raw) [])
    (ensures (let pf = g.profile in let go = Protected.after g.client x.blank x.b x.k x.adv
      (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (SZ.v pf.other) rd y.tools.builder tools x.hash
      (turns-1) expand x.mac fallback in
      G.probability (T.run x.b x.k x.adv remaining post) (Hit.hit x.hash (x.i,x.j)) <=.
      D.probability (O.run (Route.resume g.client x.blank x.b x.k x.adv go miss stamp (Some (y.kc,ks))) step db) Replay.real_bit)) =
  let pf = g.profile in let go = Protected.after g.client x.blank x.b x.k x.adv (SZ.v pf.network)
    pf.ser pf.clear pf.cfg pf.width d codec policy (SZ.v pf.other) rd y.tools.builder tools x.hash (turns-1) expand x.mac fallback in
  let next = go stamp (Some (y.kc,ks)) in let law = C.wait g.client g.server x.blank x.b x.k x.adv remaining copy in
  let test = D.indicator Replay.real_bit in let run cut = D.expect (O.run (next cut) step db) test in
  let same cut : Lemma (core_score x y ks (turns-1) (expand g.alg) step db cut == run cut) =
    let Some (key,raw) = y.out.issued in
    assert (next cut == Protected.program g.client x.blank x.b x.k x.adv (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width
      y.plan (SZ.v pf.other) y.tools.decoder y.tools.builder x.tools y.prior y.out y.nodes cut x.hash (turns-1) (expand g.alg) x.mac y.kc ks) in
  FStar.Classical.forall_intro same;
  D.expect_ext law (core_score x y ks (turns-1) (expand g.alg) step db) run;
  replay x y ks remaining turns post copy (expand g.alg) step db;
  let Plan.Guessed _ (Some (N.Drive sid _ _)) _ = snd (fst (fst stamp)) in
  assert (Route.resume g.client x.blank x.b x.k x.adv go miss stamp (Some (y.kc,ks)) ==
    SSProve.Oracle.bind (SSProve.Oracle.sample law) next);
  O.run_sample_bind law next step db test

module Check = Atlas.KeySchedule.ActivePairCheckedMachine
module Frame = Atlas.KeySchedule.ActivePairRefreshEntry
module Compare = Atlas.KeySchedule.ActivePairIssuedComparison
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Hdr = Atlas.KeySchedule.ActivePairHello
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Pos = Atlas.KeySchedule.ActivePairPositions
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Handle = Atlas.KeySchedule.ActiveFinishedInstall
module Refresh = Atlas.KeySchedule.ActivePairRefresh
module X = Atlas.KeySchedule.X25519
module B = TLS13.Bytes
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Mat = Atlas.KeySchedule.Derivations
module SK = Atlas.KeySchedule.ActivePairServerInstall

let prepared (#g:J.issued) (x:A.context g TLS.OutputFunctionality.state) (y:P.online g)
  (st:T.state E.local{Domain.ready x.k st /\ FStar.List.Tot.length st.past == x.j /\ st.world.work_left > 0 /\
    Pos.start g.client x.i (Trace.trace E.project st.past) == Some x.start /\ Peer.owner g.client x.i (Trace.trace E.project st.past)})
  (cell:Refresh.cell st g.server) (o:nat) (cap:nat{cap <= st.world.output_left})
  (rem:nat{x.j+1+rem <= x.b.actions})
  (ep:Mix.endpoint g.src y.plan.ticks{ep == cell.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (draw:B.bytes_of_len 128) (f:X.functions{X.realizes f})
  (sk:TLS13.Crypto.Spec.x25519_private{Hdr.classical ep.conn sk /\ x.start.start_client_key_share_public == f.public sk /\
    x.start.start_client_key_share_private == Some sk}) :
  Lemma (requires (Atlas.KeySchedule.ActivePairSimulatorScore.server y.nodes == g.handle /\
    CS.aead_alg_of_cipher_suite y.plan.header.suite == g.alg /\
    x.other == On.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan
      (SZ.v g.profile.other) y.tools.decoder y.tools.builder y.nodes y.kc /\
    (let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n cap (Some draw) in
    let post = T.driven x.k st g.server cell n cap (min x.b.per_drive st.world.work_left) (N.Drive g.server o cap) q in
    y.out == Hello.native g.src y.plan.ticks ep n cap (Some draw) /\ not (Setup.Closed? (Setup.initial y.out y.prior)) /\
    y.plan.cut == I.DriveAt (Frame.shadow g.client g.server x.blank st.world) g.server o cap rem /\
    g.alg == CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite /\
    J.joint g (Some (Setup.initial y.out y.prior)) (W.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) post /\
    (let u = DH.encode (f.public sk) in let v,raw = Some?.v y.out.issued in let args = Enc.from_bytes raw in
     let shared = f.shared sk (f.public (Hello.exponent draw)) in Some? shared /\ g.handle == Handle.address u v args /\
     (let kc,ks = HK.answers (Nodes.make_nodes u v args args) (Mat.atlas (Some?.v shared) raw raw) in
      g.kc == SK.decode kc /\ g.ks == SK.decode ks)) /\
    Compare.dispatches x y f rem)))
    (ensures (let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n cap (Some draw) in
      let post = T.driven x.k st g.server cell n cap (min x.b.per_drive st.world.work_left) (N.Drive g.server o cap) q in
      P.valid x (Setup.initial y.out y.prior) (W.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) [] post /\
      Await.waiting g.client x.i x.j post /\ FStar.List.Tot.length post.past+rem <= x.b.actions /\
      Some? (P.wraps x y) /\ (forall (r:nat{r < rem}). P.selected x y r))) =
  let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n cap (Some draw) in
  Writer.issued_history x y f sk st cell ep o cap draw rem;
  Await.server_at_guess g.client g.server x.i x.j x.b x.k st cell o cap q;
  P.refresh_material g f sk y.plan.ticks ep draw n cap;
  Compare.all x y f sk (Hello.exponent draw) q.local'.conn.cs_model.model_handshake rem;
  let pf = g.profile in let plan = y.plan in
  let tail = On.tail g.client x.blank x.b x.k x.adv pf.width plan (SZ.v pf.other) y.tools.decoder y.tools.builder in
  let build = Check.at_issue g.client plan.server x.blank x.b x.k x.adv (W.prior pf.cfg y.prior) plan.ticks plan.weight
    plan.build plan.ready plan.room pf.width x.tools.parser x.tools.checks x.tools.opener x.tools.writer tail in
  Frame.issue g.client g.server x.blank st.world o cap rem cell build;
  assert (Some? (Bnd.issue g.client plan.server x.blank plan.cut build));
  assert (Some? (Check.flight g.client plan.server x.blank x.b x.k x.adv (W.prior pf.cfg y.prior) plan.ticks
    plan.weight plan.build plan.ready plan.room pf.width x.tools.parser x.tools.checks x.tools.opener x.tools.writer tail plan.cut))
    by (FStar.Tactics.norm [delta_only [`%Check.flight]; iota; zeta]; FStar.Tactics.smt ());
  assert (Some? (P.wraps x y)) by
    (FStar.Tactics.norm [delta_only [`%P.wraps; `%On.finish]; iota; zeta]; FStar.Tactics.smt ())
