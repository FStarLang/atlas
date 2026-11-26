module Atlas.KeySchedule.ActivePairInstalledKernel

open FStar.Real
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module J = Atlas.KeySchedule.ActivePairJointState
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairWriterState
module Q = Atlas.KeySchedule.ActivePairWriterDispatch
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Steps = Atlas.KeySchedule.ActivePairServerTailSteps
module Flight = Atlas.KeySchedule.ServerFlight
module Mac = Atlas.KeySchedule.ActiveFinished
module Out = Atlas.KeySchedule.ActivePairWriterOutputRound
module Seal = Atlas.KeySchedule.ActivePairSealScore
module RT = TLS13.Crypto.RandomTrace
module ST = TLS13.Impl.Server.Types
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module Bnd = Atlas.KeySchedule.ActivePairFlightBoundary
module B = TLS13.Bytes
module Enc = Atlas.KeySchedule.Encoding
module Decoder = Atlas.KeySchedule.RecordRead
module Builder = Atlas.KeySchedule.Finished
module Prefix = Atlas.KeySchedule.ActivePrefix
module TW = Atlas.KeySchedule.ActiveTrafficWriter
module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module S = Atlas.KeySchedule.ActiveSiblingRecords
module In = Atlas.KeySchedule.ActiveClientIngress
module G = Atlas.KeySchedule.ActiveFragment
module JS = Atlas.KeySchedule.ActivePairJournalScore
module Journal = Atlas.KeySchedule.ActivePairJournalCut
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module F = Atlas.KeySchedule.ActivePairRoundFuel
module I = Atlas.KeySchedule.ActivePairInterleaving

noeq type tools (g:J.issued) = {
  chain:v:Flight.chain{match g.src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == v | None -> False};
  decoder:v:Decoder.message_decoder{Decoder.message_realizes Atlas.KeySchedule.ActiveServerInput.capacity g.alg 0 v};
  builder:v:Builder.builder{Builder.realizes TB.limit v}
}

let agrees (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g) =
  x.tools.writer.signer == g.src.signer /\ (forall p. x.tools.writer.input p == Prefix.input_spec p) /\
  (forall (w:Out.writing). Seal.format x.tools.writer w == Out.format w g.alg t.chain) /\
  TW.correct g.alg 3 x.tools.writer.finished /\
  (forall (z:Bnd.boundary E.local). x.other z == Turns.server_tail g.client z (W.tail_schedule g.client g.server
    x.blank x.b x.k x.adv g.profile.width (FStar.SizeT.v g.profile.other) g.ingress t.decoder t.builder (Enc.encode g.kc) z.server_state z.cut))

noeq type inputs = {history:RT.trace; net:B.bytes; app:B.bytes; action:ST.next_local_action}

let dispatches (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g{agrees x t})
  (st:T.state E.local) (o c:nat) (i:inputs) =
  match st.world.at g.server with | None -> False | Some cell ->
    let ep = cell.local in let input = B.take (min o (B.length cell.pending)) cell.pending in
    E.Server? ep.pc /\
    ((match ep.pc with | E.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) -> True | _ -> False) ==> Q.decision ep.conn i.action) /\
    (forall (v:Sign.endpoint{v == ep}) (op:Q.op). Q.select v i.action == Some op /\ Q.enabled g.src t.chain v op ==>
      x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) ==
        Q.drive g.src t.chain v op input c i.history g.profile.width g.profile.other i.net i.app
          x.tools.writer.input (x.tools.writer.policy st.world.rng 32))

let server (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g{agrees x t}) (rd:V.result) (w:W.progress)
  (seen:list Mac.word) (r:nat) (st:T.state E.local) (o c:nat{A.case_at x r rd w seen st g.server o c})
  (i:inputs{dispatches x t st o c i}) :
  Lemma (requires forall (n:nat{n < r}). A.selected x n)
    (ensures (JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.server o c r) <=.
      A.value x rd w seen (F.reader r) (I.DriveAt st.world g.server o c r))) =
  let Some cell = st.world.at g.server in let ep = cell.local in
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress w) st st cell;
  let n = min o (B.length cell.pending) in let input = B.take n cell.pending in
  let fail = x.tools.writer.policy st.world.rng 32 in
  let law = x.k.drive N.Server ep st.world.rng input c (min x.b.per_drive st.world.work_left) in
  match w with
  | W.Live v ->
    Q.flight g.src g.alg g.kc g.ks g.handle g.ingress v ep i.action t.chain input c i.history g.profile.width
      g.profile.other i.net i.app x.tools.writer.input fail;
    let Some op = Q.select ep i.action in
    assert (law == Q.drive g.src t.chain ep op input c i.history g.profile.width g.profile.other i.net i.app x.tools.writer.input fail);
    (match v.phase with
    | W.InstallWrite | W.InstallRead -> A.server_install x rd v seen r st o c
    | W.Extensions | W.Certificate | W.CertificateVerify _ -> A.server_write x rd v t.chain seen r st o c
    | W.Sign -> A.server_sign x rd v t.chain seen r st o c
    | W.Finished -> A.server_finished x rd v seen r st o c)
  | _ ->
    let Some v = W.tail_cursor g.ingress w in
    (match v.phase with | Tail.Read | Tail.Probe | Tail.Install -> ());
    Q.after_finished g.src g.alg g.kc v ep i.action t.chain input c i.history g.profile.width
      g.profile.other i.net i.app x.tools.writer.input fail;
    let Some op = Q.select ep i.action in
    assert (law == Q.drive g.src t.chain ep op input c i.history g.profile.width g.profile.other i.net i.app x.tools.writer.input fail);
    A.server_tail x rd w t.decoder t.builder i.history i.net i.app seen r st o c

let comparison (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g{agrees x t}) (fuel:nat) :
  Lemma (requires G.parses 16640 x.tools.parser /\
    (forall seq. seq <= x.b.actions ==> x.tools.opener seq == S.open_record g.alg seq In.capacity) /\
    (forall r rd w seen st o c. r <= fuel /\ A.case_at x r rd w seen st g.client o c ==>
      (exists v. A.dispatches x st o c v)) /\
    (forall r rd w seen st o c. r <= fuel /\ A.case_at x r rd w seen st g.server o c ==>
      (exists v. dispatches x t st o c v)))
    (ensures A.selected x fuel) =
  introduce forall (r:nat{r <= fuel}). (forall (n:nat{n < r}). A.selected x n) ==> A.server_step x r
  with introduce _ ==> _ with (
    introduce forall rd w seen (st:T.state E.local) o c. A.case_at x r rd w seen st g.server o c ==>
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st g.server o c r) <=.
        A.value x rd w seen (F.reader r) (I.DriveAt st.world g.server o c r)
    with introduce _ ==> _ with (
      assert (exists v. dispatches x t st o c v);
      eliminate exists v. dispatches x t st o c v with (server x t rd w seen r st o c v)));
  A.installed x fuel

module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Joined = Atlas.KeySchedule.ActivePairInstalledScore
module Offer = Atlas.KeySchedule.ActivePairOfferWait
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Answers = Atlas.KeySchedule.ActivePairIdealReads
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Run = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module CS = TLS13.Spec.StateMachine

let handoff (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g) (prior:Offer.local)
  (plan:Plan.plan{plan.server == g.server /\ CS.aead_alg_of_cipher_suite plan.header.suite == g.alg})
  (out:Hello.receipt) (nodes:Nodes.nodes{Sc.server nodes == g.handle}) (kc:Answers.answer)
  (rd old:V.result) (w:W.progress) (seen:list Mac.word) (st:T.state E.local)
  (sid:N.sid) (o c fuel:nat{A.case_at x fuel rd w seen st sid o c}) (turns:nat{F.reader fuel <= turns}) :
  Lemma (requires A.selected x fuel /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width plan (FStar.SizeT.v g.profile.other)
      t.decoder t.builder nodes kc)
    (ensures (match Online.finish g.client x.blank x.b x.k x.adv (FStar.SizeT.v g.profile.network) g.profile.ser
      g.profile.clear g.profile.cfg g.profile.width prior plan (FStar.SizeT.v g.profile.other) t.decoder t.builder x.tools with
    | None -> True | Some f ->
      let cut = I.DriveAt st.world sid o c fuel in
      let z = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w old)) cut in
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c fuel) <=.
        R.run (Run.run (f.choose out nodes) x.hash x.key x.iv turns (Some (Setup.Installed rd),(kc,M.Boundary z)))
          x.handler x.store (x.mac x.fin) seen)) =
  let cut = I.DriveAt st.world sid o c fuel in
  let z:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w rd)) cut in
  let original:Bnd.boundary E.local = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next w old)) cut in
  let n = F.reader fuel in
  assert (JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c fuel) <=.
    A.value x rd w seen n cut);
  assert (z.client_state == rd);
  assert ({original with client_state=rd} == z);
  let other = Online.tail g.client x.blank x.b x.k x.adv g.profile.width plan (FStar.SizeT.v g.profile.other) t.decoder t.builder nodes kc in
  let choose = M.choose g.client plan.server x.blank x.b x.k x.adv g.profile.width x.tools.parser x.tools.checks
    x.tools.opener x.tools.writer other in
  assert (x.other == other /\ plan.server == g.server);
  assert (A.chooser x == M.choose g.client g.server x.blank x.b x.k x.adv g.profile.width x.tools.parser
    x.tools.checks x.tools.opener x.tools.writer x.other) by (FStar.Tactics.trefl ());
  assert (choose == A.chooser x);
  assert (A.value x rd w seen n cut ==
    R.run (Run.run choose x.hash x.key x.iv n (M.Boundary z)) x.handler x.store (x.mac x.fin) seen);
  Joined.selected g.client x.blank x.b x.k x.adv (FStar.SizeT.v g.profile.network) g.profile.ser g.profile.clear
    g.profile.cfg g.profile.width prior plan (FStar.SizeT.v g.profile.other) t.decoder t.builder x.tools out nodes kc
    rd original x.hash x.key x.iv n turns x.handler x.mac x.fin x.store seen;
  match Online.finish g.client x.blank x.b x.k x.adv (FStar.SizeT.v g.profile.network) g.profile.ser
    g.profile.clear g.profile.cfg g.profile.width prior plan (FStar.SizeT.v g.profile.other) t.decoder t.builder x.tools with
  | None | Some _ -> ()

module Material = Atlas.KeySchedule.ActivePairFlightTools
module Signing = Atlas.KeySchedule.Signing
module RNG = Atlas.KeySchedule.RandomTrace

let provision (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g) (m:Material.material{m.chain == t.chain})
  (capacity:nat) (policy:RNG.failure_policy) (plan:Plan.plan{plan.server == g.server /\
    CS.aead_alg_of_cipher_suite plan.header.suite == g.alg /\ plan.ingress == g.ingress})
  (nodes:Nodes.nodes{Sc.server nodes == g.handle}) (kc:Answers.answer{(fst kc).TLS.Store.value == Enc.encode g.kc}) :
  Lemma (requires x.tools == Material.provision g.alg g.profile.cfg capacity x.b.actions m policy /\
    Signing.concrete m.server.identity m.server.scalar == g.src.signer /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width plan (FStar.SizeT.v g.profile.other)
      t.decoder t.builder nodes kc)
    (ensures agrees x t /\ G.parses 16640 x.tools.parser /\
      (forall seq. seq <= x.b.actions ==> x.tools.opener seq == S.open_record g.alg seq In.capacity)) =
  let writer = W.provision g.alg m.chain (Signing.concrete m.server.identity m.server.scalar) policy in
  assert (x.tools.writer == writer);
  introduce forall (w:Out.writing). Seal.format x.tools.writer w == Out.format w g.alg t.chain with
    (match w.phase with | W.Extensions | W.Certificate | W.CertificateVerify _ -> ())

module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Entry = Atlas.KeySchedule.ActivePairJointEntry
module Cut = Atlas.KeySchedule.ActiveCut
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Round = Atlas.KeySchedule.ActivePairSetupRound
module Schedule = Atlas.KeySchedule.ActivePairServerTailSchedule
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module L = FStar.List.Tot

let resumed (#g:J.issued) (#db:Type0) (x:A.context g db) (t:tools g) (prior:Offer.local)
  (plan:Plan.plan{plan.server == g.server /\ CS.aead_alg_of_cipher_suite plan.header.suite == g.alg})
  (out:Hello.receipt) (nodes:Nodes.nodes{Sc.server nodes == g.handle}) (kc:Answers.answer)
  (rd:V.result) (z:Bnd.boundary E.local) (seen:list Mac.word) (remaining:nat)
  (post:T.state E.local{A.valid x rd z.server_state seen post /\ L.length post.past + remaining <= x.b.actions}) :
  Lemma (requires (forall (r:nat{r < remaining}). A.selected x r) /\
    x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width plan (FStar.SizeT.v g.profile.other)
      t.decoder t.builder nodes kc)
    (ensures (match Online.finish g.client x.blank x.b x.k x.adv (FStar.SizeT.v g.profile.network) g.profile.ser
      g.profile.clear g.profile.cfg g.profile.width prior plan (FStar.SizeT.v g.profile.other) t.decoder t.builder x.tools with
    | None -> True | Some f ->
      let go = Run.run (f.choose out nodes) x.hash x.key x.iv (F.reader remaining-3) in
      Later.smaller_drives g.client g.server x.i x.j g.handle seen x.b x.k x.adv x.hash remaining post
        (Schedule.score g.client g.server x.blank (Round.value z kc go x.handler x.store (x.mac x.fin) seen (Setup.Installed rd))))) =
  match Online.finish g.client x.blank x.b x.k x.adv (FStar.SizeT.v g.profile.network) g.profile.ser
    g.profile.clear g.profile.cfg g.profile.width prior plan (FStar.SizeT.v g.profile.other) t.decoder t.builder x.tools with
  | None -> () | Some f ->
    let mask = Mask.pair g.client g.server in let pad = F.reader remaining-3 in
    let go = Run.run (f.choose out nodes) x.hash x.key x.iv pad in
    let score = Schedule.score g.client g.server x.blank (Round.value z kc go x.handler x.store (x.mac x.fin) seen (Setup.Installed rd)) in
    introduce forall (st:T.state E.local) sid o c (r:nat{r < remaining}).
      Cut.branch (Journal.until mask x.b x.k x.adv remaining post) (Journal.DriveAt st sid o c r) /\
      Later.facts g.client g.server x.j g.handle seen remaining post (Journal.DriveAt st sid o c r) /\ Await.waiting g.client x.i x.j st ==>
      JS.continued x.b x.k x.adv (Hit.hit x.hash (x.i,x.j)) (Journal.DriveAt st sid o c r) <=. score (I.DriveAt st.world sid o c r)
      with introduce _ ==> _ with (
        Entry.later g None rd z.server_state x.b x.k x.adv x.i x.j x.start seen remaining post st sid o c r;
        assert (A.case_at x r rd z.server_state seen st sid o c);
        F.reader_next remaining r;
        handoff x t prior plan out nodes kc rd z.client_state z.server_state seen st sid o c r pad;
        let cut = I.DriveAt st.world sid o c r in
        let actual = Wait.red g.client g.server x.blank (Wait.clean (Bnd.client_next z.server_state z.client_state)) cut in
        assert (Turns.resume #E.local #Answers.answer #g.client z kc (Setup.Installed rd) (Schedule.visible g.client g.server x.blank cut) ==
          (Some (Setup.Installed rd),(kc,M.Boundary actual))))
