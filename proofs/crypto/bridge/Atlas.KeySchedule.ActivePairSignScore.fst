module Atlas.KeySchedule.ActivePairSignScore

open FStar.Real
module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module P = Atlas.KeySchedule.ActivePairWriterSigningRound
module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module T = Atlas.KeySchedule.ActiveTargetInteraction
module WT = Atlas.KeySchedule.ActivePairWriterTurns
module Between = Atlas.KeySchedule.ActivePairWriterBetween
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module Chron = Atlas.KeySchedule.ActiveChronology
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Wait = Atlas.KeySchedule.ActivePairServerTailSchedule
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Src = Atlas.KeySchedule.ActiveAuthBranches
module G = Atlas.KeySchedule.ActiveGhostScore
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module Cut = Atlas.KeySchedule.ActivePairJournalCut

let selected (#db:Type0) (#h:H.handle) (#alg:C.aead_alg) (src:Src.source)
  (x:Sel.config E.local alg h{x.client <> x.server /\ x.tools.signer == src.signer /\
    (forall t. x.tools.input t == Atlas.KeySchedule.ActivePrefix.input_spec t)})
  (kc ks:C.secret) (i j:nat{i < j}) (hash:Hash.hash)
  (st:Chron.state E.local{Await.waiting x.client i j st /\ Peer.issued x.server j h (Proj.trace E.project st.past)})
  (c:N.cell E.local{st.world.at x.server == Some c /\ c.live /\ c.side == N.Server /\ E.Server? c.local.pc})
  (w:V.writer{w.phase == V.Sign /\ V.ready w /\ W.aligned src alg kc ks w c.local /\
    Atlas.KeySchedule.ActivePairWriterSign.credential src.cred.identity c.local.conn})
  (chain:Atlas.KeySchedule.ServerFlight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (z:J.boundary E.local{z.server_state == V.Live w})
  (u:N.world E.local{u.work_left > 0 /\ I.agrees (Mask.pair x.client x.server) (Mon.erase st.world) u})
  (sc:N.cell E.local{u.at x.server == Some sc /\ sc.live /\ sc.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left /\ cap <= u.output_left}) (r:nat)
  (key:C.aead_key alg) (iv:C.aead_nonce) (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word)
  (store:db) (seen:list Mac.word{Hist.covered h st.past seen})
  (run:WT.execution E.local db x.client h alg (Sel.choose x) z hash key iv step mac fin store seen) :
  Lemma (requires (let cut = Sel.cut x z in
    (match cut with | I.DriveAt _ id _ _ _ -> id == x.server | _ -> False) /\
    Mon.boundary (Mask.redact x.client x.server x.blank cut) == I.DriveAt u x.server offered cap r /\
    (let n = min offered (B.length c.pending) in let go = run.go in
     forall (q:Sign.result n cap) pc. Atlas.KeySchedule.ActivePairWriterSign.generated src w c.local q pc /\ W.continues src alg kc ks q pc ==>
       Later.smaller_drives x.client x.server i j h seen x.b x.k x.a hash r (P.committed x.b x.k st x.server c offered cap q)
         (Wait.score x.client x.server x.blank (fun cut -> R.run (go (M.Boundary (J.server_next z.client_state pc cut)))
           step store (mac fin) seen)))))
    (ensures (Sign.ready c.local w.ticks src chain /\
     (let n = W.offered_length offered c.pending in let replay = SQ.concrete c.local.conn w.ticks n cap in
      let draws = Sign.native c.local w.ticks src chain n cap replay x.tools.input (x.tools.policy st.world.rng 32) in
      G.expect draws (P.score x.b x.k x.a r st x.server c offered cap hash i j) <=.
        R.run run.root step store (mac fin) seen))) =
  let n = W.offered_length offered c.pending in let work = min x.b.per_drive st.world.work_left in
  [@@FStar.Attributes.inline_let_vc] let go = run.go in
  let test z = R.run (go (M.Boundary z)) step store (mac fin) seen in
  let pos z : Lemma (0.0R <=. test z) = R.range (go (M.Boundary z)) step store (mac fin) seen in
  FStar.Classical.forall_intro pos;
  let one (q:Sign.result n cap) (pc:V.progress) : Lemma (Atlas.KeySchedule.ActivePairWriterSign.generated src w c.local q pc /\ W.continues src alg kc ks q pc ==>
    D.supported (Cut.until (Mask.pair x.client x.server) x.b x.k x.a r (P.committed x.b x.k st x.server c offered cap q))
      (Await.drive x.client i j x.b x.k x.a hash (Wait.score x.client x.server x.blank
        (fun cut -> test (J.server_next z.client_state pc cut))))) =
    if Atlas.KeySchedule.ActivePairWriterSign.generated src w c.local q pc /\ W.continues src alg kc ks q pc then (
      Later.carry x.server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran x.server c (B.take n c.pending) cap work q);
      Later.recursive x.client x.server i j h seen x.b x.k x.a hash r (P.committed x.b x.k st x.server c offered cap q)
        (Wait.score x.client x.server x.blank (fun cut -> test (J.server_next z.client_state pc cut)))) in
  FStar.Classical.forall_intro_2 one;
  P.compare x.client x.server x.blank i j hash x.b x.k x.a st u c src alg kc ks w chain x.tools offered cap r
    (J.server_next z.client_state) test;
  let ds = V.signing x.b x.server x.blank x.tools w u sc offered cap
    (P.schedule x.client x.server x.blank x.b x.k x.a r (J.server_next z.client_state)) in
  let replay = SQ.concrete c.local.conn w.ticks n cap in
  let draws = Sign.native c.local w.ticks src chain n cap replay x.tools.input (x.tools.policy st.world.rng 32) in
  assert (G.expect draws (P.score x.b x.k x.a r st x.server c offered cap hash i j) <=. D.expect ds (fun d -> D.expect d test));
  let actual = Sel.action x z.client_state w u sc offered cap r in
  Sel.write_at x z.client_state w (Sel.cut x z) u sc offered cap r ();
  Sel.selected x z w (Map.map_turn M.writing (Map.map_turn Map.Between actual)) ();
  assert (Sel.action x z.client_state w u sc offered cap r == T.Draw (V.signing x.b x.server x.blank x.tools w u sc offered cap
    (P.schedule x.client x.server x.blank x.b x.k x.a r (J.server_next z.client_state)))) by (
    FStar.Tactics.norm [delta_only [`%Sel.action;`%Atlas.KeySchedule.ActivePairServerWriter.drive;`%V.dispatch;`%P.schedule]; iota; zeta];
    FStar.Tactics.grewrite (quote (w.phase)) (`V.Sign); FStar.Tactics.trefl ());
  Between.draw ds hash key iv go step store (mac fin) seen;
  D.expect_ext ds (fun d -> D.expect d test) (fun d -> D.expect d (fun z -> R.run (go (M.Boundary z)) step store (mac fin) seen));
  let inner = T.advance hash key iv (T.Draw ds) (fun d -> Atlas.KeySchedule.ActivePairControllerInterleave.bind_draw
    (D.map (M.Boundary #E.local #x.client) d) go) in
  assert (R.run inner step store (mac fin) seen == D.expect ds (fun d -> D.expect d test));
  run.writer (T.Draw ds) ();
  assert (R.run inner step store (mac fin) seen <=. R.run run.root step store (mac fin) seen)
