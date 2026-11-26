module Atlas.KeySchedule.ActivePairInstallScore

open FStar.Real
module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module P = Atlas.KeySchedule.ActivePairWriterInstallRound
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module T = Atlas.KeySchedule.ActiveTargetInteraction
module WT = Atlas.KeySchedule.ActivePairWriterTurns
module Between = Atlas.KeySchedule.ActivePairWriterBetween
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Draw = Atlas.KeySchedule.ActivePairControllerInterleave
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
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Src = Atlas.KeySchedule.ActiveAuthBranches
module G = Atlas.KeySchedule.ActiveGhostScore
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution

private let install_action (phase expected:FStar.Tactics.term) : FStar.Tactics.Tac unit =
  FStar.Tactics.norm [delta_only [`%Sel.action;`%Atlas.KeySchedule.ActivePairServerWriter.drive;`%V.dispatch;`%P.after]; iota; zeta];
  FStar.Tactics.grewrite phase expected; FStar.Tactics.trefl ()

let selected (#db:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:Sel.config E.local alg h{x.client <> x.server})
  (src:Src.source) (kc ks:C.secret) (w:P.install{V.ready w}) (z:J.boundary E.local{z.server_state == V.Live w})
  (i j:nat{i < j}) (hash:Hash.hash) (st:Chron.state E.local{Await.waiting x.client i j st /\
    Peer.issued x.server j h (Proj.trace E.project st.past)})
  (u:N.world E.local{u.work_left > 0 /\ I.agrees (Mask.pair x.client x.server) (Mon.erase st.world) u})
  (sc:N.cell E.local{u.at x.server == Some sc /\ sc.live /\ sc.side == N.Server})
  (c:N.cell E.local{st.world.at x.server == Some c /\ c.live /\ c.side == N.Server /\ W.aligned src alg kc ks w c.local})
  (offered:nat) (cap:nat{cap <= st.world.output_left /\ cap <= u.output_left}) (r:nat)
  (key:C.aead_key alg) (iv:C.aead_nonce) (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word)
  (store:db) (seen:list Mac.word{Hist.covered h st.past seen})
  (run:WT.execution E.local db x.client h alg (Sel.choose x) z hash key iv step mac fin store seen) :
  Lemma (requires (let cut = Sel.cut x z in
    (match cut with | I.DriveAt _ id _ _ _ -> id == x.server | _ -> False) /\
    Mon.boundary (Mask.redact x.client x.server x.blank cut) == I.DriveAt u x.server offered cap r /\
    Atlas.KeySchedule.ActiveServerInstallStep.enabled c.local.conn /\
    (let n = min offered (B.length c.pending) in let q = E.server_install c.local n cap in
     let post = Chron.driven x.k st x.server c n cap (min x.b.per_drive st.world.work_left) (N.Drive x.server offered cap) q in
     let go = run.go in
     Later.smaller_drives x.client x.server i j h seen x.b x.k x.a hash r post
       (Wait.score x.client x.server x.blank (fun cut -> R.run (go (M.Boundary
         (J.server_next z.client_state (P.successor w) cut))) step store (mac fin) seen)))))
    (ensures (let n = min offered (B.length c.pending) in let q = E.server_install c.local n cap in
     let post = Chron.driven x.k st x.server c n cap (min x.b.per_drive st.world.work_left) (N.Drive x.server offered cap) q in
     G.probability (Chron.run x.b x.k x.a r post) (Hit.hit hash (i,j)) <=.
       R.run run.root step store (mac fin) seen)) =
  let n = min offered (B.length c.pending) in let q = E.server_install c.local n cap in
  let work = min x.b.per_drive st.world.work_left in
  let post = Chron.driven x.k st x.server c n cap work (N.Drive x.server offered cap) q in
  let go = run.go in
  let test z = R.run (go (M.Boundary z)) step store (mac fin) seen in
  let pos z : Lemma (0.0R <=. test z) = R.range (go (M.Boundary z)) step store (mac fin) seen in
  FStar.Classical.forall_intro pos;
  Later.carry x.server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran x.server c (B.take n c.pending) cap work q);
  Later.recursive x.client x.server i j h seen x.b x.k x.a hash r post
    (Wait.score x.client x.server x.blank (fun cut -> test (J.server_next z.client_state (P.successor w) cut)));
  P.compare x.client x.server x.blank src alg kc ks w x.b x.k x.a i j hash st u c offered cap r (J.server_next z.client_state) test;
  let d = P.after x.client x.server x.blank x.b x.k x.a w u sc offered cap r (J.server_next z.client_state) in
  let actual = Sel.action x z.client_state w u sc offered cap r in
  Sel.write_at x z.client_state w (Sel.cut x z) u sc offered cap r ();
  Sel.selected x z w (Map.map_turn M.writing (Map.map_turn Map.Between actual)) ();
  (if V.InstallWrite? w.phase then
    assert (Sel.action x z.client_state w u sc offered cap r == T.Move
      (P.after x.client x.server x.blank x.b x.k x.a w u sc offered cap r (J.server_next z.client_state))) by
      (install_action (quote (w.phase)) (`V.InstallWrite))
   else
    assert (Sel.action x z.client_state w u sc offered cap r == T.Move
      (P.after x.client x.server x.blank x.b x.k x.a w u sc offered cap r (J.server_next z.client_state))) by
      (install_action (quote (w.phase)) (`V.InstallRead)));
  Between.sample d hash key iv go step store (mac fin) seen;
  assert (T.advance hash key iv (M.sample d) go == Draw.bind_draw (D.map (M.Boundary #E.local #x.client) d) go)
    by (FStar.Tactics.trefl ());
  run.writer (T.Move d) ()
