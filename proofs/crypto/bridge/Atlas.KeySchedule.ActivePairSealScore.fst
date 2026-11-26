module Atlas.KeySchedule.ActivePairSealScore

open FStar.Real
module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module P = Atlas.KeySchedule.ActivePairWriterOutputRound
module Out = Atlas.KeySchedule.ActivePairEncryptedFlight
module Write = Atlas.KeySchedule.ActivePairControllerWrite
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
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActiveGhostScore
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Tr = Atlas.KeySchedule.ActiveTrafficFinished

let format (#alg:C.aead_alg) (tools:V.tools alg) (w:P.writing) = P.selected_format tools w

let next (#alg:C.aead_alg) (#h:H.handle) (x:Sel.config E.local alg h) (z:J.boundary E.local) (w:P.writing)
  (u:N.world E.local) (sc:N.cell E.local) (o:nat) (cap:nat{cap <= u.output_left}) (r:nat) =
  V.written x.b x.server x.blank w u sc o cap
    (fun pc -> V.scheduled x.client x.server x.blank x.b x.k x.a r (J.server_next z.client_state pc)) (P.next_phase w)

private let reduce_phase (lhs rhs:FStar.Tactics.term) : FStar.Tactics.Tac unit =
  FStar.Tactics.norm [delta_only [`%Sel.action;`%Atlas.KeySchedule.ActivePairServerWriter.drive;`%V.dispatch;
    `%next;`%P.next_phase;`%format;`%P.selected_format]; iota; zeta];
  FStar.Tactics.grewrite lhs rhs; FStar.Tactics.trefl ()

let selected (#db:Type0) (#h:H.handle) (#alg:C.aead_alg) (src:Src.source)
  (chain:Atlas.KeySchedule.ServerFlight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (x:Sel.config E.local alg h{x.client <> x.server})
  (kc ks:C.secret) (i j:nat{i < j}) (hash:Hash.hash)
  (st:Chron.state E.local{Await.waiting x.client i j st /\ Peer.issued x.server j h (Proj.trace E.project st.past)})
  (c:N.cell E.local{st.world.at x.server == Some c /\ c.live /\ c.side == N.Server})
  (w:P.writing{W.aligned src alg kc ks w c.local /\ format x.tools w == P.format w alg chain})
  (z:J.boundary E.local{z.server_state == V.Live w})
  (u:N.world E.local{u.work_left > 0 /\ I.agrees (Mask.pair x.client x.server) (Mon.erase st.world) u})
  (sc:N.cell E.local{u.at x.server == Some sc /\ sc.live /\ sc.side == N.Server})
  (o:nat) (cap:nat{cap <= st.world.output_left /\ cap <= u.output_left}) (r:nat)
  (key:C.aead_key alg{key == Tr.native alg ks Tr.RecordKey}) (iv:C.aead_nonce{iv == Tr.native alg ks Tr.RecordIV})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word)
  (store:db) (seen:list Mac.word{Hist.covered h st.past seen})
  (run:WT.execution E.local db x.client h alg (Sel.choose x) z hash key iv step mac fin store seen) :
  Lemma (requires (let cut = Sel.cut x z in
    (match cut with | I.DriveAt _ id _ _ _ -> id == x.server | _ -> False) /\
    Mon.boundary (Mask.redact x.client x.server x.blank cut) == I.DriveAt u x.server o cap r /\
    (let n = W.offered_length o c.pending in let q = P.native src alg kc ks chain w c.local n cap in
     let post = Chron.driven x.k st x.server c n cap (min x.b.per_drive st.world.work_left) (N.Drive x.server o cap) q in
     let out = Out.write (format x.tools w) w.transcript w.ticks cap key iv in let pc = P.successor w out in
     let go = run.go in
     Later.smaller_drives x.client x.server i j h seen x.b x.k x.a hash r post
       (Wait.score x.client x.server x.blank (fun cut -> R.run (go (M.Boundary (J.server_next z.client_state pc cut)))
         step store (mac fin) seen)))))
    (ensures (let n = W.offered_length o c.pending in let q = P.native src alg kc ks chain w c.local n cap in
      let post = Chron.driven x.k st x.server c n cap (min x.b.per_drive st.world.work_left) (N.Drive x.server o cap) q in
      G.probability (Chron.run x.b x.k x.a r post) (Hit.hit hash (i,j)) <=.
        R.run run.root step store (mac fin) seen)) =
  let n = W.offered_length o c.pending in let work = min x.b.per_drive st.world.work_left in
  let q = P.native src alg kc ks chain w c.local n cap in
  let post = Chron.driven x.k st x.server c n cap work (N.Drive x.server o cap) q in
  [@@FStar.Attributes.inline_let_vc] let go = run.go in
  let test z = R.run (go (M.Boundary z)) step store (mac fin) seen in
  let pos z : Lemma (0.0R <=. test z) = R.range (go (M.Boundary z)) step store (mac fin) seen in
  FStar.Classical.forall_intro pos;
  let fmt = format x.tools w in let out = Out.write fmt w.transcript w.ticks cap key iv in
  let pc = P.successor w out in let resume = J.server_next z.client_state pc in
  Later.carry x.server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran x.server c (B.take n c.pending) cap work q);
  Later.recursive x.client x.server i j h seen x.b x.k x.a hash r post
    (Wait.score x.client x.server x.blank (fun cut -> test (resume cut)));
  P.compare x.client x.server x.blank i j hash x.b x.k x.a st u c o cap r q out resume test;
  let cont = next x z w u sc o cap r in
  assert (cont out == V.scheduled x.client x.server x.blank x.b x.k x.a r resume
    (Out.committed x.b x.server x.blank u sc o cap out));
  let actual = Sel.action x z.client_state w u sc o cap r in
  Sel.write_at x z.client_state w (Sel.cut x z) u sc o cap r ();
  Sel.selected x z w (Map.map_turn M.writing (Map.map_turn Map.Between actual)) ();
  (match w.phase with
   | V.Extensions ->
     assert (Sel.action x z.client_state w u sc o cap r == Map.map_turn (next x z w u sc o cap r)
       (Write.seal #h (format x.tools w) w.transcript w.ticks cap)) by (reduce_phase (quote (w.phase)) (`V.Extensions))
   | V.Certificate ->
     assert (Sel.action x z.client_state w u sc o cap r == Map.map_turn (next x z w u sc o cap r)
       (Write.seal #h (format x.tools w) w.transcript w.ticks cap)) by (reduce_phase (quote (w.phase)) (`V.Certificate))
   | V.CertificateVerify bytes ->
     assert (Sel.action x z.client_state w u sc o cap r == Map.map_turn (next x z w u sc o cap r)
       (Write.seal #h (format x.tools w) w.transcript w.ticks cap)) by (reduce_phase (quote (w.phase)) (quote (V.CertificateVerify bytes))));
  Between.seal fmt w.transcript w.ticks cap cont hash key iv go step store (mac fin) seen;
  run.writer (Map.map_turn cont (Write.seal #h fmt w.transcript w.ticks cap)) ()
