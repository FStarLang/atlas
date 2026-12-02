module Atlas.KeySchedule.ActivePairFinishedScore

#set-options "--z3rlimit_factor 4"

open FStar.Real
module P = Atlas.KeySchedule.ActivePairWriterFinishedRound
module V = Atlas.KeySchedule.ActivePairWriterState
module Between = Atlas.KeySchedule.ActivePairWriterBetween
module M = Atlas.KeySchedule.ActivePairFlightMachine
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveTargetInteraction
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module F = Atlas.KeySchedule.ActiveServerFinishedWrite
module TW = Atlas.KeySchedule.ActiveTrafficWriter
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module H = Atlas.KeySchedule.ActiveFinishedInstall
module R = Atlas.KeySchedule.ActiveFinishedRouter
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module Cut = Atlas.KeySchedule.ActivePairJournalCut
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module W = Atlas.KeySchedule.ActivePairWriterSteps
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Wait = Atlas.KeySchedule.ActivePairServerTailSchedule
module Draw = Atlas.KeySchedule.ActivePairControllerInterleave
module Chron = Atlas.KeySchedule.ActiveChronology
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Addr = Atlas.KeySchedule.ActiveReportHandle
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution

let value (#client:N.sid) (#db:Type0) (#h:H.handle) (go:M.state E.local client -> R.program h)
  (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) (z:J.boundary E.local) =
  R.run (go (M.Boundary z)) handler store tag seen

let round (#db:Type0) (client server:N.sid{client <> server}) (blank:E.local) (src:Src.source) (alg:C.aead_alg)
  (kc ks:C.secret) (w:P.writer) (i j:nat{i < j}) (hash:Hash.hash{Hash.realizes hash})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (st:Chron.state E.local{Await.waiting client i j st})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\
    W.aligned src alg kc ks w c.local /\ F.enabled c.local.conn /\ (F.writer c.local.conn).alg == alg /\ (F.writer c.local.conn).seq == 3})
  (h:H.handle{Addr.address c.local.conn.cs_model.model_handshake == Some h})
  (seen:list Mac.word{Hist.covered h st.past seen}) (digest:Mac.word{digest == hash (V.finished_input w)})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (resume:V.progress -> I.boundary E.local -> J.boundary E.local)
  (fmt:TW.format alg{TW.correct alg 3 fmt}) (mac:Mac.mac{Mac.realizes mac})
  (key:C.aead_key alg{key == Tr.native alg ks Tr.RecordKey}) (iv:C.aead_nonce{iv == Tr.native alg ks Tr.RecordIV})
  (tag:(Mac.word -> Mac.word){tag == mac (Tr.native alg ks Tr.Finished)})
  (go:M.state E.local client -> R.program h) (handler:R.handler h db) (store:db) :
  Lemma (requires (let n = P.available offered c.pending in let q = E.server_finished_write src c.local n cap in
    let post = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    let pc = P.progress w (F.tag c.local.conn) cap in let seen' = hash (V.finished_input w)::seen in
    P.pending client server blank i j hash b k a remaining post h seen' pc resume (value go handler store tag)))
    (ensures (Some? (u.at server) /\
     (let n = P.available offered c.pending in let q = E.server_finished_write src c.local n cap in
      let post = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
      let next = P.after client server blank b k a remaining w u (Some?.v (u.at server)) offered cap resume in
      G.probability (Chron.run b k a remaining post) (Hit.hit hash (i,j)) <=.
        R.run (T.advance hash key iv (T.Send (V.finished_input w) fmt cap next)
          (fun d -> Draw.bind_draw (D.map (M.Boundary #E.local #client) d) go)) handler store tag seen))) =
  P.compare client server blank src alg kc ks w i j hash b k a st u c h seen offered cap remaining resume
    (value go handler store tag);
  let cell = Some?.v (u.at server) in let n = P.available offered c.pending in
  let next = P.after client server blank b k a remaining w u cell offered cap resume in
  Between.send c.local.conn src.cred.verification_point w.ticks n cap fmt hash mac key iv tag digest next go handler store seen;
  let _,issued = F.issue src.cred.verification_point c.local.conn w.ticks n cap in
  let q = E.server_finished_write src c.local n cap in
  assert (issued.emitted == q.emitted);
  let d = next (F.tag c.local.conn) q.emitted in
  D.expect_ext d (fun z -> R.run (go (M.Boundary z)) handler store tag (digest::seen))
    (value go handler store tag (hash (V.finished_input w)::seen))

module WT = Atlas.KeySchedule.ActivePairWriterTurns
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Checks = Atlas.KeySchedule.ActivePairClientChecks
module Frag = Atlas.KeySchedule.ActiveFragment
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Project = Atlas.KeySchedule.ActiveTraceProjection

let selected (#db:Type0) (client server:N.sid{client <> server}) (blank:E.local) (src:Src.source) (alg:C.aead_alg)
  (kc ks:C.secret) (w:P.writer) (i j:nat{i < j}) (hash:Hash.hash{Hash.realizes hash})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (st:Chron.state E.local{Await.waiting client i j st})
  (u:N.world E.local{u.work_left > 0 /\ I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (sc:N.cell E.local{u.at server == Some sc /\ sc.side == N.Server /\ sc.live})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\
    W.aligned src alg kc ks w c.local /\ F.enabled c.local.conn /\ (F.writer c.local.conn).alg == alg /\ (F.writer c.local.conn).seq == 3})
  (h:H.handle{Addr.address c.local.conn.cs_model.model_handshake == Some h})
  (seen:list Mac.word{Hist.covered h st.past seen}) (offered:nat) (cap:nat{cap <= st.world.output_left /\ cap <= u.output_left}) (remaining:nat)
  (z:J.boundary E.local{z.server_state == V.Live w}) (width:nat -> nat) (parser:Frag.parser) (checks:Checks.checks)
  (op:nat -> S.operation alg (option Rd.opened)) (tools:V.tools alg{TW.correct alg 3 tools.finished})
  (other:J.boundary E.local -> T.turn h alg (M.state E.local client))
  (mac:Mac.mac{Mac.realizes mac}) (key:C.aead_key alg{key == Tr.native alg ks Tr.RecordKey})
  (iv:C.aead_nonce{iv == Tr.native alg ks Tr.RecordIV}) (fin:Mac.word{fin == Tr.native alg ks Tr.Finished})
  (handler:R.handler h db) (store:db)
  (run:WT.execution E.local db client h alg (M.choose client server blank b k a width parser checks op tools other)
    z hash key iv handler mac fin store seen) :
  Lemma (requires (let cut = Mon.boundary (Mask.redact client server blank z.cut) in
    (match cut with | I.DriveAt _ id _ _ _ -> id == server | _ -> False) /\
    Mon.boundary (Mask.redact client server blank cut) == I.DriveAt u server offered cap remaining /\
    Peer.issued server j h (Project.trace E.project st.past) /\
    (let n = P.available offered c.pending in let q = E.server_finished_write src c.local n cap in
     let post = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
     let seen' = hash (V.finished_input w)::seen in
     let pc = P.progress w (F.tag c.local.conn) cap in
     Later.smaller_drives client server i j h seen' b k a hash remaining post
       (Wait.score client server blank (fun cut -> value run.go handler store (mac fin)
         seen' (J.server_next z.client_state pc cut))))))
    (ensures (let n = P.available offered c.pending in let q = E.server_finished_write src c.local n cap in
      let post = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
      G.probability (Chron.run b k a remaining post) (Hit.hit hash (i,j)) <=.
        R.run run.root handler store (mac fin) seen)) =
  let resume = J.server_next z.client_state in
  let n = P.available offered c.pending in let q = E.server_finished_write src c.local n cap in
  let work = min b.per_drive st.world.work_left in
  let post = Chron.driven k st server c n cap work (N.Drive server offered cap) q in
  W.production client server src alg kc ks b k a st u blank c w offered cap remaining h hash seen;
  Later.carry server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran server c (B.take n c.pending) cap work q);
  let seen' = hash (V.finished_input w)::seen in [@@FStar.Attributes.inline_let_vc] let go = run.go in
  let nonnegative (z:J.boundary E.local) : Lemma (0.0R <=. value go handler store (mac fin) seen' z) =
    R.range (go (M.Boundary z)) handler store (mac fin) seen' in
  FStar.Classical.forall_intro nonnegative;
  P.pending_at_smaller_drives client server blank i j hash b k a remaining post h seen'
    (P.progress w (F.tag c.local.conn) cap) resume (value go handler store (mac fin));
  round client server blank src alg kc ks w i j hash b k a st u c h seen (hash (V.finished_input w)) offered cap remaining
    resume tools.finished mac key iv (mac fin) go handler store;
  let turn:T.turn h alg (D.dist (J.boundary E.local)) =
    T.Send (V.finished_input w) tools.finished cap (P.after client server blank b k a remaining w u sc offered cap resume) in
  [@@FStar.Attributes.inline_let_vc] let after d = Draw.bind_draw (D.map (M.Boundary #E.local #client) d) go in
  assert (Some?.v (u.at server) == sc);
  assert (G.probability (Chron.run b k a remaining post) (Hit.hit hash (i,j)) <=.
    R.run (T.advance hash key iv turn after) handler store (mac fin) seen);
  let cfg:Sel.config E.local alg h = {Sel.client=client;server;blank;b;k;a;width;p=parser;checks;op;tools;other} in
  let cut = Sel.cut cfg z in
  Sel.write_at cfg z.client_state w cut u sc offered cap remaining ();
  let actual = Sel.action cfg z.client_state w u sc offered cap remaining in
  Sel.selected cfg z w (Map.map_turn M.writing (Map.map_turn Map.Between actual)) ();
  assert (Sel.action cfg z.client_state w u sc offered cap remaining ==
    T.Send (V.finished_input w) cfg.tools.finished cap (P.after cfg.client cfg.server cfg.blank cfg.b cfg.k cfg.a remaining
      w u sc offered cap (J.server_next z.client_state))) by (
    FStar.Tactics.norm [delta_only [`%Sel.action;`%Atlas.KeySchedule.ActivePairServerWriter.drive;`%V.dispatch;`%P.after]; iota; zeta];
    FStar.Tactics.grewrite (quote (w.phase)) (`V.Finished);
    FStar.Tactics.trefl ());
  run.writer turn ();
  assert (R.run (T.advance hash key iv turn after) handler store (mac fin) seen <=.
    R.run run.root handler store (mac fin) seen)
