module Atlas.KeySchedule.ActivePairDrainDrive

#set-options "--z3rlimit_factor 4"

open FStar.Real
module V = Atlas.KeySchedule.ActivePairReaderState
module Turns = Atlas.KeySchedule.ActivePairReaderTurns
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module Charge = Atlas.KeySchedule.ActivePairReceiptCharge
module H = Atlas.KeySchedule.ActiveFinishedInstall
module R = Atlas.KeySchedule.ActiveFinishedRouter
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveChronology
module K = Atlas.KeySchedule.ActiveClientClock
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module P = Atlas.KeySchedule.ActiveTraceProjection
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Score = Atlas.KeySchedule.ActiveGhostScore
module View = Atlas.KeySchedule.ActivePairReceiveState
module A = Atlas.KeySchedule.ActiveReceiveCheck
module G = Atlas.KeySchedule.ActiveFragment
module Local = Atlas.KeySchedule.ActivePairClientChecks
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module DR = Atlas.KeySchedule.ActivePairDrainResume
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes

let compare (#s #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg)
  (client server:N.sid{client <> server}) (blank:E.local) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:C.state E.local{Await.waiting client i j st /\ Peer.issued server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live /\ E.synchronized c.local /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent c.local.conn /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (f:Frame.frame E.local client{I.agrees (Pair.pair client server) (Mon.erase st.world) f.world /\ f.cap <= st.world.output_left})
  (r:V.reader{r.operation == V.LocalDrain /\ c.local.pc == E.Client (K.Drain r.ticks) /\ r.pre == View.view c.local.conn})
  (history:TLS13.Crypto.RandomTrace.trace) (width:nat -> nat) (p:G.parser{G.parses 16640 p})
  (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:V.result -> I.boundary E.local -> s) (go:s -> R.program h)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (fin:Mac.word{fin == TLS13.Keys.finished_key (Some?.v c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret})
  (key:Cr.aead_key alg) (iv:Cr.aead_nonce) (step:R.handler h db) (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (let n = min f.offered (B.length c.pending) in let q = E.client_drain c.local history n f.cap in
    let native = C.driven k st client c n f.cap (min b.per_drive st.world.work_left) (N.Drive client f.offered f.cap) q in
    let v = A.eval (A.pending p c.local.conn) (A.verified mac fin (hash (V.transcript r))) in
    q.milestones == [] /\ q.outcome == N.Running ==> Later.smaller_drives client server i j h seen b k a hash f.remaining native
      (Wait.score client server blank (Wait.clean (resume (V.drain_result r v))) (fun st -> go st) step store (mac fin) seen)))
    (ensures (let n = min f.offered (B.length c.pending) in let q = E.client_drain c.local history n f.cap in
      let native = C.driven k st client c n f.cap (min b.per_drive st.world.work_left) (N.Drive client f.offered f.cap) q in
      Score.probability (C.run b k a f.remaining native) (Hit.hit hash (i,j)) <=.
        R.run (Turns.drive client server blank b k a width p checks op resume f r hash key iv go Frame.initial) step store (mac fin) seen)) =
  let t = V.transcript r in let cs = c.local.conn in let m = r.pre.meta in let buf = r.pre.buf in
  let after v = resume (V.drain_result r v) in
  Charge.drain_round client server blank i j b k a f.remaining st f.world c r.ticks f.offered f.cap history
    hash mac t p after (fun st -> go st) step store seen key iv;
  let wait = DR.next #s #h #alg client server blank b k a f.remaining f.world f.cell f.offered f.cap (r.ticks-1) m buf after in
  DR.score hash key iv t m r.pre.seq buf p (DR.follow hash key iv wait (fun st -> go st)) step store mac fin seen;
  Turns.drain client server blank b k a width p checks op resume f r hash key iv go step mac fin store seen;
  let n = min f.offered (B.length c.pending) in let q = E.client_drain c.local history n f.cap in
  let traffic = (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let test = A.verified mac fin (hash t) in
  A.agrees cs hash mac traffic;
  Atlas.KeySchedule.ActiveClientDrain.generates cs history r.ticks;
  V.drain_exact r cs q.local'.conn p test;
  DR.exact client server blank b k a f.remaining st f.world c r.ticks f.offered f.cap history p hash mac t key iv
    after (fun st -> go st) step store seen

module J = Atlas.KeySchedule.ActivePairFlightBoundary
module M = Atlas.KeySchedule.ActivePairFlightMachine
module W = Atlas.KeySchedule.ActivePairWriterState
module T = Atlas.KeySchedule.ActiveTargetInteraction

let selected (#db:Type0) (#h:H.handle) (#alg:Cr.aead_alg)
  (client server:N.sid{client <> server}) (blank:E.local) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:C.state E.local{Await.waiting client i j st /\ Peer.issued server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live /\ E.synchronized c.local /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent c.local.conn /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (f:Frame.frame E.local client{I.agrees (Pair.pair client server) (Mon.erase st.world) f.world /\ f.cap <= st.world.output_left})
  (r:V.reader{r.operation == V.LocalDrain /\ c.local.pc == E.Client (K.Drain r.ticks) /\ r.pre == View.view c.local.conn})
  (history:TLS13.Crypto.RandomTrace.trace) (width:nat -> nat) (p:G.parser{G.parses 16640 p})
  (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (z:J.boundary E.local) (tools:W.tools alg) (other:J.boundary E.local -> T.turn h alg (M.state E.local client))
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (fin:Mac.word{fin == TLS13.Keys.finished_key (Some?.v c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret})
  (key:Cr.aead_key alg) (iv:Cr.aead_nonce) (pad:nat) (turns:nat{pad+3 <= turns})
  (step:R.handler h db) (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (let cut = Mon.boundary (Pair.redact client server blank z.cut) in
    (match cut with | I.DriveAt _ sid _ _ _ -> sid == client | _ -> False) /\
    (match z.client_state.projection with | None -> False | Some pre ->
      V.prepare z.client_state.pc pre z.client_state.physical' z.client_state.ahead' == Some r) /\
    Frame.select client server blank cut == Some f /\
    (let n = min f.offered (B.length c.pending) in let q = E.client_drain c.local history n f.cap in
     let native = C.driven k st client c n f.cap (min b.per_drive st.world.work_left) (N.Drive client f.offered f.cap) q in
     let v = A.eval (A.pending p c.local.conn) (A.verified mac fin (hash (V.transcript r))) in
     let choose = M.choose client server blank b k a width p checks op tools other in
     let go (z:J.boundary E.local) = T.run choose hash key iv pad (M.Boundary z) in
     q.milestones == [] /\ q.outcome == N.Running ==> Later.smaller_drives client server i j h seen b k a hash f.remaining native
       (Wait.score client server blank (Wait.clean (J.client_next z.server_state (V.drain_result r v))) (fun st -> go st) step store (mac fin) seen))))
    (ensures (let n = min f.offered (B.length c.pending) in let q = E.client_drain c.local history n f.cap in
      let native = C.driven k st client c n f.cap (min b.per_drive st.world.work_left) (N.Drive client f.offered f.cap) q in
      let choose = M.choose client server blank b k a width p checks op tools other in
      Score.probability (C.run b k a f.remaining native) (Hit.hit hash (i,j)) <=.
        R.run (T.run choose hash key iv turns (M.Boundary z)) step store (mac fin) seen)) =
  let choose = M.choose client server blank b k a width p checks op tools other in
  let go (z:J.boundary E.local) = T.run choose hash key iv pad (M.Boundary z) in
  compare client server blank i j b k a st c f r history width p checks op (J.client_next z.server_state) go
    hash mac fin key iv step store seen;
  let padded (z:J.boundary E.local) (n:nat{pad <= n}) (db':db) (hist:list Mac.word) :
    Lemma (R.run (go z) step db' (mac fin) hist <=. R.run (T.run choose hash key iv n (M.Boundary z)) step db' (mac fin) hist) =
    Atlas.KeySchedule.ActivePairTurnScore.monotone choose hash key iv pad n step mac fin (M.Boundary z) db' hist in
  FStar.Classical.forall_intro_4 padded;
  Turns.selected client server blank b k a width p checks op tools other z f r hash key iv go pad turns step mac fin store seen
