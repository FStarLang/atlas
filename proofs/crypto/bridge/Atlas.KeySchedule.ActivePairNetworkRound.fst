module Atlas.KeySchedule.ActivePairNetworkRound

open FStar.Real
module Net = Atlas.KeySchedule.ActivePairWaitingDrive
module Early = Atlas.KeySchedule.ActivePairEarlyDrive
module ER = Atlas.KeySchedule.ActivePairEarlyRound
module WR = Atlas.KeySchedule.ActivePairWaitingRound
module RR = Atlas.KeySchedule.ActivePairReadResume
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module W = Atlas.KeySchedule.ActiveWaitingFinished
module S = Atlas.KeySchedule.ActiveSiblingRecords
module In = Atlas.KeySchedule.ActiveClientIngress
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module G = Atlas.KeySchedule.ActiveFragment
module D = Atlas.KeySchedule.ActiveReceiveDrive
module Enc = Atlas.KeySchedule.Encoding
module Chron = Atlas.KeySchedule.ActiveChronology
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module P = Atlas.KeySchedule.ActiveTraceProjection
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module I = Atlas.KeySchedule.ActivePairInterleaving
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module R = Atlas.KeySchedule.ActiveFinishedRouter
module T = Atlas.KeySchedule.ActiveTargetInteraction
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Prob = Atlas.KeySchedule.ActiveGhostScore
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT

let post (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:Net.network s h alg) (mac:Mac.mac) (cs:CS.connection_state) =
  if x.r.pre.meta.control = W.waiting then
    let f = Net.fifo x in let m = x.r.pre.meta in let seq = x.r.pre.seq in let t = V.transcript x.r in
    let v = RR.observed f.left m seq (B.length t) x.r.pre.buf x.p (x.op seq x.key x.iv)
      (Enc.from_bytes f.buffered) (D.test x.hash mac cs) in Net.post x v
  else Early.post x

let selected (#db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (x:Net.network (J.boundary E.local) h alg{x.client <> x.server /\ Hash.realizes x.hash /\ G.parses 16640 x.p})
  (z:J.boundary E.local{x.resume == J.client_next z.server_state}) (tools:Writer.tools alg)
  (other:J.boundary E.local -> T.turn h alg (M.state E.local x.client)) (pad:nat) (turns:nat{pad+3 <= turns})
  (i j:nat{i < j}) (st:Chron.state E.local{Await.waiting x.client i j st /\ Peer.issued x.server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at x.client == Some c /\ c.live /\ c.side == N.Client /\ E.reads c.local /\
    c.local.pc == E.Client (K.Read x.r.ticks) /\ c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (history:TLS13.Crypto.RandomTrace.trace) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (step:R.handler h db) (mac:Mac.mac{Mac.realizes mac}) (fin:Mac.word) (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (x.r.pre == View.view c.local.conn /\ x.r.physical == c.local.physical /\ x.r.ahead == c.local.ahead /\
    x.f.cap <= st.world.output_left /\ I.agrees (Mask.pair x.client x.server) (Mon.erase st.world) x.f.world /\
    (let cut = Mon.boundary (Mask.redact x.client x.server x.blank z.cut) in
     (match cut with | I.DriveAt _ sid _ _ _ -> sid == x.client | _ -> False) /\
     (match z.client_state.projection with | None -> False | Some pre ->
       V.prepare z.client_state.pc pre z.client_state.physical' z.client_state.ahead' == Some x.r) /\
     Frame.select x.client x.server x.blank cut == Some x.f) /\
    (let choose = M.choose x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op tools other in
     forall st. x.out st == T.run choose x.hash x.key x.iv pad (M.Boundary st)) /\
    (let cs = c.local.conn in let rd = cs.cs_model.model_record.record_read in
     let keys = Tr.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
     rd.alg == alg /\ x.key == keys Tr.RecordKey /\ x.iv == keys Tr.RecordIV /\ fin == keys Tr.Finished /\
     x.op x.r.pre.seq == S.open_record alg x.r.pre.seq In.capacity) /\
    (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
     let q = E.read c.local history input x.f.cap x.width fuel net app in
     let u = Chron.driven x.k st x.client c n x.f.cap (min x.b.per_drive st.world.work_left) (N.Drive x.client x.f.offered x.f.cap) q in
     q.milestones == [] /\ q.outcome == N.Running ==> Later.smaller_drives x.client x.server i j h seen x.b x.k x.a x.hash x.f.remaining u
       (Wait.score x.client x.server x.blank (Wait.clean (x.resume (post x mac c.local.conn))) (fun st -> x.out st) step store (mac fin) seen))))
    (ensures (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
      let q = E.read c.local history input x.f.cap x.width fuel net app in
      let u = Chron.driven x.k st x.client c n x.f.cap (min x.b.per_drive st.world.work_left) (N.Drive x.client x.f.offered x.f.cap) q in
      let choose = M.choose x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op tools other in
      Prob.probability (Chron.run x.b x.k x.a x.f.remaining u) (Hit.hit x.hash (i,j)) <=.
        R.run (T.run choose x.hash x.key x.iv turns (M.Boundary z)) step store (mac fin) seen)) =
  Net.selected x z tools other pad turns step mac fin store seen;
  if x.r.pre.meta.control = W.waiting then WR.native x i j st c history fuel net app step mac fin store seen else (
    let cs = c.local.conn in let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
    S.client_reader cs;
    Atlas.KeySchedule.ActivePairRecordTurn.endpoint #h c.local x.r.ticks history input x.f.cap x.width fuel net app x.hash x.p
      (fun _ -> SSProve.Oracle.Ret ());
    ER.native x i j st c history fuel net app step mac fin store seen)
