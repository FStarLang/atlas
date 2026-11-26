module Atlas.KeySchedule.ActivePairWaitingRound

open FStar.Real
module WD = Atlas.KeySchedule.ActivePairWaitingDrive
module V = Atlas.KeySchedule.ActivePairReaderState
module RR = Atlas.KeySchedule.ActivePairReadResume
module Round = Atlas.KeySchedule.ActivePairReadRound
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Chron = Atlas.KeySchedule.ActiveChronology
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module P = Atlas.KeySchedule.ActiveTraceProjection
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module R = Atlas.KeySchedule.ActiveFinishedRouter
module S = Atlas.KeySchedule.ActiveSiblingRecords
module G = Atlas.KeySchedule.ActiveFragment
module A = Atlas.KeySchedule.ActiveReceiveDrive
module K = Atlas.KeySchedule.ActiveClientClock
module View = Atlas.KeySchedule.ActivePairReceiveState
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Enc = Atlas.KeySchedule.Encoding
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module Prob = Atlas.KeySchedule.ActiveGhostScore
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT

let native (#s #db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (x:WD.drive s h alg{x.client <> x.server /\ Hash.realizes x.hash /\ G.parses 16640 x.p})
  (i j:nat{i < j}) (st:Chron.state E.local{Await.waiting x.client i j st /\ Peer.issued x.server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at x.client == Some c /\ c.live /\ c.side == N.Client /\ E.reads c.local /\
    c.local.pc == E.Client (K.Read x.r.ticks) /\ c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (history:TLS13.Crypto.RandomTrace.trace) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (step:R.handler h db) (mac:Mac.mac{Mac.realizes mac}) (fin:Mac.word) (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (x.r.pre == View.view c.local.conn /\ x.r.physical == c.local.physical /\ x.r.ahead == c.local.ahead /\
    x.f.cap <= st.world.output_left /\ I.agrees (Pair.pair x.client x.server) (Mon.erase st.world) x.f.world /\
    (let cs = c.local.conn in let rd = cs.cs_model.model_record.record_read in
     let keys = Tr.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
     rd.alg == alg /\ x.key == keys Tr.RecordKey /\ x.iv == keys Tr.RecordIV /\ fin == keys Tr.Finished /\
     x.op x.r.pre.seq == S.open_record alg x.r.pre.seq Ingress.capacity) /\
    (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
     let q = E.read c.local history input x.f.cap x.width fuel net app in
     let u = Chron.driven x.k st x.client c n x.f.cap (min x.b.per_drive st.world.work_left) (N.Drive x.client x.f.offered x.f.cap) q in
     let f = WD.fifo x in let t = V.transcript x.r in
     let v = RR.observed f.left x.r.pre.meta x.r.pre.seq (B.length t) x.r.pre.buf x.p (x.op x.r.pre.seq x.key x.iv)
       (Enc.from_bytes f.buffered) (A.test x.hash mac c.local.conn) in
     q.milestones == [] /\ q.outcome == N.Running ==> Later.smaller_drives x.client x.server i j h seen x.b x.k x.a x.hash x.f.remaining u
       (Wait.score x.client x.server x.blank (Wait.clean (x.resume (WD.post x v))) (fun st -> x.out st) step store (mac fin) seen))))
    (ensures (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
      let q = E.read c.local history input x.f.cap x.width fuel net app in
      let u = Chron.driven x.k st x.client c n x.f.cap (min x.b.per_drive st.world.work_left) (N.Drive x.client x.f.offered x.f.cap) q in
      Prob.probability (Chron.run x.b x.k x.a x.f.remaining u) (Hit.hit x.hash (i,j)) <=.
        R.run (WD.run x Frame.initial) step store (mac fin) seen)) =
  assert (I.slot true (Some c) (x.f.world.at x.client));
  assert (x.f.cell.pending == c.pending);
  [@@FStar.Attributes.inline_let_vc] let after v = x.resume (WD.post x v) in
  Round.round x.client x.server x.blank i j x.b x.k x.a x.f.remaining st x.f.world c x.r.ticks x.f.offered x.f.cap
    history x.width fuel net app (V.transcript x.r) x.p x.hash mac after (fun st -> x.out st) step store seen;
  [@@FStar.Attributes.inline_let_vc] let f = WD.fifo x in
  assert (V.used x.f.cell x.f.offered x.r x.width == f.used);
  [@@FStar.Attributes.inline_let_vc] let resume = RR.next #s #h #alg x.client x.server x.blank x.b x.k x.a x.f.remaining x.f.world x.f.cell
    x.f.offered x.f.cap f.used x.r.ticks after in
  assert (resume == WD.wait x) by (FStar.Tactics.norm [delta_only [`%WD.wait]; iota; zeta]; FStar.Tactics.trefl ());
  WD.route x step mac fin store seen
