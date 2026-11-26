module Atlas.KeySchedule.ActivePairEarlyRound

open FStar.Real
module Early = Atlas.KeySchedule.ActivePairEarlyDrive
module Net = Atlas.KeySchedule.ActivePairWaitingDrive
module Succ = Atlas.KeySchedule.ActivePairReadSuccessor
module V = Atlas.KeySchedule.ActivePairReaderState
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module Rec = Atlas.KeySchedule.ActivePairRecordTurn
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveChronology
module K = Atlas.KeySchedule.ActiveClientClock
module View = Atlas.KeySchedule.ActivePairReceiveState
module Commit = Atlas.KeySchedule.ActivePairClientCommit
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module P = Atlas.KeySchedule.ActiveTraceProjection
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Score = Atlas.KeySchedule.ActiveGhostScore
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module D = Atlas.KeySchedule.ActiveReceiveDrive
module G = Atlas.KeySchedule.ActiveFragment
module H = Atlas.KeySchedule.ActiveFinishedInstall
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT

let native (#s #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg)
  (x:Early.drive s h alg{x.client <> x.server /\ Hash.realizes x.hash /\ G.parses 16640 x.p}) (i j:nat{i < j})
  (st:C.state E.local{Await.waiting x.client i j st /\ Peer.issued x.server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at x.client == Some c /\ c.live /\ c.side == N.Client /\ E.reads c.local /\
    c.local.pc == E.Client (K.Read x.r.ticks) /\ c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (history:TLS13.Crypto.RandomTrace.trace) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (step:R.handler h db) (mac:Mac.mac{Mac.realizes mac}) (fin:Mac.word) (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (x.r.pre == View.view c.local.conn /\ x.r.physical == c.local.physical /\ x.r.ahead == c.local.ahead /\
    Rd.opens In.capacity c.local.conn.cs_model.model_record.record_read (x.op x.r.pre.seq x.key x.iv) /\
    x.f.cap <= st.world.output_left /\ I.agrees (Pair.pair x.client x.server) (Mon.erase st.world) x.f.world /\
    (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
     let q = E.read c.local history input x.f.cap x.width fuel net app in
     let u = C.driven x.k st x.client c n x.f.cap (min x.b.per_drive st.world.work_left) (N.Drive x.client x.f.offered x.f.cap) q in
     q.outcome == N.Running ==> Later.smaller_drives x.client x.server i j h seen x.b x.k x.a x.hash x.f.remaining u
       (Wait.score x.client x.server x.blank (Wait.clean (x.resume (Early.post x))) (fun st -> x.out st) step store (mac fin) seen))))
    (ensures (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
      let q = E.read c.local history input x.f.cap x.width fuel net app in
      let u = C.driven x.k st x.client c n x.f.cap (min x.b.per_drive st.world.work_left) (N.Drive x.client x.f.offered x.f.cap) q in
      Score.probability (C.run x.b x.k x.a x.f.remaining u) (Hit.hit x.hash (i,j)) <=.
        R.run (Net.run x Frame.initial) step store (mac fin) seen)) =
  let client = x.client in let server = x.server in let b = x.b in let k = x.k in let a = x.a in let f = x.f in
  let n = min f.offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive st.world.work_left in
  let q = E.read c.local history input f.cap x.width fuel net app in
  let u = C.driven k st client c n f.cap work (N.Drive client f.offered f.cap) q in
  assert (I.slot true (Some c) (f.world.at client)); assert (f.cell.pending == c.pending);
  Rec.endpoint #h c.local x.r.ticks history input f.cap x.width fuel net app x.hash x.p (fun _ -> SSProve.Oracle.Ret ());
  P.logs E.project st.past; Atlas.KeySchedule.ActivePairPositions.within j (P.trace E.project st.past);
  Await.silent_client client i j b k a x.hash f.remaining st c f.offered f.cap q;
  if q.outcome <> N.Running then R.range (Net.run x Frame.initial) step store (mac fin) seen else (
    let cs = c.local.conn in let rf = Net.fifo x in let post = Early.post x in let open_ = x.op x.r.pre.seq x.key x.iv in
    Succ.running c.local x.r history input f.cap x.width fuel net app open_ x.p x.hash mac;
    assert (Succ.observed x.r rf.physical rf.buffered rf.left open_ x.p (D.test x.hash mac cs) == post);
    Commit.frame client server b k st f.world x.blank c f.offered f.cap q;
    let shadow = Commit.commit b client x.blank f.world f.cell f.offered f.cap rf.used (K.public_status post.pc) in
    Wait.clean_exact client server x.blank b k a f.remaining u.world shadow (x.resume post) x.hash x.key x.iv (fun st -> x.out st) step store (mac fin) seen;
    Early.exact x;
    let cont = Wait.clean (x.resume post) in
    let value = Wait.score client server x.blank cont (fun st -> x.out st) step store (mac fin) seen in
    let positive (w:N.world E.local) : Lemma (0.0R <=. value (I.Ended w)) =
      R.range (x.out (Wait.red client server x.blank cont (I.Ended w))) step store (mac fin) seen in
    FStar.Classical.forall_intro positive;
    Later.carry server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran client c input f.cap work q);
    Later.recursive client server i j h seen b k a x.hash f.remaining u value;
    Await.drives client (Pair.pair client server) i j x.hash b k a f.remaining u value)
