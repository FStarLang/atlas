module Atlas.KeySchedule.ActivePairJointRead

module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairWriterState
module View = Atlas.KeySchedule.ActivePairReceiveState
module Net = Atlas.KeySchedule.ActivePairWaitingDrive
module Round = Atlas.KeySchedule.ActivePairNetworkRound
module S = Atlas.KeySchedule.ActivePairReadSuccessor
module Continue = Atlas.KeySchedule.ActivePairReaderContinuation
module Drive = Atlas.KeySchedule.ActiveReceiveDrive
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module K = Atlas.KeySchedule.ActiveClientClock
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module SZ = FStar.SizeT
module L = FStar.List.Tot

private let same_post (#s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (x:Net.network s h alg) (mac:Mac.mac) (st:CS.connection_state) :
  Lemma (let f = Net.fifo x in
    Round.post x mac st == S.observed x.r f.physical f.buffered f.left
      (x.op x.r.pre.seq x.key x.iv) x.p (Drive.test x.hash mac st)) =
  let f = Net.fifo x in
  if x.r.pre.meta.control = Atlas.KeySchedule.ActiveWaitingFinished.waiting then (
    if f.left = 0 then () else ())
  else if f.left = 0 then () else ()

let committed (#s:Type0) (#h:H.handle) (g:J.issued) (rd:V.result) (w:W.progress)
  (x:Net.network s h g.alg{x.client == g.client /\ x.server == g.server /\ Hash.realizes x.hash /\ G.parses 16640 x.p})
  (st:T.state E.local{J.joint g None rd w st /\ x.f.cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at g.client == Some c /\ c.live /\ c.side == N.Client /\ c.intended == g.client_point /\
    E.reads c.local /\ c.local.pc == E.Client (K.Read x.r.ticks) /\ x.r.pre == View.view c.local.conn /\
    x.r.physical == c.local.physical /\ x.r.ahead == c.local.ahead /\ x.f.cell.pending == c.pending /\
    Rd.opens In.capacity c.local.conn.cs_model.model_record.record_read (x.op x.r.pre.seq x.key x.iv)})
  (history:RT.trace) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
    let q = E.read c.local history input x.f.cap x.width fuel net app in let post = Round.post x mac c.local.conn in
    q.milestones == [] ==> J.joint g None post w (T.driven x.k st g.client c n x.f.cap
      (min x.b.per_drive st.world.work_left) (N.Drive g.client x.f.offered x.f.cap) q)) =
  let n = min x.f.offered (B.length c.pending) in let input = B.take n c.pending in
  let q = E.read c.local history input x.f.cap x.width fuel net app in
  J.client_selected g None rd st c;
  same_post x mac c.local.conn;
  let post = Round.post x mac c.local.conn in
  if q.milestones = [] then (
    Continue.network g rd c.local x.r history input x.f.cap x.width fuel net app
      (x.op x.r.pre.seq x.key x.iv) x.p x.hash mac;
    assert (x.r.pre.seq <= L.length st.past);
    assert (V.sequence_bound (x.r.pre.seq+1) post);
    (match post.projection with | Some _ | None -> ());
    J.client_step g None post w x.k x.b st c x.f.offered x.f.cap q)
