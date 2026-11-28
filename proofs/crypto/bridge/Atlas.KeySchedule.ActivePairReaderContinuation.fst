module Atlas.KeySchedule.ActivePairReaderContinuation

module J = Atlas.KeySchedule.ActivePairJointState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module Receipt = Atlas.KeySchedule.ActivePairReaderReceipt
module Frame = Atlas.KeySchedule.ActivePairReaderFrameState
module S = Atlas.KeySchedule.ActivePairReadSuccessor
module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ActiveReadSchedule
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module In = Atlas.KeySchedule.ActiveClientIngress
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Drive = Atlas.KeySchedule.ActiveReceiveDrive
module Check = Atlas.KeySchedule.ActiveReceiveCheck
module CR = Atlas.KeySchedule.ActiveClientReadStep
module Drain = Atlas.KeySchedule.ActiveClientDrain
module DR = TLS13.Impl.Client.DrainReplay
module CT = TLS13.Impl.Client.Types
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module SZ = FStar.SizeT

let network_at (g:J.reading) (rd:V.result) (ep:E.local{J.installed_at g rd ep /\ E.reads ep})
  (r:V.reader{ep.pc == E.Client (K.Read r.ticks) /\ r.pre == View.view ep.conn /\
    r.physical == ep.physical /\ r.ahead == ep.ahead})
  (h:RT.trace) (input:B.bytes) (cap:nat) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (net app:B.bytes) (op:Rd.opener{Rd.opens In.capacity ep.conn.cs_model.model_record.record_read op})
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.read ep h input cap width other net app in
    let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
    let post = S.observed r f.physical f.buffered f.left op p (Drive.test hash mac ep.conn) in
    q.outcome == N.Running /\ q.milestones == [] ==> J.installed_at g post q.local' /\ V.sequence_bound (r.pre.seq+1) post) =
  let q = E.read ep h input cap width other net app in
  if q.outcome = N.Running && q.milestones = [] then (
    Receipt.quiet ep.conn (Proj.quantum E.project q);
    S.running ep r h input cap width other net app op p hash mac;
    let t = SZ.uint_to_t r.ticks in
    CR.receipt ep.conn h input ep.ahead width t net app cap;
    let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
    let pc,left,a = CR.client_quantum ep.conn h input ep.ahead width t net app cap in
    assert (a == Proj.quantum E.project q /\ q.local'.pc == E.Client pc);
    eliminate exists (resp:CT.client_buffer_response). DR.network ep.conn a.local' resp f.buffered net net app app /\
      SZ.v resp.consumed_len <= B.length f.buffered /\ a.consumed == f.used /\ left == B.drop (SZ.v resp.consumed_len) f.buffered /\
      pc == (if resp.response.status = CT.StepOk then K.boundary (r.ticks-1) a.local'
        else K.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowStepFailed)
    with (assert (resp.response.status == CT.StepOk);
      Frame.network ep.conn a.local' In.capacity f.buffered op resp net app;
      assert (pc == K.Tick (r.ticks-1) /\ SZ.fits (r.ticks-1))))

let drain_at (g:J.reading) (rd:V.result) (ep:E.local{J.installed_at g rd ep})
  (r:V.reader{ep.pc == E.Client (K.Drain r.ticks) /\ r.pre == View.view ep.conn /\
    r.physical == ep.physical /\ r.ahead == ep.ahead})
  (h:RT.trace) (av cap:nat) (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash})
  (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.client_drain ep h av cap in
    let a = Check.eval (Check.pending p ep.conn) (Drive.test hash mac ep.conn) in let post = V.drain_result r a in
    q.outcome == N.Running /\ q.milestones == [] ==> J.installed_at g post q.local' /\ V.sequence_bound r.pre.seq post) =
  let q = E.client_drain ep h av cap in
  if q.outcome = N.Running && q.milestones = [] then (
    Receipt.quiet ep.conn (Proj.quantum E.project q);
    Drain.generates ep.conn h r.ticks;
    Frame.drain ep.conn q.local'.conn;
    Atlas.KeySchedule.ActivePairReaderRoom.room ep.conn;
    Check.agrees ep.conn hash mac g.ks;
    V.drain_exact r ep.conn q.local'.conn p (Drive.test hash mac ep.conn);
    V.drain_bound r (Check.eval (Check.pending p ep.conn) (Drive.test hash mac ep.conn));
    assert (r.ticks > 1 /\ SZ.fits (r.ticks-1)))

let network (g:J.issued) (rd:V.result) (ep:E.local{J.installed g rd ep /\ E.reads ep})
  (r:V.reader{ep.pc == E.Client (K.Read r.ticks) /\ r.pre == View.view ep.conn /\
    r.physical == ep.physical /\ r.ahead == ep.ahead})
  (h:RT.trace) (input:B.bytes) (cap:nat) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (net app:B.bytes) (op:Rd.opener{Rd.opens In.capacity ep.conn.cs_model.model_record.record_read op})
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.read ep h input cap width other net app in
    let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
    let post = S.observed r f.physical f.buffered f.left op p (Drive.test hash mac ep.conn) in
    q.outcome == N.Running /\ q.milestones == [] ==> J.installed g post q.local' /\ V.sequence_bound (r.pre.seq+1) post) =
  network_at (J.reader g) rd ep r h input cap width other net app op p hash mac

let drain (g:J.issued) (rd:V.result) (ep:E.local{J.installed g rd ep})
  (r:V.reader{ep.pc == E.Client (K.Drain r.ticks) /\ r.pre == View.view ep.conn /\
    r.physical == ep.physical /\ r.ahead == ep.ahead})
  (h:RT.trace) (av cap:nat) (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash})
  (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.client_drain ep h av cap in
    let a = Check.eval (Check.pending p ep.conn) (Drive.test hash mac ep.conn) in let post = V.drain_result r a in
    q.outcome == N.Running /\ q.milestones == [] ==> J.installed g post q.local' /\ V.sequence_bound r.pre.seq post) =
  drain_at (J.reader g) rd ep r h av cap p hash mac
