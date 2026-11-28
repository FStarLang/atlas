module Atlas.KeySchedule.ActiveAppReadExact

// Exact public reply of a client protected network read, for every outcome.
// ActivePairReadSuccessor.running identifies the successor only when the read
// keeps running; here the public status of the observed successor equals the
// native outcome also when the record fails to open, the message is rejected,
// or the input is exhausted. The successor is computed from the receive view,
// the opener and the Finished test, so a controller holding the server
// handshake traffic key can answer the drive without the client state.

module V = Atlas.KeySchedule.ActivePairReaderState
module Succ = Atlas.KeySchedule.ActivePairReadSuccessor
module State = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module F = Atlas.KeySchedule.ActiveReadSchedule
module CR = Atlas.KeySchedule.ActiveClientReadStep
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module G = Atlas.KeySchedule.ActiveFragment
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module D = Atlas.KeySchedule.ActiveReceiveDrive
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module DS = TLS13.Impl.Client.Driver.State
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--z3rlimit 40"

private let failed (r:V.reader) (st after:CS.connection_state{State.view st == r.pre /\ TLS13.Impl.Client.HandshakeSideInput.active st})
  (p:G.parser{G.parses 16640 p}) (physical:B.bytes) (wire:V.pending)
  (f:Rd.opener{Rd.opens In.capacity st.cs_model.model_record.record_read f})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (resp:CT.client_buffer_response{resp.response.status <> CT.StepOk}) (left:pos) (net app:B.bytes) :
  Lemma (requires DR.network st after resp wire net net app app)
    (ensures (Succ.observed r physical wire left f p (D.test hash mac st)).pc == K.Stop DS.DriverWorkflowStepFailed) =
  let pre = r.pre in let m = pre.meta in
  if m.control = W.waiting then
    W.network hash mac p st after In.capacity f resp wire net net app app
  else (
    Stage.network st after In.capacity wire f p resp net net app app;
    State.post_hello st (Rd.choose f (Stage.structural_gate st) m pre.seq pre.buf (Atlas.KeySchedule.Encoding.from_bytes wire)))

let network (x:E.local{E.reads x}) (r:V.reader{x.pc == E.Client (K.Read r.ticks) /\ r.pre == State.view x.conn /\
    r.physical == x.physical /\ r.ahead == x.ahead})
  (history:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (open_:Rd.opener{Rd.opens In.capacity x.conn.cs_model.model_record.record_read open_})
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.read x history input cap width fuel net app in
    let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
    let post = Succ.observed r f.physical f.buffered f.left open_ p (D.test hash mac x.conn) in
    q.consumed == f.used /\ q.emitted == B.empty /\ q.outcome == K.public_status post.pc /\
    q.local'.pc == E.Client post.pc) =
  let cs = x.conn in
  (match cs.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
  let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
  let q = E.read x history input cap width fuel net app in
  let pc,left,a = CR.client_quantum cs history input r.ahead width (SZ.uint_to_t r.ticks) net app cap in
  CR.receipt cs history input r.ahead width (SZ.uint_to_t r.ticks) net app cap;
  assert (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q == a /\ q.local'.pc == E.Client pc);
  if f.left > 0 then (
    eliminate exists (resp:CT.client_buffer_response). DR.network cs a.local' resp f.buffered net net app app /\
      SZ.v resp.consumed_len <= B.length f.buffered /\ a.consumed == f.used /\ left == B.drop (SZ.v resp.consumed_len) f.buffered /\
      pc == (if resp.response.status = CT.StepOk then K.boundary (r.ticks-1) a.local' else K.Stop DS.DriverWorkflowStepFailed)
    with (if resp.response.status = CT.StepOk then (
      V.successful r cs a.local' p f.physical f.buffered open_ hash mac resp net app;
      match r.pre.meta.control = W.waiting with | true | false -> ())
    else failed r cs a.local' p f.physical f.buffered open_ hash mac resp f.left net app))
