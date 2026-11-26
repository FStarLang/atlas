module Atlas.KeySchedule.ActivePairReadSuccessor

module V = Atlas.KeySchedule.ActivePairReaderState
module State = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module F = Atlas.KeySchedule.ActiveReadSchedule
module CR = Atlas.KeySchedule.ActiveClientReadStep
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Rd = Atlas.KeySchedule.ActiveClientRecord
module A = Atlas.KeySchedule.ActiveReceiveCheck
module In = Atlas.KeySchedule.ActiveClientIngress
module G = Atlas.KeySchedule.ActiveFragment
module CI = Atlas.KeySchedule.ClientInput
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module D = Atlas.KeySchedule.ActiveReceiveDrive
module Enc = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module B = TLS13.Bytes
module SZ = FStar.SizeT

let observed (r:V.reader) (physical:B.bytes) (wire:V.pending) (left:nat)
  (open_:Rd.opener) (p:G.parser) (test:Mac.word -> bool) : V.bounded_result r =
  let pre = r.pre in let m = pre.meta in let len = B.length pre.transcript in let bytes = Enc.from_bytes wire in
  let gate = CI.structurally_ready m pre.seq len in let how = Rd.choose open_ gate m pre.seq pre.buf bytes in
  if m.control = W.waiting then (
    let v = if left = 0 then None else Some (how,A.eval (W.decide p m pre.seq len pre.buf how) test) in
    V.waiting_bound r physical wire v; V.waiting r physical wire v)
  else (
    let v = if left = 0 then None else Some (how,Rd.outcome m gate State.no_hello how) in
    V.early_bound r p physical wire v; V.early r p physical wire v)

let running (x:E.local{E.reads x}) (r:V.reader{x.pc == E.Client (K.Read r.ticks) /\ r.pre == State.view x.conn /\
    r.physical == x.physical /\ r.ahead == x.ahead})
  (history:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (open_:Rd.opener{Rd.opens In.capacity x.conn.cs_model.model_record.record_read open_})
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.read x history input cap width fuel net app in
    let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
    let post = observed r f.physical f.buffered f.left open_ p (D.test hash mac x.conn) in
    q.consumed == f.used /\ (q.outcome == N.Running ==> f.left > 0 /\ post.projection == Some (State.view q.local'.conn) /\
      q.local'.pc == E.Client post.pc /\ post.physical' == q.local'.physical /\ post.ahead' == q.local'.ahead)) =
  let cs = x.conn in
  (match cs.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
  let f = F.receive input r.physical r.ahead In.capacity r.ticks width in
  let q = E.read x history input cap width fuel net app in
  let pc,left,a = CR.client_quantum cs history input r.ahead width (SZ.uint_to_t r.ticks) net app cap in
  CR.receipt cs history input r.ahead width (SZ.uint_to_t r.ticks) net app cap;
  assert (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q == a /\ q.local'.pc == E.Client pc /\ q.local'.ahead == left);
  if f.left > 0 then (
    eliminate exists (resp:CT.client_buffer_response). DR.network cs a.local' resp f.buffered net net app app /\
      SZ.v resp.consumed_len <= B.length f.buffered /\ a.consumed == f.used /\ left == B.drop (SZ.v resp.consumed_len) f.buffered /\
      pc == (if resp.response.status = CT.StepOk then K.boundary (r.ticks-1) a.local' else K.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowStepFailed)
    with (if q.outcome == N.Running then (
      assert (resp.response.status == CT.StepOk);
      V.successful r cs q.local'.conn p f.physical f.buffered open_ hash mac resp net app;
      match r.pre.meta.control = W.waiting with | true | false -> ())))
