module Atlas.KeySchedule.ActiveServerHelloIngress

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module Read = Atlas.KeySchedule.ActiveReadSchedule
module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module T = Atlas.KeySchedule.ActiveServerHelloTransition
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module SZ = FStar.SizeT

let selected (x:E.local) = match x.pc with | E.Server (K.Read _) ->
  x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsAwaitingClientHello &&
  x.conn.cs_model.model_record.record_read = TLS13.Record.Spec.initial_direction_state &&
  x.physical = B.append x.conn.cs_wire_log.raw_received x.ahead
  | _ -> false

let ready (x:E.local{Atlas.KeySchedule.ActiveServerStartupInstance.awaits_hello x}) (av cap:nat) :
  Lemma (selected (Atlas.KeySchedule.ActiveServerStartupInstance.probe x av cap).local') =
  let E.Server (K.Tick n) = x.pc in ()

noeq type reader = {
  decode:d:Hello.decoder{Hello.realizes d};
  encode:e:T.encoding{T.realizes e};
  width:nat -> nat;
  fuel:f:SZ.t{SZ.v f > 0}
}

let concrete (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) : GTot reader =
  {decode=Hello.concrete ();encode=T.concrete ();width;fuel}

let issue (p:reader) (x:E.local{selected x}) (input:B.bytes) (cap:nat) :
  Tot (q:N.quantum E.local N.Server (B.length input) cap{q.attempts == [] /\ q.draws == [] /\
    q.milestones == [] /\ q.emitted == B.empty /\ q.outcome == E.status q.local'.pc /\
    q.local'.physical == B.append x.physical (B.take q.consumed input)}) =
  let E.Server (K.Read n) = x.pc in
  let r = Read.receive input x.physical x.ahead Hello.capacity (SZ.v p.fuel) p.width in
  let pc,left,after = if r.left = 0 then K.Stop W.HandshakeExhausted,r.buffered,x.conn else
    let status,count,after = T.step p.decode p.encode x.conn r.buffered in
    let pc = if status = ST.StepOk then K.boundary (n-1) after else K.Stop W.HandshakeStepFailed in
    pc,B.drop count r.buffered,after in
  {N.local'={E.conn=after;pc=E.Server pc;physical=r.physical;ahead=left};
   consumed=r.used;emitted=B.empty;attempts=[];milestones=[];draws=[];outcome=K.public_status pc}

module RT = TLS13.Crypto.RandomTrace
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Sign = Atlas.KeySchedule.ActiveSigningSource
module Proj = Atlas.KeySchedule.ActiveTraceProjection

let native (p:reader) (x:E.local{selected x /\ ST.server_end_to_end_invariant x.conn})
  (input:B.bytes) (cap:nat) (hist:RT.trace) (net app:B.bytes) :
  Lemma (E.reads x /\ (let q = issue p x input cap in
    q == E.read x hist input cap p.width p.fuel net app /\ E.synchronized q.local' /\
    ST.server_end_to_end_invariant q.local'.conn /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Sign.acts src x.conn (Proj.quantum E.project q)))) =
  let E.Server (K.Read n) = x.pc in assert (E.reads x);
  let r = Read.receive input x.physical x.ahead Hello.capacity (SZ.v p.fuel) p.width in
  let s,pc,left,used = Read.server_step x.conn input x.ahead p.fuel n net app r in
  let pc',left',raw = Read.server_quantum x.conn input x.ahead p.width p.fuel n net app cap in
  let q = issue p x input cap in
  assert (pc' == pc /\ left' == left /\ raw.local' == s.after /\ raw.consumed == used);
  if r.left = 0 then assert (s.after == x.conn /\ left == r.buffered)
  else T.exact p.decode p.encode x.conn r.buffered;
  assert (q.local'.pc == E.Server pc /\ q.local'.ahead == left /\ Proj.quantum E.project q == raw);
  let checked = E.read x hist input cap p.width p.fuel net app in
  assert (checked == q)
