module Atlas.KeySchedule.ActiveClientPeerLaw

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module F = Atlas.KeySchedule.ActiveReadSchedule
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module In = Atlas.KeySchedule.ActiveClientIngress
module CI = Atlas.KeySchedule.ClientInput
module En = Atlas.KeySchedule.Encoding
module Direct = Atlas.KeySchedule.ActiveDirect
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module Read = Atlas.KeySchedule.ReadReplay
module S = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Side = TLS13.Impl.Client.HandshakeSideInput
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module DR = TLS13.Impl.Client.DrainReplay
module R = TLS13.Record.Spec
module CL = TLS13.ConnectionLog
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module Msg = TLS13.Messages
module T = TLS13.Types
module SH = TLS13.Wire.Generated.ServerHello
module SZ = FStar.SizeT
module D = SSProve.Distribution
module L = FStar.List.Tot

let early (st:S.connection_state) =
  let m = st.cs_model in m.model_config.config_role = S.ClientEndpoint &&
  (match m.model_control with | S.ControlHandshaking S.HsStarted | S.ControlHandshaking S.HsClientHelloSent -> true | _ -> false) &&
  m.model_record.record_read = R.initial_direction_state && B.length (G.project m).bytes = 0

let selected (ep:E.local) = (match ep.pc with | E.Client (K.Read _) -> true | _ -> false) && early ep.conn

let received (st:S.connection_state) (sh:SH.serverHello) (body:B.bytes{body == W.serialize_handshake (Msg.ServerHello sh)})
  (raw:B.bytes) : out:S.connection_state{out == CM.received_server_hello_state st sh raw} =
  let m = st.cs_model in let h = m.model_handshake in
  let hs = {h with S.hs_server_hello=Some sh;hs_transcript=B.append h.hs_transcript body;
    hs_buffers={h.hs_buffers with S.hb_server_hello_bytes=body}} in
  {S.cs_model=S.with_handshake_stage m hs S.HsServerHelloReceived;
   cs_event_log=st.cs_event_log @ [S.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=Msg.TlsHandshake (Msg.ServerHello sh)}];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received raw}}

let wire_step (st:S.connection_state{early st}) (pt:Msg.plaintext)
  (parsed:option Msg.tls_message{parsed == W.parse_tls_message pt.content_type pt.fragment}) (raw:B.bytes) :
  p:(CT.client_status & S.connection_state){let code,after = p in
    code == Direct.status (CI.structural st) (Stage.structural_gate st) (Direct.hello st) parsed (B.length pt.fragment) /\
    after == Direct.next st code parsed raw /\ B.length (G.project after.cs_model).bytes == 0} =
  let illegal () = CT.IllegalTransition,CM.local_fail_state st CM.tls_unexpected_message_error in
  match parsed with
  | None -> CT.DecodeError,CM.local_fail_state st CM.tls_decode_error
  | Some (Msg.TlsHandshake (Msg.ServerHello sh)) ->
    if Direct.hello st (B.length pt.fragment) then (
      W.lemma_parse_tls_message_round_trip pt.content_type pt.fragment;
      FStar.Seq.lemma_eq_elim pt.fragment (W.serialize_handshake (Msg.ServerHello sh));
      CT.StepOk,received st sh pt.fragment raw)
    else illegal ()
  | Some (Msg.TlsHandshake Msg.HelloRetryRequest) ->
    if st.cs_model.model_control = S.ControlHandshaking S.HsClientHelloSent then
      CT.ConnectionFailed,CM.received_hello_retry_request_rejected_state st raw else illegal ()
  | Some (Msg.TlsHandshake m) ->
    (match m with | Msg.ClientHello _ | Msg.EncryptedExtensions _ | Msg.Certificate _ | Msg.CertificateVerify _ | Msg.Finished _ -> illegal ()
      | _ -> false_elim ())
  | Some Msg.TlsChangeCipherSpec -> CT.StepOk,CM.received_change_cipher_spec_state st raw
  | Some (Msg.TlsAlert a) -> if a = T.Close_notify then illegal () else CT.ConnectionFailed,CM.received_alert_failure_state st a raw
  | Some _ -> illegal ()

type opener = f:Rd.opener{Rd.opens In.capacity R.initial_direction_state f}
type pending = b:B.bytes{B.length b <= In.capacity}

private let direct (st:S.connection_state{early st}) (pt:Msg.plaintext) (info:G.syntax) (prot:bool) :
  Lemma (G.route_info info (Stage.structural_gate st) (CI.structural st) st.cs_model.model_record.record_read.seq
    (G.project st.cs_model) prot pt == G.Direct) =
  match info.prefix with | None -> () | Some (m,n) -> (match m with | Msg.Certificate _ | Msg.EncryptedExtensions _ | Msg.CertificateVerify _ | Msg.Finished _ | _ -> ())

let decide (f:opener) (st:S.connection_state{early st}) (wire:pending) :
  p:(CT.client_status & nat & S.connection_state){let code,n,mid = p in let accept = Stage.structural_gate st in
    let how = Rd.choose f accept (CI.structural st) st.cs_model.model_record.record_read.seq (G.project st.cs_model) (En.from_bytes wire) in
    n <= B.length wire /\ Rd.outcome (CI.structural st) accept (Direct.hello st) how == (code,n) /\
    Rd.advance st accept wire how == Some mid /\ B.length (G.project mid.cs_model).bytes == 0} =
  En.bytes_inverse wire;
  let x = En.from_bytes wire in assert (f x == Rd.opening R.initial_direction_state wire);
  match f x with
  | None -> if Read.record_more x then CT.NeedMoreInput,0,st else CT.DecodeError,0,CM.local_fail_state st CM.tls_decode_error
  | Some (count,prot,pt,info,parsed) ->
    assert (parsed == W.parse_tls_message pt.content_type pt.fragment);
    direct st pt info prot;
    let code,mid = wire_step st pt parsed (B.take count wire) in code,Direct.consumed code count,mid

let network (f:opener) (p:G.parser{G.parses 16640 p}) (st:S.connection_state{early st}) (wire:pending)
  (resp:CT.client_buffer_response) (after:S.connection_state) (net app:B.bytes) :
  Lemma (requires DR.network st after resp wire net net app app)
    (ensures decide f st wire == (resp.response.status,SZ.v resp.consumed_len,after)) =
  Stage.network st after In.capacity wire f p resp net net app app;
  let code,n,mid = decide f st wire in
  assert (G.drained p (Stage.structural_gate mid) mid == Some mid)

let issue (f:opener) (width:nat -> nat) (ep:E.local{selected ep}) (input:B.bytes) (cap:nat) :
  N.quantum E.local N.Client (B.length input) cap =
  let E.Client (K.Read fuel) = ep.pc in let fifo = F.receive input ep.physical ep.ahead In.capacity fuel width in
  let pc,left,after = if fifo.left = 0 then K.Stop DS.DriverWorkflowExhausted,fifo.buffered,ep.conn else
    let code,n,mid = decide f ep.conn fifo.buffered in
    (if code = CT.StepOk then K.boundary (fuel-1) mid else K.Stop DS.DriverWorkflowStepFailed),B.drop n fifo.buffered,mid in
  {N.local'={ep with E.conn=after;pc=E.Client pc;ahead=left;physical=fifo.physical};consumed=fifo.used;
   emitted=B.empty;attempts=[];draws=[];milestones=[];outcome=K.public_status pc}

module CR = Atlas.KeySchedule.ActiveClientReadStep
module Src = Atlas.KeySchedule.ActiveClientSession
module Journal = Atlas.KeySchedule.ActivePairReceiptInput
module RT = TLS13.Crypto.RandomTrace
module Proj = Atlas.KeySchedule.ActiveTraceProjection

let native (f:opener) (p:G.parser{G.parses 16640 p}) (width:nat -> nat)
  (ep:E.local{E.reads ep /\ selected ep}) (h:RT.trace) (input:B.bytes) (cap:nat) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) :
  Lemma (issue f width ep input cap == E.read ep h input cap width other net app) =
  let st = ep.conn in let E.Client (K.Read ticks) = ep.pc in let fuel = SZ.uint_to_t ticks in
  let fifo = F.receive input ep.physical ep.ahead In.capacity ticks width in
  let pc,left,base = CR.client_quantum st h input ep.ahead width fuel net app cap in
  let q = E.read ep h input cap width other net app in
  assert (Proj.quantum E.project q == base /\ q.local'.conn == base.local' /\ q.local'.pc == E.Client pc /\ q.local'.ahead == left);
  CR.receipt st h input ep.ahead width fuel net app cap;
  if fifo.left > 0 then
    eliminate exists (r:CT.client_buffer_response). DR.network st base.local' r fifo.buffered net net app app /\
      SZ.v r.consumed_len <= B.length fifo.buffered /\ base.consumed == fifo.used /\ left == B.drop (SZ.v r.consumed_len) fifo.buffered /\
      pc == (if r.response.status = CT.StepOk then K.boundary (ticks-1) base.local' else K.Stop DS.DriverWorkflowStepFailed)
    with (
      network f p st fifo.buffered r base.local' net app;
      if q.milestones <> [] then (
        Src.first_journal st base;
        Journal.read_phase st base.local' In.capacity f r fifo.buffered net net app app;
        false_elim ()))

let kernel (f:opener) (width:nat -> nat) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work > 0 && selected ep then D.Return (issue f width ep input cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}
