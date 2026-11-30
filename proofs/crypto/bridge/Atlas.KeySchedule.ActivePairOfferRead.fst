module Atlas.KeySchedule.ActivePairOfferRead

module O = Atlas.KeySchedule.ActivePairOfferCursor
module V = Atlas.KeySchedule.ActivePairOfferView
module P = Atlas.KeySchedule.ActivePairReceiveState
module K = Atlas.KeySchedule.ActiveClientClock
module CI = Atlas.KeySchedule.ClientInput
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Rd = Atlas.KeySchedule.ActiveClientRecord
module F = Atlas.KeySchedule.ActiveReadSchedule
module In = Atlas.KeySchedule.ActiveClientIngress
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module Enc = Atlas.KeySchedule.Encoding
module G = Atlas.KeySchedule.ActiveFragment
module Direct = Atlas.KeySchedule.ActiveDirect
module CR = Atlas.KeySchedule.ActiveClientReadStep
module DS = TLS13.Impl.Client.Driver.State
module DR = TLS13.Impl.Client.DrainReplay
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module B = TLS13.Bytes
module Record = TLS13.Record.Spec
module Start = Atlas.KeySchedule.ActivePairStartupGame
module SZ = FStar.SizeT
module H = TLS13.Wire.Generated.ServerHello
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers

#set-options "--z3rlimit 10"

type phase = p:O.phase{O.ReadHello? p \/ O.ReadBeforeOffer? p}
type next = | Stopped | Again | Peer : H.serverHello -> B.bytes -> next
type result = {pc:K.cursor; step:next; physical:B.bytes; ahead:Atlas.KeySchedule.ActivePairReaderState.pending}

let bounded (ticks:pos) (out:result) : prop = match out.pc,out.step with
  | K.Stop _,Stopped -> K.public_status out.pc == Atlas.KeySchedule.ActiveHandshake.Failure
  | K.Tick n,Again | K.Tick n,Peer _ _ -> n < ticks
  | _ -> False

private let running (ticks:pos) = if ticks = 1 then K.Stop DS.DriverWorkflowExhausted else K.Tick (ticks-1)

private let delivered (pre:P.projection) (how:Rd.decision) =
  match how with | Rd.Direct _ pt (Some (M.TlsHandshake (M.ServerHello sh))) ->
    Peer sh (B.append pre.transcript pt.fragment) | _ -> Again

let read (cfg:CS.connection_config) (phase:phase) (offer:CS.handshake_start) (ticks:pos)
  (f:Rd.opener) (left:nat) (physical:B.bytes) (wire:Atlas.KeySchedule.ActivePairReaderState.pending)
  : out:result{bounded ticks out} =
  if left = 0 then {pc=K.Stop DS.DriverWorkflowExhausted;step=Stopped;physical;ahead=wire} else
  let pre = V.projection cfg phase in
  let gate = CI.structurally_ready pre.meta pre.seq (B.length pre.transcript) in
  let how = Rd.choose f gate pre.meta pre.seq pre.buf (Enc.from_bytes wire) in
  let status,count = Rd.outcome pre.meta gate (V.hello phase offer) how in
  let ahead = B.drop (min count (B.length wire)) wire in
  if status <> CT.StepOk then {pc=K.Stop DS.DriverWorkflowStepFailed;step=Stopped;physical;ahead}
  else let v = delivered pre how in
    (match how with | Rd.Direct _ _ (Some (M.TlsHandshake (M.ServerHello _))) | _ -> assert (not (Stopped? v)));
    {pc=running ticks;step=(if ticks = 1 then Stopped else v);physical;ahead}

let matches (before after:CS.connection_state) (out:result) : prop =
  match out.step with
  | Stopped -> K.Stop? out.pc
  | Again -> after.cs_model == before.cs_model
  | Peer sh raw -> before.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloSent /\
    after.cs_model.model_config == before.cs_model.model_config /\
    after.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
    after.cs_model.model_handshake.hs_server_hello == Some sh /\ after.cs_model.model_handshake.hs_transcript == raw /\
    after.cs_model.model_handshake.hs_start == before.cs_model.model_handshake.hs_start /\
    after.cs_model.model_handshake.hs_client_hello == before.cs_model.model_handshake.hs_client_hello /\
    after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
    after.cs_model.model_record == before.cs_model.model_record /\
    (Corr.transcript_checkpoint_bytes Id.TH_CH before.cs_model.model_handshake == Some before.cs_model.model_handshake.hs_transcript ==>
     Corr.transcript_checkpoint_bytes Id.TH_SH after.cs_model.model_handshake == Some raw) /\
    (let pre = P.view before in P.view after == {pre with transcript=raw;
      meta={pre.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived}})

private let same (m:CI.metadata) (gate:G.ready) (a b:nat -> bool) (how:Rd.decision) :
  Lemma (requires forall n. a n == b n)
    (ensures Rd.outcome m gate a how == Rd.outcome m gate b how) =
  match how with | Rd.Direct _ pt parsed ->
    (match parsed with | Some (M.TlsHandshake msg) -> (match msg with | M.ServerHello _ ->
      eliminate forall n. a n == b n with (B.length pt.fragment) | _ -> ()) | _ -> ())
  | _ -> ()

private let plain (m:CI.metadata{m.control == CS.ControlHandshaking CS.HsStarted \/
    m.control == CS.ControlHandshaking CS.HsClientHelloSent}) (seq len:nat) (buf:G.buffer)
  (prot:bool) (pt:M.plaintext) (info:G.syntax) :
  Lemma (G.route_info info (CI.structurally_ready m seq len) m seq buf prot pt == G.Direct) =
  match info.prefix with | None -> () | Some (msg,n) ->
    match msg with | M.Certificate _ | M.EncryptedExtensions _ | M.CertificateVerify _ | M.Finished _ | _ -> ()

private let not_ok (m:CI.metadata) (gate:G.ready) (sh:nat -> bool) (f:Rd.opener)
  (seq:nat) (buf:G.buffer) (wire:TLS.Types.bytes{None? (f wire)}) :
  Lemma (fst (Rd.outcome m gate sh (Rd.choose f gate m seq buf wire)) <> CT.StepOk) =
  if Atlas.KeySchedule.ReadReplay.record_more wire then () else ()

private let boundary (st:CS.connection_state) (ticks:pos) :
  Lemma (requires (match st.cs_model.model_control with | CS.ControlHandshaking _ -> True | _ -> False))
    (ensures running ticks == K.boundary (ticks-1) st) =
  if ticks = 1 then () else ()

private let success (st:CS.connection_state) (pre:P.projection{P.view st == pre /\ B.length pre.buf.bytes == 0 /\
    (pre.meta.control == CS.ControlHandshaking CS.HsStarted \/ pre.meta.control == CS.ControlHandshaking CS.HsClientHelloSent)})
  (p:G.parser) (pt:M.plaintext) (parsed:option M.tls_message{TLS13.Wire.Spec.parse_tls_message pt.content_type pt.fragment == parsed})
  (raw:B.bytes) (n:nat) (after:CS.connection_state) (out:result) (ticks:pos) :
  Lemma (requires Direct.status pre.meta (Stage.structural_gate st) (Direct.hello st) parsed (B.length pt.fragment) == CT.StepOk /\
    (let mid = Direct.next st CT.StepOk parsed raw in G.drained p (Stage.structural_gate mid) mid == Some after) /\
    out.pc == running ticks /\ out.step == (if ticks = 1 then Stopped else delivered pre (Rd.Direct n pt parsed)))
    (ensures matches st after out /\ running ticks == K.boundary (ticks-1) after) =
  let mid = Direct.next st CT.StepOk parsed raw in
  match parsed with
  | Some (M.TlsHandshake (M.ServerHello sh)) ->
    TLS13.Wire.Spec.lemma_parse_tls_message_round_trip pt.content_type pt.fragment;
    FStar.Seq.lemma_eq_elim pt.fragment (TLS13.Wire.Spec.serialize_handshake (M.ServerHello sh));
    assert (G.project mid.cs_model == pre.buf);
    assert (after == mid);
    boundary after ticks
  | Some M.TlsChangeCipherSpec ->
    assert (mid.cs_model == st.cs_model); assert (after == mid); boundary after ticks
  | Some (M.TlsHandshake msg) ->
    (match msg with | M.Certificate _ | M.EncryptedExtensions _ | M.CertificateVerify _ | M.Finished _ | _ -> false_elim ())
  | Some m -> (match m with | M.TlsAlert _ | _ -> false_elim ())
  | None -> false_elim ()

let network (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (phase:phase) (s:CS.handshake_start)
  (st:CS.connection_state{P.view st == V.projection cfg phase /\ st.cs_model.model_config == cfg /\
    st.cs_model.model_handshake.hs_start == Some s /\ st.cs_model.model_handshake.hs_server_hello == None})
  (after:CS.connection_state) (wire:Atlas.KeySchedule.ActivePairReaderState.pending)
  (p:G.parser{G.parses 16640 p}) (f:Rd.opener{Rd.opens In.capacity st.cs_model.model_record.record_read f})
  (resp:CT.client_buffer_response{SZ.v resp.consumed_len <= B.length wire}) (net app physical:B.bytes) (ticks left:pos) :
  Lemma (requires DR.network st after resp wire net net app app)
    (ensures (let out = read cfg phase (Start.erase s) ticks f left physical wire in
      out.ahead == B.drop (SZ.v resp.consumed_len) wire /\
      out.pc == (if resp.response.status = CT.StepOk then K.boundary (ticks-1) after else K.Stop DS.DriverWorkflowStepFailed) /\
      matches st after out)) =
  let pre = V.projection cfg phase in let gate = Stage.structural_gate st in
  let how = Rd.choose f gate pre.meta pre.seq pre.buf (Enc.from_bytes wire) in
  let agree n : Lemma (Direct.hello st n == V.hello phase (Start.erase s) n) = V.gate cfg st phase s n in
  FStar.Classical.forall_intro agree;
  Stage.network st after In.capacity wire f p resp net net app app;
  let status,count = Rd.outcome pre.meta gate (Direct.hello st) how in
  same pre.meta gate (Direct.hello st) (V.hello phase (Start.erase s)) how;
  assert (Rd.outcome pre.meta gate (V.hello phase (Start.erase s)) how == (status,count));
  if status = CT.StepOk then (
    Enc.bytes_inverse wire;
    assert (f (Enc.from_bytes wire) == Rd.opening st.cs_model.model_record.record_read wire);
    match f (Enc.from_bytes wire) with | None ->
      not_ok pre.meta gate (Direct.hello st) f pre.seq pre.buf (Enc.from_bytes wire); false_elim ()
    | Some (n,prot,pt,info,parsed) ->
    plain pre.meta pre.seq (B.length pre.transcript) pre.buf prot pt info;
    assert (G.Direct? (G.route_info info gate pre.meta pre.seq pre.buf prot pt));
    assert (how == Rd.Direct n pt parsed);
    assert (parsed == TLS13.Wire.Spec.parse_tls_message pt.content_type pt.fragment);
    let raw = B.take count wire in
    let mid = Direct.next st status parsed raw in
    assert (Rd.advance st gate wire how == Some mid);
    assert (G.drained p (Stage.structural_gate mid) mid == Some after);
    let out = read cfg phase (Start.erase s) ticks f left physical wire in
    success st pre p pt parsed raw n after out ticks)

let receive (cfg:CS.connection_config) (phase:phase) (offer:CS.handshake_start) (ticks:pos)
  (physical:B.bytes) (ahead:Atlas.KeySchedule.ActivePairReaderState.pending) (input:B.bytes)
  (width:nat -> nat) (f:Rd.opener) : (n:nat{n <= B.length input}) & (out:result{bounded ticks out}) =
  let fifo = F.receive input physical ahead In.capacity ticks width in
  fifo.used,read cfg phase offer ticks f fifo.left fifo.physical fifo.buffered

let exact (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (phase:phase) (s:CS.handshake_start)
  (ticks:pos) (x:E.local{E.reads x /\ x.pc == E.Client (K.Read ticks) /\
    x.conn.cs_model.model_config == cfg /\ P.view x.conn == V.projection cfg phase /\
    x.conn.cs_model.model_handshake.hs_start == Some s /\ x.conn.cs_model.model_handshake.hs_server_hello == None /\
    x.conn.cs_model.model_record.record_read == Record.initial_direction_state})
  (p:G.parser{G.parses 16640 p}) (f:Rd.opener{Rd.opens In.capacity Record.initial_direction_state f})
  (h:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (width:nat -> nat)
  (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) (cap:nat) :
  Lemma (let q = E.read x h input cap width other net app in
    let used,out = receive cfg phase (Start.erase s) ticks x.physical x.ahead input width f in
    q.milestones == [] /\ q.consumed == used /\ q.local'.pc == E.Client out.pc /\ q.outcome == K.public_status out.pc /\
    q.local'.ahead == out.ahead /\ q.local'.physical == out.physical /\ matches x.conn q.local'.conn out) =
  let st = x.conn in let fuel = SZ.uint_to_t ticks in
  let fifo = F.receive input x.physical x.ahead In.capacity ticks width in
  let used,out = receive cfg phase (Start.erase s) ticks x.physical x.ahead input width f in
  let pc,left,base = CR.client_quantum st h input x.ahead width fuel net app cap in
  let q = E.read x h input cap width other net app in
  assert (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q == base);
  assert (q.local'.conn == base.local' /\ q.local'.pc == E.Client pc /\ q.local'.ahead == left);
  CR.receipt st h input x.ahead width fuel net app cap;
  if fifo.left > 0 then
    eliminate exists (r:CT.client_buffer_response). DR.network st base.local' r fifo.buffered net net app app /\
      SZ.v r.consumed_len <= B.length fifo.buffered /\ base.consumed == fifo.used /\
      left == B.drop (SZ.v r.consumed_len) fifo.buffered /\
      pc == (if r.response.status = CT.StepOk then K.boundary (ticks-1) base.local' else K.Stop DS.DriverWorkflowStepFailed)
    with (
      if q.milestones <> [] then (
        Atlas.KeySchedule.ActiveClientSession.first_journal st base;
        Atlas.KeySchedule.ActivePairReceiptInput.read_phase st base.local' In.capacity f r fifo.buffered net net app app;
        match phase with | O.ReadBeforeOffer | O.ReadHello _ -> false_elim ());
      network cfg phase s st base.local' fifo.buffered p f r net app fifo.physical ticks fifo.left)
