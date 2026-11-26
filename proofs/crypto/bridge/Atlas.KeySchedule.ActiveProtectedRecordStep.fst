module Atlas.KeySchedule.ActiveProtectedRecordStep

open FStar.List.Tot
module P = Atlas.KeySchedule.ActiveClientProtectedDrain
module F = Atlas.KeySchedule.ActiveClientDirectFinished
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module D = Atlas.KeySchedule.ActiveDirect
module I = Atlas.KeySchedule.ClientInput
module X = Atlas.KeySchedule.Encoding
module In = Atlas.KeySchedule.ActiveClientIngress
module M = TLS13.Messages
module T = TLS13.Types
module S = TLS13.Spec.StateMachine
module R = TLS13.Record.Spec
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module CL = TLS13.ConnectionLog
module C = TLS13.Impl.Client

let nonfinal (m:M.handshake_msg) = M.EncryptedExtensions? m || M.Certificate? m || M.CertificateVerify? m

let message (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (msg:M.handshake_msg{nonfinal msg}) (body:B.bytes{body == W.serialize_handshake msg /\
    TLS13.Impl.Handle.Handshake.protected_receive_ready st msg (B.length body)}) :
  m:S.connection_model{S.step_handshake_message st.cs_model CL.Received msg == Some m} =
  let m = st.cs_model in let h = m.model_handshake in let through = B.append h.hs_transcript body in
  let advanced = {m with S.model_record={m.model_record with S.record_read=R.next_seq m.model_record.record_read}} in
  match msg with
  | M.EncryptedExtensions ee -> S.with_handshake_stage advanced {h with S.hs_transcript=through;hs_encrypted_extensions=Some ee}
      S.HsEncryptedExtensionsReceived
  | M.Certificate cert ->
    let der = match TLS13.Wire.Semantics.certificate_entries cert with | v::_ -> Some v | [] -> None in
    S.with_handshake_stage advanced {h with S.hs_transcript=through;hs_certificate=Some cert;
      hs_buffers={h.hs_buffers with S.hb_certificate_leaf_der=der}} S.HsCertificateReceived
  | M.CertificateVerify cv -> S.with_handshake_stage advanced {h with S.hs_transcript=through;hs_certificate_verify=Some cv;
      hs_buffers={h.hs_buffers with S.hb_certificate_verify_input=Some (P.input f h.hs_transcript)}} S.HsCertificateVerifyReceived
  | _ -> false_elim ()

let logged (st:S.connection_state) (m:S.connection_model) (ev:S.conn_event) (raw:B.bytes) : S.connection_state =
  {S.cs_model=m;cs_event_log=st.cs_event_log @ [ev];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received raw}}

let head_prefix (frag:B.bytes) (msg:M.handshake_msg{nonfinal msg}) (k:nat{W.parse_handshake frag == Some (msg,k)}) :
  Lemma (k <= B.length frag /\ B.take (min k (B.length frag)) frag == W.serialize_handshake msg) =
  match LowParse.Spec.parse TLS13.Wire.Generated.Handshake.handshake_parser frag with
  | None -> W.lemma_parse_handshake_none_of_lp_none frag
  | Some (v,len) -> W.lemma_parse_handshake_validated_prefix frag v len;
    let raw = FStar.Seq.slice frag 0 len in
    match W.parse_tls_message T.Handshake raw with
    | Some (M.TlsHandshake m) -> W.lemma_parse_handshake_serialize_round_trip raw m
    | _ -> false_elim ()

let head (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (msg:M.handshake_msg{nonfinal msg}) (frag:B.bytes) (k:nat{W.parse_handshake frag == Some (msg,k) /\
    TLS13.Impl.Handle.Handshake.protected_receive_ready st msg k}) (raw:B.bytes) :
  after:S.connection_state{let ev = S.ConnProtectedHandshake (C.head_step frag msg k) in
    S.step_model st.cs_model ev == Some after.cs_model /\ after == logged st after.cs_model ev raw} =
  head_prefix frag msg k;
  let m = message f st msg (B.take k frag) in let op = C.head_step frag msg k in
  logged st (S.set_pending_protected_handshake m frag k) (S.ConnProtectedHandshake op) raw

let buffer (st:S.connection_state) (frag raw:B.bytes) :
  after:S.connection_state{let ev = S.ConnProtectedHandshake (C.buffer_step frag) in
    S.step_model st.cs_model ev == Some after.cs_model /\ after == logged st after.cs_model ev raw} =
  let m = st.cs_model in let accumulated = B.append (G.leftover (G.project m)) frag in
  let advanced = {m with S.model_record={m.model_record with S.record_read=R.next_seq m.model_record.record_read}} in
  logged st (S.set_pending_protected_handshake advanced accumulated 0) (S.ConnProtectedHandshake (C.buffer_step frag)) raw

let direct (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (pt:M.plaintext) (parsed:option M.tls_message{parsed == W.parse_tls_message pt.content_type pt.fragment})
  (raw:B.bytes) :
  v:(CT.client_status & S.connection_state){let code,after = v in
    code == D.status (I.structural st) (P.gate f st) (D.hello st) parsed (B.length pt.fragment) /\
    after == D.next st code parsed raw} =
  let bad () = CT.IllegalTransition,CM.local_fail_state st CM.tls_unexpected_message_error in
  let accept = P.gate f st in let size = B.length pt.fragment in
  match parsed with
  | None -> CT.DecodeError,CM.local_fail_state st CM.tls_decode_error
  | Some (M.TlsHandshake msg) ->
    (match msg with
     | M.ServerHello _ | M.ClientHello _ | M.HelloRetryRequest -> bad ()
     | M.Finished tag ->
       W.lemma_parse_tls_message_round_trip pt.content_type pt.fragment;
       let code,after,_ = F.receive f st tag pt.fragment raw in code,after
     | _ ->
       if not (accept msg size) then bad () else (
         eliminate forall m k. accept m k <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m k with msg size;
         W.lemma_parse_tls_message_round_trip pt.content_type pt.fragment;
         (match msg with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> () | _ -> false_elim ());
         let model = message f st msg pt.fragment in
         let out = logged st model (S.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=M.TlsHandshake msg}) raw in
         (match msg with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> () | _ -> false_elim ());
         CT.StepOk,out))
  | Some M.TlsChangeCipherSpec -> CT.StepOk,CM.received_change_cipher_spec_state st raw
  | Some (M.TlsAlert a) -> if a = T.Close_notify then bad () else CT.ConnectionFailed,CM.received_alert_failure_state st a raw
  | Some _ -> bad ()

type pending = wire:B.bytes{B.length wire <= In.capacity}

let step (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (op:Rd.opener{Rd.opens In.capacity st.cs_model.model_record.record_read op}) (wire:pending) :
  v:(CT.client_status & nat & S.connection_state){let code,used,mid = v in
    let g = P.gate f st in let meta = I.structural st in
    let how = Rd.choose op g meta st.cs_model.model_record.record_read.seq (G.project st.cs_model) (X.from_bytes wire) in
    used <= B.length wire /\ Rd.outcome meta g (D.hello st) how == (code,used) /\
    Rd.advance st g wire how == Some mid} =
  let x = X.from_bytes wire in X.bytes_inverse wire;
  let g = P.gate f st in let r = st.cs_model.model_record.record_read in let b = G.project st.cs_model in
  assert (op x == Rd.opening r wire);
  match op x with
  | None -> if Atlas.KeySchedule.ReadReplay.record_more x then CT.NeedMoreInput,0,st
    else CT.DecodeError,0,CM.local_fail_state st CM.tls_decode_error
  | Some (count,prot,pt,info,parsed) ->
    (match W.parse_record_wire wire with | Some (_,_,_) -> () | None -> false_elim ());
    let raw = B.take count wire in
    assert (info == G.syntax_spec pt.fragment /\ parsed == W.parse_tls_message pt.content_type pt.fragment);
    match G.route_info info g (I.structural st) r.seq b prot pt with
    | G.Direct -> let code,mid = direct f st pt parsed raw in code,D.consumed code count,mid
    | G.Buffer -> CT.StepOk,count,buffer st pt.fragment raw
    | G.Head msg k ->
      (match info.prefix with | Some (_,_) -> () | None -> false_elim ());
      eliminate forall m j. g m j <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m j with msg k;
      CT.StepOk,count,head f st msg pt.fragment k raw

module DR = TLS13.Impl.Client.DrainReplay
module Reach = TLS13.Spec.StateMachine.Reachability
module Drain = Atlas.KeySchedule.ActiveClientDrain
module RR = Atlas.KeySchedule.ActivePairReaderReceipt
module J = Atlas.KeySchedule.ActiveClientJournal
module RJ = Atlas.KeySchedule.ActiveClientReadJournal
module Q = Atlas.KeySchedule.ActiveClientReadQuantum
module N = Atlas.KeySchedule.ActiveHandshake
module SZ = FStar.SizeT

let finish (#n #leaf:nat) (f:P.tools n leaf) (mid:S.connection_state) :
  option (S.connection_state & list (N.milestone N.Client)) =
  if P.selected n leaf mid then Some (P.run f mid)
  else if S.ControlFailed? mid.cs_model.model_control then Some (mid,[]) else None

private let unseen (st mid after:S.connection_state) :
  Lemma (requires J.journal st == Some (st.cs_model,None) /\ J.journal mid == Some (mid.cs_model,None))
    (ensures Q.events st after == Q.events mid after) =
  match J.journal after with | None | Some (_,None) | Some (_,Some _) -> ()

let network (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st /\ Reach.connection_state_consistent st})
  (op:Rd.opener{Rd.opens In.capacity st.cs_model.model_record.record_read op}) (wire:pending)
  (after:S.connection_state) (r:CT.client_buffer_response) (net app:B.bytes) :
  Lemma (requires DR.network st after r wire net net app app)
    (ensures (let code,used,mid = step f st op wire in code == r.response.status /\ used == SZ.v r.consumed_len /\
      (match finish f mid with | None -> True | Some (post,marks) -> post == after /\ Q.events st after == Some marks))) =
  let code,used,mid = step f st op wire in let g = P.gate f st in
  let how = Rd.choose op g (I.structural st) st.cs_model.model_record.record_read.seq (G.project st.cs_model) (X.from_bytes wire) in
  eliminate exists m. CT.coalesced_network_bytes_end_to_end_correct st m r wire net net app app /\
    C.coalesced_execution st m r wire net net app app /\ DR.completed m after with (
    Rd.exact In.capacity st m op g r wire net net app app;
    Rd.advances st m r wire net net app app g how;
    assert (mid == m);
    (if st <> m then (
      assert (CT.some_legal_response st m r.response net app);
      eliminate exists ev tx rx. CT.legal_response_for_event st m r.response ev tx rx net app with (
        TLS13.ConnectionState.Lemmas.lemma_legal_connection_delta_consistent st
          {S.delta_event=ev;delta_raw_sent=tx;delta_raw_received=rx} m)));
    Drain.generates m [] 1;
    G.completed (G.concrete 16640) m after (G.native_gate m);
    assert (after == Drain.next m);
    RR.unread st;
    if P.selected n leaf m then (
      RR.unread m; unseen st m after;
      let post,marks = P.run f m in assert (Q.events m post == Some marks);
      assert (finish f mid == Some (post,marks)))
    else if S.ControlFailed? m.cs_model.model_control then (
      (match C.pending_prefix m with | None -> () | Some (msg,k) ->
        match msg with | M.Certificate _ | M.CertificateVerify _ | M.Finished _ | _ -> assert (~(C.protected_drain_ready m msg k)));
      assert (after == m);
      J.reachable after;
      if RJ.new_receipt st after then (RJ.network st after r wire net net app app; false_elim ())))

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module Open = Atlas.KeySchedule.ActiveProtectedOpening
module DS = TLS13.Impl.Client.Driver.State
module CR = Atlas.KeySchedule.ActiveClientReadStep
module RT = TLS13.Crypto.RandomTrace
module Dist = SSProve.Distribution

let within (budget:option SZ.t) (ticks:pos) =
  match budget with | None -> true | Some bound -> ticks <= SZ.v bound

let select (n leaf:nat) (budget:option SZ.t) (ep:E.local) =
  F.enabled n leaf ep && (match ep.pc with | E.Client (K.Read ticks) -> within budget ticks | _ -> false)

private let conclusive (#n #leaf:nat) (f:P.tools n leaf) (ticks:pos)
  (ep:E.local{F.enabled n leaf ep /\ ep.pc == E.Client (K.Read ticks) /\ E.reads ep})
  (bs:B.bytes) (width:nat -> nat) (cap:nat) (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes)
  (op:Rd.opener{Rd.opens In.capacity ep.conn.cs_model.model_record.record_read op})
  (fifo:FIFO.reception bs ep.physical ep.ahead In.capacity ticks{fifo.left <> 0 /\
    fifo == FIFO.receive bs ep.physical ep.ahead In.capacity ticks width})
  (code:CT.client_status) (used:nat{used <= B.length fifo.buffered}) (mid:S.connection_state{step f ep.conn op fifo.buffered == (code,used,mid)})
  (post:S.connection_state) (marks:list (N.milestone N.Client){finish f mid == Some (post,marks)}) :
  Lemma (let q = E.read ep hist bs cap width other net app in q.local'.conn == post /\ q.milestones == marks /\
    q.consumed == fifo.used /\ q.local'.ahead == B.drop used fifo.buffered /\
    q.local'.pc == E.Client (if code = CT.StepOk then K.boundary (ticks-1) post else K.Stop DS.DriverWorkflowStepFailed)) =
  let st = ep.conn in let fuel = SZ.uint_to_t ticks in
  let pc,left,base = CR.client_quantum st hist bs ep.ahead width fuel net app cap in
  let q = E.read ep hist bs cap width other net app in
  assert (q.local'.conn == base.local' /\ q.local'.pc == E.Client pc /\ q.local'.ahead == left /\
    q.milestones == base.milestones /\ q.consumed == base.consumed);
  CR.receipt st hist bs ep.ahead width fuel net app cap;
  eliminate exists (r:CT.client_buffer_response). DR.network st base.local' r fifo.buffered net net app app /\
    SZ.v r.consumed_len <= B.length fifo.buffered /\ base.consumed == fifo.used /\ left == B.drop (SZ.v r.consumed_len) fifo.buffered /\
    pc == (if r.response.status = CT.StepOk then K.boundary (ticks-1) base.local' else K.Stop DS.DriverWorkflowStepFailed)
  with (network f st op fifo.buffered base.local' r net app)

let issue (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{F.enabled n leaf ep}) (bs:B.bytes) (cap:nat) :
  Tot (out:option (N.quantum E.local N.Client (B.length bs) cap){
    match out with | None -> True | Some q -> q.attempts == [] /\
      (E.reads ep ==> (forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
        q == E.read ep hist bs cap width other net app))}) =
  match F.issue f decode width ep bs cap with | Some q -> Some q | None ->
    let st = ep.conn in let E.Client (K.Read ticks) = ep.pc in
    let fifo = FIFO.receive bs ep.physical ep.ahead In.capacity ticks width in
    let op = decode st.cs_model.model_record.record_read in
    let code,used,mid = step f st op fifo.buffered in
    assert (used <= B.length fifo.buffered /\ B.length fifo.buffered <= In.capacity);
    assert (B.length (B.drop used fifo.buffered) == B.length fifo.buffered - used);
    F.exhausted f decode width ticks ep bs cap;
    assert (fifo.left <> 0);
    match finish f mid with | None -> None | Some (after,marks) ->
      let pc = if code = CT.StepOk then K.boundary (ticks-1) after else K.Stop DS.DriverWorkflowStepFailed in
      let q:N.quantum E.local N.Client (B.length bs) cap =
        {N.local'={E.conn=after;pc=E.Client pc;physical=fifo.physical;ahead=B.drop used fifo.buffered};
         consumed=fifo.used;emitted=B.empty;draws=[];attempts=[];milestones=marks;outcome=K.public_status pc} in
      let exact () : Lemma (E.reads ep ==> (forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
        q == E.read ep hist bs cap width other net app)) =
        if E.reads ep then (
          introduce forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
            q == E.read ep hist bs cap width other net app
          with (
            conclusive f ticks ep bs width cap hist other net app op fifo code used mid after marks;
            let _ = E.read ep hist bs cap width other net app in ())) in
      exact (); Some q

let handles (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{F.enabled n leaf ep}) (bs:B.bytes) (cap:nat) :
  Lemma (let E.Client (K.Read ticks) = ep.pc in let st = ep.conn in
    let fifo = FIFO.receive bs ep.physical ep.ahead In.capacity ticks width in
    let _,_,mid = step f st (decode st.cs_model.model_record.record_read) fifo.buffered in
    Some? (issue f decode width ep bs cap) <==>
      (Some? (F.issue f decode width ep bs cap) \/ P.selected n leaf mid \/ S.ControlFailed? mid.cs_model.model_control)) =
  match F.issue f decode width ep bs cap with | Some _ | None -> ()

module Offer = Atlas.KeySchedule.ActiveClientOfferLaw
module Probe = Atlas.KeySchedule.ActiveClientProbe

let waiting (budget:option SZ.t) (ep:E.local) =
  (match ep.pc with | E.Client (K.Tick ticks) -> within budget ticks | _ -> false) &&
  ep.conn.cs_model.model_config.config_role = S.ClientEndpoint &&
  (match ep.conn.cs_model.model_control with
   | S.ControlHandshaking S.HsEncryptedExtensionsReceived | S.ControlHandshaking S.HsCertificateValidated
   | S.ControlHandshaking S.HsCertificateVerifyVerified -> true | _ -> false)

let probe (#budget:option SZ.t) (ep:E.local{waiting budget ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\
    (match ep.pc with | E.Client (K.Tick t) -> SZ.fits t | _ -> False)})
  (hist:RT.trace) (net av cap:nat) :
  Lemma (Probe.idle ep.conn net /\ Offer.probed ep av cap == E.client_probe ep hist net av cap) =
  introduce forall kind. ~(C.local_action_enabled ep.conn net 0 kind) with
    (match kind with | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ());
  let E.Client (K.Tick ticks) = ep.pc in
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed ep.conn)

let kernel (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:E.local -> nat -> nat)
  (budget:option SZ.t) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (bs:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length bs) cap){Dist.supported d (fun q -> length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length bs) cap){Dist.supported d (fun q -> length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist bs cap work
    | N.Client -> if work > 0 && waiting budget ep then Dist.Return (Offer.probed ep (B.length bs) cap)
      else if work > 0 && select n leaf budget ep then (
        match issue f decode (width ep) ep bs cap with
        | Some q -> Dist.Return q | None -> tail.drive N.Client ep hist bs cap work)
      else tail.drive N.Client ep hist bs cap work in
  {tail with N.drive=drive}
