module Atlas.KeySchedule.ActiveClientHelloStep

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module HL = TLS13.Impl.Handle.Local
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module P = Atlas.KeySchedule.ClientHelloProduction
module Write = Atlas.KeySchedule.ActiveClientHelloWrite
module K = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module SZ = FStar.SizeT
module Seq = FStar.Seq
module G = TLS13.Wire.Generated.Handshake
module CH = TLS13.Wire.Generated.ClientHello
module RT = TLS13.Crypto.RandomTrace
module CPI = Common.ProtocolImplementation

private let packet_bound (s:CS.handshake_start{CM.valid_start s})
  : Lemma (let ch = CM.client_hello_of_start s in
    B.length (W.serialize_handshake (M.ClientHello ch)) <= 1761 /\ B.length (P.packet s) <= 1766) =
  let ch = CM.client_hello_of_start s in
  let hy = Some? s.start_client_hybrid_private in
  let sn = CM.cho_sn_ext (CM.cho_sni s) in
  let sg = CM.cho_sg_ext_g hy in
  let sa = CM.cho_sa_ext (CM.cho_sa_data (CM.cho_sa_list s)) in
  let ks = CM.cho_ks_ext_g hy s.start_client_hybrid_public s.start_client_key_share_public s.start_client_p256_public in
  let sv = CM.cho_sv_ext in
  TLS13.Wire.Spec.Reveal.Handshake.lemma_serialize_handshake_client_hello ch;
  G.handshake_bytesize_eq (G.Body_client_hello ch);
  CH.clientHello_extensions_list_bytesize_nil;
  CH.clientHello_extensions_list_bytesize_cons sv [];
  CH.clientHello_extensions_list_bytesize_cons ks [sv];
  CH.clientHello_extensions_list_bytesize_cons sa [ks;sv];
  CH.clientHello_extensions_list_bytesize_cons sg [sa;ks;sv];
  CH.clientHello_extensions_list_bytesize_cons sn [sg;sa;ks;sv];
  assert (B.length (W.serialize_handshake (M.ClientHello ch)) <= 1761);
  W.lemma_serialize_tls_message_handshake (M.ClientHello ch);
  W.lemma_parse_record_serialize_record TLS13.Types.Handshake (W.serialize_handshake (M.ClientHello ch))

let action = {CT.next_local_ready=true;next_local_kind=CT.LocalSendClientHello;next_local_payload=CT.LocalPayloadNone}

private let enabled (st:CS.connection_state) (capacity:nat)
  : Lemma (requires C.local_action_enabled st capacity 0 CT.LocalSendClientHello)
    (ensures C.next_local_action_exact st capacity 0 action) =
  let one (k:CT.local_event_kind) : Lemma (C.local_action_enabled st capacity 0 k ==> k == CT.LocalSendClientHello) =
    match k with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
    | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
    | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
    | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
    | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
    | CT.LocalFail | CT.LocalProcessPendingHandshake -> () in
  FStar.Classical.forall_intro one

private let fits_buffer (st:CS.connection_state) (capacity:SZ.t) : Lemma
  (let _,wire,_ = Write.state_wire st (SZ.v capacity) in B.length wire <= SZ.v capacity) =
  if CLH.client_hello_ready st (SZ.v capacity) then packet_bound (Some?.v st.cs_model.model_handshake.hs_start)

let step (st:CS.connection_state) (h:RT.trace) (capacity:SZ.t) (cap:nat) : GTot H.step =
  fits_buffer st capacity;
  let after,wire,ok = Write.state_wire st (SZ.v capacity) in
  let network = B.append wire (B.zeros (SZ.v capacity - B.length wire)) in
  let resp = {CT.status=(if ok then CT.StepOk else CT.IllegalTransition);
    network_out_len=SZ.uint_to_t (B.length wire);app_out_len=0sz} in
  let res = {DS.ready_local_action=action;ready_local_processed=true;ready_local_resp=resp;
    ready_local_written=SZ.uint_to_t (min cap (B.length wire))} in
  {H.before=st;after;history=h;final_history=h;action=H.Local res network B.empty}

private let legal (st after:CS.connection_state) (ev:CS.conn_event) (wire network:B.bytes)
  (resp:CT.client_response)
  : Lemma (requires CS.legal_connection_delta st {CS.delta_event=ev;delta_raw_sent=wire;delta_raw_received=B.empty} after /\
      resp.app_out_len == 0sz /\ SZ.v resp.network_out_len == B.length wire /\
      B.length wire <= B.length network /\ CPI.output_prefix network resp.network_out_len == wire /\
      (match ev with
       | CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.ClientHello ch)} -> resp.status == CT.StepOk /\
          W.parse_record wire == Some (TLS13.Types.Handshake,W.serialize_handshake (M.ClientHello ch),B.length wire)
       | CS.ConnLocalEvent (CS.LocalFail e) -> e == CM.tls_unexpected_message_error /\ resp.status == CT.IllegalTransition /\ wire == B.empty
       | _ -> False))
    (ensures CT.local_event_end_to_end_correct st after resp CT.LocalSendClientHello B.empty network B.empty) =
  let kind = CT.LocalSendClientHello in
  assert (CT.legal_response_for_event st after resp ev wire B.empty network B.empty);
  introduce exists e s r. CT.legal_response_for_event st after resp e s r network B.empty
    with ev wire B.empty and ();
  (match ev with
  | CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.ClientHello ch)} ->
    introduce exists ct frag. W.parse_record (CT.response_network_out resp network) ==
      Some (ct,frag,SZ.v resp.network_out_len) with TLS13.Types.Handshake (W.serialize_handshake (M.ClientHello ch)) and ();
    introduce exists e s r. CT.legal_local_response st after resp kind B.empty e s r network B.empty
      with ev wire B.empty and ()
  | CS.ConnLocalEvent (CS.LocalFail _) -> SZ.size_v_inj resp.network_out_len
  | _ -> false_elim ());
  CT.lemma_local_event_step_correct_end_to_end st after resp kind B.empty network B.empty

let generates (st:CS.connection_state{R.connection_state_consistent st}) (h:RT.trace)
  (capacity:SZ.t{C.local_action_enabled st (SZ.v capacity) 0 CT.LocalSendClientHello})
  (cap available:nat) (fuel:pos) : Lemma
  (let s = step st h capacity cap in let pc,q = Write.issue st (SZ.v capacity) fuel available cap in
   H.valid s /\ s.after == q.local' /\ K.advance (K.Tick fuel) s == Some pc /\
   R.connection_state_consistent s.after /\ s.after.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\
   s.history == h /\ s.final_history == h /\ J.exact s.before /\ J.exact s.after /\
   q.milestones == Atlas.KeySchedule.ActiveClientQuantum.new_milestones s /\
   (match s.action with | H.Local res network _ ->
      q.emitted == CPI.output_prefix network res.ready_local_written /\
      (H.write_complete s.action <==> res.ready_local_written == res.ready_local_resp.network_out_len)
    | _ -> False)) =
  let s = step st h capacity cap in
  let after,wire,ok = Write.state_wire st (SZ.v capacity) in
  let H.Local res network _ = s.action in
  let resp = res.ready_local_resp in
  fits_buffer st capacity;
  enabled st (SZ.v capacity);
  assert (network == B.append wire (B.zeros (SZ.v capacity - B.length wire)));
  assert (B.length network == SZ.v capacity);
  FStar.Seq.Properties.append_slices wire (B.zeros (SZ.v capacity - B.length wire));
  assert (CPI.output_prefix network resp.network_out_len == wire);
  let ev = if CLH.client_hello_ready st (SZ.v capacity) then (
    let start = Some?.v st.cs_model.model_handshake.hs_start in
    let ch = CM.client_hello_of_start start in
    CM.lemma_client_hello_of_start_matches start;
    packet_bound start;
    W.lemma_serialize_tls_message_handshake (M.ClientHello ch);
    W.lemma_parse_record_serialize_record TLS13.Types.Handshake (W.serialize_handshake (M.ClientHello ch));
    assert (CM.can_send_client_hello st ch wire);
    CM.lemma_sent_client_hello_state_evolves st ch wire;
    introduce exists (t:CS.handshake_start) raw. st.cs_model.model_handshake.hs_start == Some t /\
      CM.valid_start t /\ after == CM.sent_client_hello_state st (CM.client_hello_of_start t) raw /\
      CM.can_send_client_hello st (CM.client_hello_of_start t) raw /\ SZ.v resp.network_out_len == B.length raw /\
      Seq.equal raw (P.packet t) with start wire and ();
    CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.ClientHello ch)})
  else (CM.lemma_local_fail_state_evolves st CM.tls_unexpected_message_error;
    CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error)) in
  assert (HL.local_execution_result st after CT.LocalSendClientHello resp (B.length network));
  legal st after ev wire network resp;
  Seq.append_empty_r st.cs_wire_log.raw_received;
  TLS13.Impl.Client.StartPreservation.local st after resp CT.LocalSendClientHello B.empty network B.empty;
  AT.from_payload st after res B.empty network B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (H.valid s);
  J.reachable st; J.reachable after;
  Write.native s (SZ.v capacity) fuel available cap
