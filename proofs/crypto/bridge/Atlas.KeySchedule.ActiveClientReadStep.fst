module Atlas.KeySchedule.ActiveClientReadStep

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module CM = TLS13.Impl.ConnectionState.Model
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module H = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module DR = TLS13.Impl.Client.DrainReplay
module Drain = TLS13.Impl.Client.Drain
module D = Atlas.KeySchedule.ActiveClientDrain
module K = Atlas.KeySchedule.ActiveClientClock
module S = Atlas.KeySchedule.ActiveReadSchedule
module BS = Common.BufferedStream
module DW = TLS13.Impl.Parser.DecoderWF
module W = TLS13.Wire.Spec
module SZ = FStar.SizeT
module Seq = FStar.Seq

let dispatch (before mid:CS.connection_state) (resp:CT.client_buffer_response) (wire net app:B.bytes) =
  R.connection_state_consistent mid /\ resp.response.network_out_len == 0sz /\ resp.response.app_out_len == 0sz /\
  resp.response.status <> CT.NeedMoreInput /\ SZ.v resp.consumed_len <= B.length wire /\
  CT.coalesced_network_bytes_end_to_end_correct before mid resp wire net net app app /\
  C.coalesced_execution before mid resp wire net net app app

private let failed_drain (st:CS.connection_state{CS.ControlFailed? st.cs_model.model_control})
  : Lemma (D.next st == st) =
  match C.pending_prefix st with
  | Some (m,n) -> (match m with | TLS13.Messages.Certificate _ | TLS13.Messages.CertificateVerify _ | TLS13.Messages.Finished _ | _ -> ())
  | None -> ()

let conclusive (before:CS.connection_state) (h:RT.trace) (o b:B.bytes) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (r:S.reception o (B.append before.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel){
    S.consistent r /\ r.left > 0}) (resp:CT.client_buffer_response)
  (mid:CS.connection_state{dispatch before mid resp r.buffered net app})
  : GTot (s:H.step{H.valid s /\ s.before == before /\ s.after == D.next mid /\ R.connection_state_consistent s.after /\
    s.history == h /\ s.final_history == h /\
    H.step_received (B.append before.cs_wire_log.raw_received b) s.action == r.physical /\ H.step_sent B.empty s.action == B.empty /\
    K.advance (K.Read (SZ.v fuel)) s == Some (if resp.response.status = CT.StepOk then K.boundary (SZ.v fuel-1) s.after
      else K.Stop DS.DriverWorkflowStepFailed) /\
    (match s.action with | H.Network _ _ _ _ op -> SZ.v op.completed_drive_pending_len + SZ.v resp.consumed_len == B.length r.buffered
     | _ -> False)}) =
  let wire = r.buffered in
  let count = resp.consumed_len in let status = resp.response.status in
  let len = SZ.uint_to_t (B.length wire) in let remaining = SZ.uint_to_t (B.length wire - SZ.v count) in
  let result = {DS.buffered_network_read={network_read_prefix=wire;network_read_len=len;
    network_read_buffer_resp=resp;network_read_written=0sz};buffered_network_new_len=remaining} in
  let left = SZ.uint_to_t r.left in
  let outcome = if status = CT.StepOk then BS.DriveYield result count () left else BS.DriveReject result status left in
  let op = {BN.completed_drive_outcome=outcome;completed_drive_pending_len=remaining;
    completed_drive_read_start=B.append before.cs_wire_log.raw_received b;
    completed_drive_read_chunks=r.chunks;completed_drive_read_fuel=fuel} in
  introduce exists saved. Seq.equal (Ghost.reveal op.completed_drive_read_start)
    (B.append before.cs_wire_log.raw_received saved) /\ BN.completed_drive_input saved op with b and ();
  D.generates mid h (SZ.v fuel);
  let after = D.next mid in
  Drain.lemma_drained_network_intro before mid after resp wire net net app app;
  DR.network_intro before mid after resp wire net net app app;
  assert (BN.completed_drive_received_input before op);
  (if status = CT.StepOk then assert (BN.completed_drive_correct before after net net app app op)
   else assert (BN.completed_drive_correct before after net net app app op));
  {H.before=before;after=after;history=h;final_history=h;action=H.Network net net app app op}

private let malformed_response : CT.client_buffer_response =
  {response={status=CT.DecodeError;network_out_len=0sz;app_out_len=0sz};consumed_len=0sz}

private let malformed (st:CS.connection_state) (wire net app:B.bytes)
  : Lemma (requires R.connection_state_consistent st /\ not (W.record_prefix_incomplete wire) /\
    DW.buffered_plaintext st.cs_model.model_record.record_read wire == None)
    (ensures dispatch st (CM.local_fail_state st CM.tls_decode_error) malformed_response wire net app) =
  let after = CM.local_fail_state st CM.tls_decode_error in let resp = malformed_response in
  CM.lemma_local_fail_state_evolves st CM.tls_decode_error;
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  assert (CT.decode_error_response st after resp.response net app);
  assert (CT.some_legal_response st after resp.response net app);
  CT.lemma_decode_error_response_for_network_input st after resp.response (Seq.slice wire 0 0) net app;
  CT.lemma_network_bytes_decoded_message_projection_intro_consumed_zero st after resp wire net app;
  CT.lemma_network_bytes_decode_error_projection_intro_consumed_zero st after resp wire net app;
  CT.lemma_network_bytes_step_correct_end_to_end st after resp wire net net app app

let rejected (st:CS.connection_state{R.connection_state_consistent st}) (h:RT.trace) (o b:B.bytes)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (r:S.reception o (B.append st.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel){
    S.consistent r /\ r.left > 0 /\ DW.buffered_plaintext st.cs_model.model_record.record_read r.buffered == None})
  : GTot (s:H.step{H.valid s /\ s.before == st /\ s.after == CM.local_fail_state st CM.tls_decode_error /\
    s.history == h /\ s.final_history == h /\ R.connection_state_consistent s.after /\
    H.step_received (B.append st.cs_wire_log.raw_received b) s.action == r.physical /\ H.step_sent B.empty s.action == B.empty /\
    K.advance (K.Read (SZ.v fuel)) s == Some (K.Stop DS.DriverWorkflowStepFailed)}) =
  malformed st r.buffered net app;
  let after = CM.local_fail_state st CM.tls_decode_error in
  failed_drain after;
  conclusive st h o b fuel net app r malformed_response after

module M = TLS13.Messages
module T = TLS13.Types
module CL = TLS13.ConnectionLog
module Rec = TLS13.Record.Spec
module CSL = TLS13.ConnectionState.Lemmas
module RV = TLS13.Wire.Spec.RevealDecode
module HS = TLS13.Impl.Handle.Handshake
module Direct = Atlas.KeySchedule.ActiveDirect

private let handshake_type () : Lemma (TLS13.Impl.Messages.content_type_matches 0x16uy T.Handshake) = ()

private let code (ct:T.content_type) : c:FStar.UInt8.t{TLS13.Impl.Messages.content_type_matches c ct} =
  match ct with | T.Invalid -> 0uy | T.Change_cipher_spec -> 0x14uy | T.Alert -> 0x15uy | T.Handshake -> 0x16uy
    | T.Application_data -> 0x17uy

private let wire_parse (pt:M.plaintext) (msg:M.tls_message)
  : Lemma (requires CT.wire_parse_success (code pt.content_type) pt.fragment msg)
    (ensures W.parse_tls_message pt.content_type pt.fragment == Some msg) =
  eliminate exists ct. TLS13.Impl.Messages.content_type_matches (code pt.content_type) ct /\
    W.parse_tls_message ct pt.fragment == Some msg with
    (DW.fragment_type_matches (code pt.content_type) ct; DW.fragment_type_matches (code pt.content_type) pt.content_type)

private let opened_plaintext (st:CS.connection_state) (wire:B.bytes) (n:nat) (pt:M.plaintext)
  : Lemma (requires DW.buffered_plaintext st.cs_model.model_record.record_read wire == Some (n,true,pt))
    (ensures (n <= B.length wire /\ (let raw = B.take n wire in
      CT.protected_decoder_fragment_relation st (code pt.content_type) pt.fragment raw /\
      CS.raw_records_exactly raw T.Application_data 1 /\
      (exists cipher. W.parse_record raw == Some (T.Application_data,cipher,B.length raw)) /\
      CT.network_input_wf st (code pt.content_type) pt.fragment raw))) =
  let read = st.cs_model.model_record.record_read in
  match W.parse_record_wire wire with
  | Some (T.Application_data,_,count) ->
    if count <= B.length wire && B.length wire >= 5 then (
      let raw = B.take count wire in
      match W.parse_record raw with
      | Some (T.Application_data,cipher,k) ->
        if k = B.length raw then (
          W.lemma_parse_record_implies_parse_record_wire raw;
          CSL.lemma_parse_record_full_raw_records_exactly raw T.Application_data cipher;
          match Rec.open_record read (CT.record_header_aad raw) cipher with
          | Some (opened,next) -> (match W.parse_plaintext opened with
            | Some plain ->
              assert (plain == pt /\ n == count);
              assert (CT.protected_record_opened st raw cipher opened);
              let tag = code pt.content_type in
              assert (CT.decoder_fragment_matches_plaintext tag pt.fragment pt);
              assert (CT.protected_decoder_fragment_relation st tag pt.fragment raw);
              introduce forall msg. CT.wire_parse_success tag pt.fragment msg ==>
                CT.received_tls_raw_delta_legal st msg raw
              with introduce _ ==> _ with (
                wire_parse pt msg;
                assert (~(CS.network_message_is_cleartext CL.Received msg));
                assert (CS.protected_record_count CL.Received msg == 1))
            | _ -> ())
          | _ -> ())
      | _ -> ())
  | _ -> ()

private let plaintext (st:CS.connection_state) (wire:B.bytes) (n:nat) (prot:bool) (pt:M.plaintext)
  : Lemma (requires DW.buffered_plaintext st.cs_model.model_record.record_read wire == Some (n,prot,pt))
    (ensures n <= B.length wire /\ CT.network_input_wf st (code pt.content_type) pt.fragment (B.take n wire) /\
      CT.raw_record_parse_success (B.take n wire)) =
  if prot then opened_plaintext st wire n pt else
  match W.parse_record_wire wire with
  | Some (outer,frag,count) ->
    if count <= B.length wire && B.length wire >= 5 then (
      assert (outer <> T.Application_data /\ n == count /\ pt.fragment == frag /\ pt.content_type == outer);
      RV.lemma_parse_record_wire_prefix wire outer frag n;
      let raw = B.take n wire in let tag = code outer in
      DW.lemma_mk_cleartext_decoder_fragment_relation st tag outer frag raw;
      introduce forall msg. CT.wire_parse_success tag frag msg ==> CT.received_tls_raw_delta_legal st msg raw
      with introduce _ ==> _ with (
        wire_parse pt msg;
        assert (DW.buffered_message st.cs_model.model_record.record_read wire == Some (n,msg));
        S.decoded_prefix st wire n msg))
  | None -> ()

private let protected_message (m:M.handshake_msg) = match m with
  | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> True
  | _ -> False

private let handshake_parse (frag:B.bytes) (msg:M.tls_message)
  : Lemma (requires W.parse_tls_message T.Handshake frag == Some msg)
    (ensures CT.wire_parse_success 0x16uy frag msg) =
  introduce exists ct. TLS13.Impl.Messages.content_type_matches 0x16uy ct /\ W.parse_tls_message ct frag == Some msg
    with T.Handshake and ()

private let delivered (st:CS.connection_state{R.connection_state_consistent st}) (wire net app:B.bytes)
  (n:SZ.t{SZ.v n <= B.length wire}) (pt:M.plaintext) (m:M.handshake_msg)
  : Lemma (requires protected_message m /\ pt.content_type == T.Handshake /\
      DW.buffered_plaintext st.cs_model.model_record.record_read wire == Some (SZ.v n,true,pt) /\
      W.parse_tls_message T.Handshake pt.fragment == Some (M.TlsHandshake m) /\ HS.protected_receive_ready st m (B.length pt.fragment))
    (ensures (let resp = {CT.response={status=CT.StepOk;network_out_len=0sz;app_out_len=0sz};consumed_len=n} in
      dispatch st (Direct.next st CT.StepOk (Some (M.TlsHandshake m)) (B.take (SZ.v n) wire)) resp wire net app)) =
  let msg = M.TlsHandshake m in let raw = B.take (SZ.v n) wire in
  let after = Direct.next st CT.StepOk (Some msg) raw in
  let response = {CT.status=CT.StepOk;network_out_len=0sz;app_out_len=0sz} in let resp = {CT.response=response;consumed_len=n} in
  opened_plaintext st wire (SZ.v n) pt;
  handshake_parse pt.fragment msg;
  assert (CT.received_tls_raw_delta_legal st msg raw);
  W.lemma_parse_handshake_serialize_round_trip pt.fragment m;
  Seq.lemma_eq_elim pt.fragment (W.serialize_handshake m);
  (match m with
   | M.EncryptedExtensions ee -> CM.lemma_received_encrypted_extensions_state_evolves st ee raw
   | M.Certificate cert -> CM.lemma_received_certificate_state_evolves st cert raw
   | M.CertificateVerify cv -> CM.lemma_received_certificate_verify_state_evolves st cv raw
   | M.Finished fin -> CM.lemma_received_server_finished_state_evolves st fin raw
   | _ -> false_elim ());
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  assert (CT.legal_received_tls_response st after response msg raw net app);
  CT.lemma_network_bytes_decoded_message_projection_intro_handled st after resp wire 0x16uy pt.fragment msg raw net app;
  CT.lemma_network_bytes_decode_error_projection_intro_non_decode_error st after resp wire net app;
  CT.lemma_network_bytes_step_correct_end_to_end st after resp wire net net app app;
  match m with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> () | _ -> false_elim ()

private let refused (st:CS.connection_state{R.connection_state_consistent st}) (wire net app:B.bytes)
  (n:nat) (pt:M.plaintext) (m:M.handshake_msg)
  : Lemma (requires protected_message m /\ pt.content_type == T.Handshake /\
      DW.buffered_plaintext st.cs_model.model_record.record_read wire == Some (n,true,pt) /\
      W.parse_tls_message T.Handshake pt.fragment == Some (M.TlsHandshake m) /\ ~(HS.protected_receive_ready st m (B.length pt.fragment)))
    (ensures (let resp = {CT.response={status=CT.IllegalTransition;network_out_len=0sz;app_out_len=0sz};consumed_len=0sz} in
      dispatch st (CM.local_fail_state st CM.tls_unexpected_message_error) resp wire net app)) =
  opened_plaintext st wire n pt;
  let after = CM.local_fail_state st CM.tls_unexpected_message_error in
  let response = {CT.status=CT.IllegalTransition;network_out_len=0sz;app_out_len=0sz} in
  let resp = {CT.response=response;consumed_len=0sz} in
  CM.lemma_local_fail_state_evolves st CM.tls_unexpected_message_error;
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  assert (CT.unexpected_message_response st after response net app);
  CT.lemma_unexpected_message_response_for_network_input st after response (Seq.slice wire 0 0) net app;
  CT.lemma_network_bytes_decoded_message_projection_intro_consumed_zero st after resp wire net app;
  CT.lemma_network_bytes_decode_error_projection_intro_non_decode_error st after resp wire net app;
  CT.lemma_network_bytes_step_correct_end_to_end st after resp wire net net app app;
  match m with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> () | _ -> false_elim ()

module G = Atlas.KeySchedule.ActiveFragment

let whole (st:CS.connection_state{R.connection_state_consistent st}) (h:RT.trace) (o b:B.bytes)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) (n:nat) (pt:M.plaintext) (m:M.handshake_msg{protected_message m})
  (r:S.reception o (B.append st.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel){
    S.consistent r /\ r.left > 0 /\ DW.buffered_plaintext st.cs_model.model_record.record_read r.buffered == Some (n,true,pt) /\
    pt.content_type == T.Handshake /\ W.parse_tls_message T.Handshake pt.fragment == Some (M.TlsHandshake m)})
  : GTot (s:H.step{H.valid s /\ s.before == st /\ R.connection_state_consistent s.after /\ s.history == h /\ s.final_history == h /\
    H.step_received (B.append st.cs_wire_log.raw_received b) s.action == r.physical /\ H.step_sent B.empty s.action == B.empty /\
    (if G.native_gate st m (B.length pt.fragment) then n <= B.length r.buffered /\
      s.after == D.next (Direct.next st CT.StepOk (Some (M.TlsHandshake m)) (B.take n r.buffered)) /\
      K.advance (K.Read (SZ.v fuel)) s == Some (K.boundary (SZ.v fuel-1) s.after)
     else s.after == CM.local_fail_state st CM.tls_unexpected_message_error /\
      K.advance (K.Read (SZ.v fuel)) s == Some (K.Stop DS.DriverWorkflowStepFailed))}) =
  let wire = r.buffered in opened_plaintext st wire n pt;
  if G.native_gate st m (B.length pt.fragment) then (
    let count = SZ.uint_to_t n in
    delivered st wire net app count pt m;
    let resp = {CT.response={status=CT.StepOk;network_out_len=0sz;app_out_len=0sz};consumed_len=count} in
    conclusive st h o b fuel net app r resp (Direct.next st CT.StepOk (Some (M.TlsHandshake m)) (B.take n wire)))
  else (
    refused st wire net app n pt m;
    let after = CM.local_fail_state st CM.tls_unexpected_message_error in
    failed_drain after;
    let resp = {CT.response={status=CT.IllegalTransition;network_out_len=0sz;app_out_len=0sz};consumed_len=0sz} in
    conclusive st h o b fuel net app r resp after)

let fragment (st:CS.connection_state) (frag:B.bytes) : GTot (option CS.protected_handshake_step) =
  let buffer = if C.protected_buffer_ready st frag then Some (C.buffer_step frag) else None in
  match W.parse_handshake frag with
  | Some (m,n) -> if C.protected_head_ready st m n then Some (C.head_step frag m n) else buffer
  | None -> buffer

private let fragment_legal (st:CS.connection_state) (frag:B.bytes) (op:CS.protected_handshake_step)
  : Lemma (requires fragment st frag == Some op)
    (ensures CS.legal_event st.cs_model (CS.ConnProtectedHandshake op) /\
      op.protected_handshake_fragment == frag /\ op.protected_handshake_head /\ op.protected_handshake_offset == 0 /\
      (if op.protected_handshake_buffering then True else W.parse_handshake frag ==
        Some (op.protected_handshake_message,op.protected_handshake_consumed))) =
  if op.protected_handshake_buffering then (
    assert (op == C.buffer_step frag /\ C.protected_buffer_ready st frag);
    let b = st.cs_model.model_handshake.hs_buffers in
    if b.hb_encrypted_server_handshake_parsed >= B.length b.hb_encrypted_server_handshake_bytes then
      TLS13.Wire.Spec.Reveal.Handshake.lemma_parse_handshake_none_of_lp_none frag;
    (match st.cs_model.model_control with | CS.ControlHandshaking _ -> () | _ -> false_elim ()))
  else (
    match W.parse_handshake frag with
    | Some (m,n) ->
      assert (C.protected_head_ready st m n /\ op == C.head_step frag m n);
      W.lemma_parse_handshake_stream_def frag; W.lemma_parse_handshake_stream_bounds frag (M.TlsHandshake m) n;
      Seq.lemma_eq_elim (Seq.slice frag 0 (B.length frag)) frag;
      (match m with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> () | _ -> false_elim ())
    | None -> false_elim ())

private let fragment_result (st:CS.connection_state{R.connection_state_consistent st}) (wire net app:B.bytes)
  (pt:M.plaintext) (n:SZ.t{SZ.v n <= B.length wire}) (op:CS.protected_handshake_step)
  : Lemma (requires DW.buffered_plaintext st.cs_model.model_record.record_read wire == Some (SZ.v n,true,pt) /\
    pt.content_type == T.Handshake /\ W.parse_tls_message T.Handshake pt.fragment == None /\ fragment st pt.fragment == Some op)
    (ensures (let raw = B.take (SZ.v n) wire in let mid = CM.protected_handshake_state st op raw in
      let resp = {CT.response={status=CT.StepOk;network_out_len=0sz;app_out_len=0sz};consumed_len=n} in
      dispatch st mid resp wire net app)) =
  let raw = B.take (SZ.v n) wire in let mid = CM.protected_handshake_state st op raw in
  let response = {CT.status=CT.StepOk;network_out_len=0sz;app_out_len=0sz} in
  let resp = {CT.response=response;consumed_len=n} in
  opened_plaintext st wire (SZ.v n) pt;
  fragment_legal st pt.fragment op;
  handshake_type ();
  if op.protected_handshake_buffering then CT.lemma_protected_buffer_decoder_projection st 0x16uy pt.fragment raw op
  else CT.lemma_protected_head_decoder_projection st 0x16uy pt.fragment raw op;
  CT.lemma_legal_protected_handshake_step_some st.cs_model op;
  CM.lemma_protected_handshake_state_evolves st op raw;
  CT.lemma_protected_handshake_step_correct_intro st response op raw net app;
  (match W.parse_record_wire raw with | Some (outer,cipher,k) ->
    W.lemma_parse_record_wire_some_consumed_positive raw outer cipher k
   | None -> W.lemma_parse_record_implies_parse_record_wire raw; false_elim ());
  assert (C.coalesced_protected_response st mid resp wire net net app app (SZ.v n) op);
  match W.parse_handshake pt.fragment with | Some (m,k) -> (if C.protected_head_ready st m k then () else ()) | None -> ()

let fragmented (st:CS.connection_state{R.connection_state_consistent st}) (h:RT.trace) (o b:B.bytes)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) (n:nat) (pt:M.plaintext) (op:CS.protected_handshake_step)
  (r:S.reception o (B.append st.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel){
    S.consistent r /\ r.left > 0 /\ DW.buffered_plaintext st.cs_model.model_record.record_read r.buffered == Some (n,true,pt) /\
    pt.content_type == T.Handshake /\ W.parse_tls_message T.Handshake pt.fragment == None /\ fragment st pt.fragment == Some op})
  : GTot (s:H.step{H.valid s /\ s.before == st /\ R.connection_state_consistent s.after /\ s.history == h /\ s.final_history == h /\
    H.step_received (B.append st.cs_wire_log.raw_received b) s.action == r.physical /\ H.step_sent B.empty s.action == B.empty /\
    n <= B.length r.buffered /\ s.after == D.next (CM.protected_handshake_state st op (B.take n r.buffered)) /\
    K.advance (K.Read (SZ.v fuel)) s == Some (K.boundary (SZ.v fuel-1) s.after)}) =
  opened_plaintext st r.buffered n pt;
  let count = SZ.uint_to_t n in
  fragment_result st r.buffered net app pt count op;
  let resp = {CT.response={status=CT.StepOk;network_out_len=0sz;app_out_len=0sz};consumed_len=count} in
  conclusive st h o b fuel net app r resp (CM.protected_handshake_state st op (B.take n r.buffered))

module SH = TLS13.Wire.Generated.ServerHello
module SHB = TLS13.Wire.Generated.ServerHello_body
module Gen = TLS13.Wire.Generated.Handshake
module HR = TLS13.Wire.Spec.Reveal.Handshake
module LP = LowParse.Spec
module Sem = TLS13.Wire.Semantics

private let hello_legal (st:CS.connection_state) (frag:B.bytes) (sh:SH.serverHello)
  : Lemma (requires W.parse_tls_message T.Handshake frag == Some (M.TlsHandshake (M.ServerHello sh)) /\
                    Direct.hello st (B.length frag))
    (ensures CS.legal_event st.cs_model (CS.ConnNetworkEvent {
      CL.message_direction=CL.Received;message_value=M.TlsHandshake (M.ServerHello sh)})) =
  let msg = M.ServerHello sh in let low = Gen.Body_server_hello sh in
  W.lemma_parse_tls_message_round_trip T.Handshake frag;
  Seq.lemma_eq_elim frag (W.serialize_handshake msg);
  HR.lemma_serialize_handshake_server_hello sh;
  Seq.lemma_eq_elim (W.serialize_handshake msg) (LP.serialize Gen.handshake_serializer low);
  LP.parse_serialize Gen.handshake_serializer low;
  (match sh.body with
   | SHB.HelloRetryRequest body ->
     W.lemma_synth_handshake_msg_server_hello_hrr sh body;
     HR.lemma_ptm_handshake_some frag low M.HelloRetryRequest
   | SHB.ServerHello_body_false body ->
     W.lemma_synth_handshake_msg_server_hello_sh sh body;
     if not (W.serverHello_representable sh) then (
       W.lemma_parse_handshake_none_of_synth_none frag low (B.length frag);
       W.lemma_ptm_handshake_fallback frag));
  W.lemma_serverHello_representable sh;
  match Sem.serverHello_cipher_suite sh with
  | Some suite ->
    let start = Some?.v st.cs_model.model_handshake.hs_start in
    (match start.start_cipher_suites with
     | T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_ ->
       (match suite with | T.TLS_CHACHA20_POLY1305_SHA256 | T.TLS_AES_128_GCM_SHA256 | T.Unknown_cipherSuite _ -> ())
     | _ -> false_elim ())
  | None -> false_elim ()

module Side = TLS13.Impl.Client.HandshakeSideInput
module I = Atlas.KeySchedule.ClientInput

let parsed_handshake_type (pt:M.plaintext) (m:M.handshake_msg)
  : Lemma (requires W.parse_tls_message pt.content_type pt.fragment == Some (M.TlsHandshake m))
    (ensures pt.content_type == T.Handshake) =
  match pt.content_type with
  | T.Handshake -> ()
  | T.Invalid -> W.lemma_parse_tls_message_invalid_none pt.fragment
  | T.Alert -> TLS13.Wire.Spec.Reveal.Alert.lemma_ptm_alert pt.fragment
  | T.Change_cipher_spec -> TLS13.Wire.Spec.Reveal.Record.lemma_ptm_change_cipher_spec pt.fragment
  | T.Application_data -> TLS13.Wire.Spec.Reveal.Record.lemma_ptm_application_data pt.fragment

private let direct_status (st:CS.connection_state) (pt:M.plaintext) =
  Direct.status (I.structural st) (G.native_gate st) (Direct.hello st)
    (W.parse_tls_message pt.content_type pt.fragment) (B.length pt.fragment)

private let accepted_delta (st:CS.connection_state{R.connection_state_consistent st /\ Side.active st})
  (pt:M.plaintext) (msg:M.tls_message) (raw:B.bytes)
  : Lemma (requires W.parse_tls_message pt.content_type pt.fragment == Some msg /\
    direct_status st pt <> CT.IllegalTransition /\ CT.received_tls_raw_delta_legal st msg raw)
    (ensures (let s = direct_status st pt in let mid = Direct.next st s (Some msg) raw in
      (s == CT.StepOk \/ s == CT.ConnectionFailed) /\ R.connection_state_consistent mid /\
      CT.event_api_app_out (CS.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=msg}) == B.empty /\
      CT.legal_delta st mid (CS.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=msg}) B.empty raw)) =
  match msg with
  | M.TlsHandshake m ->
    parsed_handshake_type pt m;
    W.lemma_parse_tls_message_round_trip T.Handshake pt.fragment;
    (match m with
     | M.ServerHello sh -> hello_legal st pt.fragment sh; CM.lemma_received_server_hello_state_evolves st sh raw
     | M.HelloRetryRequest -> CM.lemma_received_hello_retry_request_rejected_state_evolves st raw
     | M.EncryptedExtensions v -> CM.lemma_received_encrypted_extensions_state_evolves st v raw
     | M.Certificate v -> CM.lemma_received_certificate_state_evolves st v raw
     | M.CertificateVerify v -> CM.lemma_received_certificate_verify_state_evolves st v raw
     | M.Finished v -> CM.lemma_received_server_finished_state_evolves st v raw
     | M.ClientHello _ -> false_elim ())
  | M.TlsAlert a -> CM.lemma_received_alert_failure_state_evolves st a raw
  | M.TlsChangeCipherSpec -> CM.lemma_received_change_cipher_spec_state_evolves st raw
  | _ -> false_elim ()

private let execution (st:CS.connection_state{Side.active st}) (pt:M.plaintext) (raw:B.bytes)
  : Lemma (let p = W.parse_tls_message pt.content_type pt.fragment in let s = direct_status st pt in
    TLS13.Impl.Handle.Dispatch.message_execution st (Direct.next st s p raw)
      {CT.status=s;network_out_len=0sz;app_out_len=0sz} p (B.length pt.fragment) raw /\
    s <> CT.NeedMoreInput) =
  match W.parse_tls_message pt.content_type pt.fragment with
  | Some (M.TlsHandshake (M.ServerHello _)) ->
    (match st.cs_model.model_handshake.hs_start with
     | Some v -> (match v.start_cipher_suites with
       | T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_ -> () | _ -> ())
     | None -> ())
  | Some (M.TlsHandshake m) -> (match m with
    | M.ClientHello _ | M.HelloRetryRequest | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ | _ -> ())
  | Some m -> (match m with | M.TlsAlert _ | M.TlsChangeCipherSpec | _ -> ())
  | None -> ()

private let direct_result (st:CS.connection_state{R.connection_state_consistent st /\ Side.active st})
  (wire net app:B.bytes) (n:SZ.t{SZ.v n <= B.length wire}) (prot:bool) (pt:M.plaintext)
  : Lemma (requires DW.buffered_plaintext st.cs_model.model_record.record_read wire == Some (SZ.v n,prot,pt) /\
    (prot /\ pt.content_type == T.Handshake /\ W.parse_tls_message T.Handshake pt.fragment == None ==>
       fragment st pt.fragment == None))
    (ensures (let parsed = W.parse_tls_message pt.content_type pt.fragment in let s = direct_status st pt in
      let raw = B.take (SZ.v n) wire in let mid = Direct.next st s parsed raw in
      let resp = {CT.response={status=s;network_out_len=0sz;app_out_len=0sz};
        consumed_len=(if s = CT.IllegalTransition || s = CT.DecodeError then 0sz else n)} in
      dispatch st mid resp wire net app)) =
  let parsed = W.parse_tls_message pt.content_type pt.fragment in let s = direct_status st pt in
  let raw = B.take (SZ.v n) wire in let mid = Direct.next st s parsed raw in
  let response = {CT.status=s;network_out_len=0sz;app_out_len=0sz} in
  let resp = {CT.response=response;consumed_len=(if s = CT.IllegalTransition || s = CT.DecodeError then 0sz else n)} in
  execution st pt raw;
  assert (C.direct_execution st mid resp wire);
  plaintext st wire (SZ.v n) prot pt;
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  (match parsed with
  | None ->
    CM.lemma_local_fail_state_evolves st CM.tls_decode_error;
    CT.lemma_decode_error_response_for_network_input st mid response (Seq.slice wire 0 0) net app;
    CT.lemma_network_bytes_decoded_message_projection_intro_consumed_zero st mid resp wire net app;
    CT.lemma_network_bytes_decode_error_projection_intro_consumed_zero st mid resp wire net app;
    assert (CT.network_bytes_step_correct st mid resp wire net net app app)
  | Some msg ->
    let tag = code pt.content_type in
    introduce exists ct. TLS13.Impl.Messages.content_type_matches tag ct /\ W.parse_tls_message ct pt.fragment == Some msg
      with pt.content_type and ();
    assert (CT.received_tls_raw_delta_legal st msg raw);
    (if s = CT.IllegalTransition then (
      (match msg with | M.TlsHandshake _ | M.TlsChangeCipherSpec | M.TlsAlert _ | _ -> ());
      assert (mid == CM.local_fail_state st CM.tls_unexpected_message_error);
      CM.lemma_local_fail_state_evolves st CM.tls_unexpected_message_error;
      CT.lemma_unexpected_message_response_for_network_input st mid response (Seq.slice wire 0 0) net app;
      CT.lemma_network_bytes_decoded_message_projection_intro_consumed_zero st mid resp wire net app;
      assert (CT.network_bytes_step_correct st mid resp wire net net app app))
    else (
      accepted_delta st pt msg raw;
      assert (CT.legal_received_tls_response st mid response msg raw net app);
      CT.lemma_network_bytes_decoded_message_projection_intro_handled st mid resp wire tag pt.fragment msg raw net app;
      assert (CT.network_bytes_step_correct st mid resp wire net net app app)));
    CT.lemma_network_bytes_decode_error_projection_intro_non_decode_error st mid resp wire net app);
  CT.lemma_network_bytes_step_correct_end_to_end st mid resp wire net net app app;
  if prot && pt.content_type = T.Handshake && None? parsed then
    (match W.parse_handshake pt.fragment with | Some (m,k) -> () | None -> ())

private let record (st:CS.connection_state{R.connection_state_consistent st /\ Side.active st})
  (wire:B.bytes{SZ.fits (B.length wire) /\ not (W.record_prefix_incomplete wire)}) (net app:B.bytes)
  : GTot (v:(CT.client_buffer_response & CS.connection_state){let resp,mid = v in dispatch st mid resp wire net app}) =
  match DW.buffered_plaintext st.cs_model.model_record.record_read wire with
  | None -> malformed st wire net app; malformed_response, CM.local_fail_state st CM.tls_decode_error
  | Some (count,prot,pt) ->
    plaintext st wire count prot pt;
    let n = SZ.uint_to_t count in let raw = B.take count wire in
    let parsed = W.parse_tls_message pt.content_type pt.fragment in
    let op = if prot && pt.content_type = T.Handshake && None? parsed then fragment st pt.fragment else None in
    match op with
    | Some action ->
      fragment_result st wire net app pt n action;
      {CT.response={status=CT.StepOk;network_out_len=0sz;app_out_len=0sz};consumed_len=n},
      CM.protected_handshake_state st action raw
    | None ->
      direct_result st wire net app n prot pt;
      let s = direct_status st pt in
      {CT.response={status=s;network_out_len=0sz;app_out_len=0sz};
       consumed_len=(if s = CT.IllegalTransition || s = CT.DecodeError then 0sz else n)}, Direct.next st s parsed raw

module QR = Atlas.KeySchedule.ActiveClientReadQuantum
module Replay = Atlas.KeySchedule.ReadReplay
module Journal = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module Session = Atlas.KeySchedule.ActiveClientSession
module N = Atlas.KeySchedule.ActiveHandshake

let client_read (st:CS.connection_state{R.connection_state_consistent st /\ Side.active st})
  (h:RT.trace) (o:B.bytes) (b:B.bytes{B.length b <= SZ.v DS.driver_rx_capacity})
  (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  : GTot (v:(H.step & K.cursor & B.bytes & nat){let s,pc,left,used = v in
    let history = B.append st.cs_wire_log.raw_received b in
    H.valid s /\ s.before == st /\ R.connection_state_consistent s.after /\ s.history == h /\ s.final_history == h /\
    K.advance (K.Read (SZ.v fuel)) s == Some pc /\ H.step_sent B.empty s.action == B.empty /\
    used <= B.length o /\ B.length left <= SZ.v DS.driver_rx_capacity /\
    H.step_received history s.action == B.append history (B.take used o) /\
    (CT.connection_control_not_failed s.after ==> H.step_received history s.action == B.append s.after.cs_wire_log.raw_received left)}) =
  let raw = st.cs_wire_log.raw_received in let history = B.append raw b in
  let r = S.receive o history b (SZ.v DS.driver_rx_capacity) (SZ.v fuel) width in
  Replay.received_append raw b r.chunks;
  if not (r.left > 0) then (
    let s = S.client st h o b (SZ.v DS.driver_rx_capacity) fuel net app r in
    s,K.Stop DS.DriverWorkflowExhausted,r.buffered,r.used)
  else (
    let resp,mid = record st r.buffered net app in
    let s = conclusive st h o b fuel net app r resp mid in
    D.generates mid h (SZ.v fuel);
    Drain.lemma_drained_network_intro st mid s.after resp r.buffered net net app app;
    QR.consumed_log st s.after resp r.buffered net net app app;
    let n = SZ.v resp.consumed_len in
    FStar.Seq.Properties.lemma_split r.buffered n;
    Seq.lemma_eq_elim r.buffered (B.append (B.take n r.buffered) (B.drop n r.buffered));
    Seq.append_assoc raw (B.take n r.buffered) (B.drop n r.buffered);
    let pc = if resp.response.status = CT.StepOk then K.boundary (SZ.v fuel-1) s.after else K.Stop DS.DriverWorkflowStepFailed in
    s,pc,B.drop n r.buffered,r.used)

let client_quantum (st:CS.connection_state{R.connection_state_consistent st /\ Side.active st})
  (h:RT.trace) (o:B.bytes) (b:B.bytes{B.length b <= SZ.v DS.driver_rx_capacity})
  (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) (cap:nat)
  : GTot (v:(K.cursor & B.bytes & N.quantum CS.connection_state N.Client (B.length o) cap){
    let pc,left,q = v in Session.action st q /\ R.connection_state_consistent q.local' /\
    QR.events st q.local' == Some q.milestones /\ q.draws == [] /\ q.attempts == [] /\ q.emitted == B.empty /\
    q.outcome == K.public_status pc /\ B.length left <= SZ.v DS.driver_rx_capacity /\
    (CT.connection_control_not_failed q.local' ==> B.append (B.append st.cs_wire_log.raw_received b) (B.take q.consumed o) ==
      B.append q.local'.cs_wire_log.raw_received left)}) =
  let s,pc,left,used = client_read st h o b width fuel net app in
  Journal.reachable st; Journal.reachable s.after; QR.event_law s;
  let q:N.quantum CS.connection_state N.Client (B.length o) cap = {local'=s.after;consumed=used;emitted=B.empty;
    attempts=[];draws=[];outcome=K.public_status pc;milestones=Q.new_milestones s} in
  introduce exists (a:H.step). H.valid a /\ Journal.exact a.before /\ Journal.exact a.after /\
    a.before == st /\ a.after == q.local' /\ Q.new_milestones a == q.milestones with s and ();
  pc,left,q

let receipt (st:CS.connection_state{R.connection_state_consistent st /\ Side.active st})
  (h:RT.trace) (o:B.bytes) (b:B.bytes{B.length b <= SZ.v DS.driver_rx_capacity})
  (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) (cap:nat) :
  Lemma (let pc,left,q = client_quantum st h o b width fuel net app cap in
    let fifo = S.receive o (B.append st.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel) width in
    if fifo.left = 0 then q.local' == st /\ q.milestones == [] /\ pc == K.Stop DS.DriverWorkflowExhausted /\
      q.consumed == fifo.used /\ left == fifo.buffered else
      exists (resp:CT.client_buffer_response). DR.network st q.local' resp fifo.buffered net net app app /\
        SZ.v resp.consumed_len <= B.length fifo.buffered /\ q.consumed == fifo.used /\ left == B.drop (SZ.v resp.consumed_len) fifo.buffered /\
        pc == (if resp.response.status = CT.StepOk then K.boundary (SZ.v fuel-1) q.local' else K.Stop DS.DriverWorkflowStepFailed)) =
  let fifo = S.receive o (B.append st.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel) width in
  if fifo.left > 0 then (
    let resp,mid = record st fifo.buffered net app in
    D.generates mid h (SZ.v fuel);
    DR.network_intro st mid (D.next mid) resp fifo.buffered net net app app;
    let pc,left,q = client_quantum st h o b width fuel net app cap in
    introduce exists (v:CT.client_buffer_response). DR.network st q.local' v fifo.buffered net net app app /\
      SZ.v v.consumed_len <= B.length fifo.buffered /\ q.consumed == fifo.used /\ left == B.drop (SZ.v v.consumed_len) fifo.buffered /\
      pc == (if v.response.status = CT.StepOk then K.boundary (SZ.v fuel-1) q.local' else K.Stop DS.DriverWorkflowStepFailed)
    with resp and ())
