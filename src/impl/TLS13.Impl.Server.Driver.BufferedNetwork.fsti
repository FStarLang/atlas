module TLS13.Impl.Server.Driver.BufferedNetwork

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module Bounds = TLS13.Impl.ConnectionState.Bounds
module BS = Common.BufferedStream
module BT = Common.BufferedTCP
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module CryptoSpec = TLS13.Crypto.Spec
module DS = TLS13.Impl.Server.Driver.State
module S = TLS13.Impl.Server
module SN = TLS13.Impl.Server.Network
module Sig = TLS13.Impl.Server.SignaturePreservation
module O = TLS13.Impl.ServerCredentials
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module M = TLS13.Messages
module Seq = FStar.Seq
module Sem = TLS13.Wire.Semantics
module SS = TLS13.Impl.Server.Send
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module W = TLS13.Wire.Spec
module DW = TLS13.Impl.Parser.DecoderWF
module CL = TLS13.ConnectionLog
module CPI = Common.ProtocolImplementation
module MR = Pulse.Lib.MonotonicGhostRef
module List = FStar.List.Tot

noextract
let received_indexed (d:DS.buffered_driver) (st:CS.connection_state)
  (certificate_chain identity buffered:B.bytes) (buffered_len:SZ.t) (received:B.bytes) : slprop =
  exists* model committed sent.
    DS.buffered_driver_indexed d st certificate_chain identity buffered buffered_len
      model received committed sent

noeq type network_read_result = {
  network_read_len: SZ.t;
  network_read_buffer_resp: ST.server_buffer_response;
  network_read_written: SZ.t;
  network_read_prefix: Ghost.erased (b:B.bytes{B.length b <= SZ.v DS.driver_rx_capacity});
}

noeq type buffered_network_result = {
  buffered_network_read: network_read_result;
  buffered_network_new_len: SZ.t;
}

noextract
let result_input (result:buffered_network_result) : GTot B.bytes =
  Ghost.reveal result.buffered_network_read.network_read_prefix

noeq type completed_drive = {
  completed_drive_outcome:
    BS.drive_outcome unit ST.server_status buffered_network_result;
  completed_drive_pending_len: SZ.t;
  completed_drive_read_start: Ghost.erased B.bytes;
  completed_drive_read_chunks: Ghost.erased (list B.bytes);
  completed_drive_read_fuel: Ghost.erased SZ.t;
}

noeq type local_write_result = {
  local_write_resp: ST.server_response;
  local_write_written: SZ.t;
}

noextract
let local_event_ready
  (st:CS.connection_state)
  (kind:ST.local_event_kind)
  (payload certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  : prop =
  kind <> ST.LocalSelectServerParameters /\
  kind <> ST.LocalStartServer /\
  kind <> ST.LocalSendServerHello /\
  ST.server_local_event_input_ready_with_credentials
    st kind payload certificate_chain credential_identity /\
  (kind == ST.LocalVerifyClientFinished /\
   Some? st.CS.cs_model.CS.model_handshake.CS.hs_client_finished ==>
   B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript + 36 <=
     Bounds.max_transcript_len /\
   CM.can_verify_client_finished st
     (Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_client_finished)) /\
  (kind == ST.LocalSendCertificateVerify /\
   Some? st.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify ==>
   (let cv =
      Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify in
    B.length (W.serialize_handshake (M.CertificateVerify cv)) ==
      8 + B.length (Sem.certificateVerify_signature_bytes cv) /\
    B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript +
      B.length (W.serialize_handshake (M.CertificateVerify cv)) <=
        Bounds.max_transcript_len)) /\
  (kind == ST.LocalSendCertificate ==>
   1 <= B.length certificate_chain /\
   B.length certificate_chain <= 32768 /\
   B.length (W.serialize_handshake
     (M.Certificate (SS.mk_cert_witness certificate_chain))) ==
       13 + B.length certificate_chain)

noextract
let local_event_success_correct
  (st0 st1:CS.connection_state)
  (resp:ST.server_response)
  (kind:ST.local_event_kind)
  (payload:B.bytes)
  : prop =
  (kind == ST.LocalDeriveSharedSecret /\
  resp.ST.status == ST.StepOk ==>
  exists (shared:TLS13.Crypto.Spec.x25519_shared_secret).
   st1 == CM.derived_shared_secret_state st0 shared /\
   (* G2 stage S6.8d: group-agile.  The ECDH runs at the group the stored
      ClientHello's accepted key_share offer names, which is the group the
      selection names too (that pin is carried by
      ST.server_local_event_input_ready). *)
   (match st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
    | Some ch ->
      (let g = CM.client_hello_kex_group_for ch in
       match CS.client_hello_kex ch g with
       | Some client_public ->
         CryptoSpec.kex_shared g payload client_public == Some shared
       | None -> False)
    | None -> False)) /\
  (kind == ST.LocalDeriveSharedSecret /\
   TLS13.Impl.ConnectionState.LocalHandshake.server_x25519_derivable st0 payload ==>
   resp.ST.status == ST.StepOk)

fn process_local_event_indexed
  (#log:GR.ref RT.trace)
  (#model:Ghost.erased BT.phys_buffer)
  (#received:Ghost.erased B.bytes) (#committed:Ghost.erased B.bytes) (#sent:Ghost.erased B.bytes)
  (d:DS.buffered_driver)
  (kind:ST.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len
      (Ghost.reveal model) (Ghost.reveal received) (Ghost.reveal committed) (Ghost.reveal sent) **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      local_event_ready 'st0 kind (Ghost.reveal 'payload_bytes)
        (Ghost.reveal 'certificate_chain) (Ghost.reveal 'credential_identity))
  returns result:local_write_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      S.traced_local_transition log 'history 'st0 st1 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) kind result.local_write_resp **
      Interrupted.settled_indexed
        (SZ.eq result.local_write_written result.local_write_resp.ST.network_out_len)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
        (Ghost.reveal model) (Ghost.reveal received) (Ghost.reveal committed)
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.local_write_written)) **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      MR.snapshot d.DS.buffered_driver_tcp_history
        (DS.server_driver_history (Ghost.reveal received)
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.local_write_written))) **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        S.flight_send_result 'st0 kind (SZ.v network_out_len) result.local_write_resp /\
        (kind == ST.LocalSignCertificateVerify ==>
          network_out_bytes == Ghost.reveal 'old_network_out /\
          app_out_bytes == Ghost.reveal 'old_app_out) /\
        ST.server_local_event_end_to_end_correct
          'st0 st1 result.local_write_resp kind (Ghost.reveal 'payload_bytes)
          network_out_bytes app_out_bytes /\
        local_event_success_correct
          'st0 st1 result.local_write_resp kind (Ghost.reveal 'payload_bytes) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
        SZ.v result.local_write_written <= SZ.v result.local_write_resp.ST.network_out_len)

fn process_local_event_traced
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (kind:ST.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      local_event_ready 'st0 kind (Ghost.reveal 'payload_bytes)
        (Ghost.reveal 'certificate_chain) (Ghost.reveal 'credential_identity))
  returns result:local_write_result
  ensures
    exists* st1 network_out_bytes app_out_bytes received.
      S.traced_local_transition log 'history 'st0 st1 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) kind result.local_write_resp **
      Interrupted.after_write_sent
        (SZ.eq result.local_write_written result.local_write_resp.ST.network_out_len)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.local_write_written)) **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      MR.snapshot d.DS.buffered_driver_tcp_history
        (DS.server_driver_history received
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.local_write_written))) **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        S.flight_send_result 'st0 kind (SZ.v network_out_len) result.local_write_resp /\
        (kind == ST.LocalSignCertificateVerify ==>
          network_out_bytes == Ghost.reveal 'old_network_out /\
          app_out_bytes == Ghost.reveal 'old_app_out) /\
        ST.server_local_event_end_to_end_correct
          'st0 st1 result.local_write_resp kind (Ghost.reveal 'payload_bytes)
          network_out_bytes app_out_bytes /\
        local_event_success_correct
          'st0 st1 result.local_write_resp kind (Ghost.reveal 'payload_bytes) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
        SZ.v result.local_write_written <= SZ.v result.local_write_resp.ST.network_out_len)

fn process_local_event
  (d:DS.buffered_driver)
  (kind:ST.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      local_event_ready
        'st0
        kind
        (Ghost.reveal 'payload_bytes)
        (Ghost.reveal 'certificate_chain)
        (Ghost.reveal 'credential_identity))
  returns result:local_write_result
  ensures
    exists* st1 network_out_bytes app_out_bytes received.
      Interrupted.after_write
        (SZ.eq result.local_write_written result.local_write_resp.ST.network_out_len)
        d
        st1
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      MR.snapshot d.DS.buffered_driver_tcp_history
        (DS.server_driver_history received
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.local_write_written))) **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        ST.server_local_event_end_to_end_correct
          'st0
          st1
          result.local_write_resp
          kind
          (Ghost.reveal 'payload_bytes)
          network_out_bytes
          app_out_bytes /\
        local_event_success_correct
          'st0
          st1
          result.local_write_resp
          kind
          (Ghost.reveal 'payload_bytes) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
        SZ.v result.local_write_written <=
          SZ.v result.local_write_resp.ST.network_out_len)

noextract
let completed_drive_input (pending:B.bytes) (result:completed_drive) : prop =
  BS.reads_authorized W.record_prefix_incomplete pending
    (Ghost.reveal result.completed_drive_read_chunks) /\
  BS.drive_input_matches result_input
    (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks))
    result.completed_drive_outcome

noextract
let completed_drive_received_input (before:CS.connection_state) (result:completed_drive) : prop =
  ST.server_connection_control_not_failed before ==>
    (exists pending.
      Seq.equal (Ghost.reveal result.completed_drive_read_start)
        (B.append before.CS.cs_wire_log.CL.raw_received pending) /\
      completed_drive_input pending result)

noextract
let completed_drive_correct
  (st0 st1:CS.connection_state)
  (old_network_out network_out old_app_out app_out:B.bytes)
  (result:completed_drive)
  : prop =
  List.length (Ghost.reveal result.completed_drive_read_chunks) +
    SZ.v (BS.drive_fuel_left result.completed_drive_outcome) ==
      SZ.v (Ghost.reveal result.completed_drive_read_fuel) /\
  (BS.DriveExhausted? result.completed_drive_outcome \/
    0 < SZ.v (BS.drive_fuel_left result.completed_drive_outcome)) /\
  completed_drive_received_input st0 result /\
  (match result.completed_drive_outcome with
  | BS.DriveExhausted ->
    st1 == st0 /\
    Seq.equal network_out old_network_out /\
    Seq.equal app_out old_app_out
  | BS.DriveYield network consumed _ _ ->
    let buffer_resp =
      network.buffered_network_read.network_read_buffer_resp in
    SN.decoded_input_result st0 st1 buffer_resp (result_input network) /\
    not (W.record_prefix_incomplete (result_input network)) /\
    not (DW.protected_input_rejected st0.CS.cs_model.CS.model_record.CS.record_read
      (result_input network)) /\
    ST.server_network_bytes_end_to_end_correct
      st0
      st1
      buffer_resp
      (Ghost.reveal network.buffered_network_read.network_read_prefix)
      network_out
      app_out /\
    ST.server_network_consumed_input_projection
      st0
      st1
      buffer_resp
      (Ghost.reveal network.buffered_network_read.network_read_prefix)
      network_out
      app_out /\
    buffer_resp.ST.response.ST.status == ST.StepOk /\
    consumed == buffer_resp.ST.consumed_len
  | BS.DriveReject network error _ ->
    let buffer_resp =
      network.buffered_network_read.network_read_buffer_resp in
    SN.decoded_input_result st0 st1 buffer_resp (result_input network) /\
    not (W.record_prefix_incomplete (result_input network)) /\
    (DW.protected_input_rejected st0.CS.cs_model.CS.model_record.CS.record_read
      (result_input network) ==> error == ST.DecodeError) /\
    ST.server_network_bytes_end_to_end_correct
      st0
      st1
      buffer_resp
      (Ghost.reveal network.buffered_network_read.network_read_prefix)
      network_out
      app_out /\
    ST.server_network_consumed_input_projection
      st0
      st1
      buffer_resp
      (Ghost.reveal network.buffered_network_read.network_read_prefix)
      network_out
      app_out /\
    buffer_resp.ST.response.ST.status == error /\
    error <> ST.NeedMoreInput /\
    error <> ST.StepOk
  | BS.DriveProgress _ _ _
  | BS.DriveBufferFull _ _ ->
    False)

inline_for_extraction
fn drive_traced
  (#read_log:GR.ref (list B.bytes))
  (d:DS.buffered_driver)
  (network_out:array U8.t) (network_out_capacity:SZ.t)
  (app_out:array U8.t) (app_out_capacity:SZ.t)
  (buffered_len fuel:SZ.t)
  requires
    GR.pts_to read_log 'read_history **
    received_indexed d 'st0 'certificate_chain 'credential_identity 'buffered buffered_len 'received **
    pts_to network_out 'old_network_out ** pts_to app_out 'old_app_out **
    pure (B.length 'old_network_out == SZ.v network_out_capacity /\
      B.length 'old_app_out == SZ.v app_out_capacity /\
      TLS13.Impl.Messages.max_record_fragment_len <= SZ.v app_out_capacity)
  returns result:completed_drive
  ensures exists* (chunks:list B.bytes) st1 buffered_after network_out_bytes app_out_bytes.
    GR.pts_to read_log (List.append 'read_history chunks) **
    received_indexed d st1 'certificate_chain 'credential_identity buffered_after
      result.completed_drive_pending_len (BS.received_after 'received chunks) **
    pts_to network_out network_out_bytes ** pts_to app_out app_out_bytes **
    pure (
      Ghost.reveal result.completed_drive_read_start == 'received /\
      Ghost.reveal result.completed_drive_read_chunks == chunks /\
      Ghost.reveal result.completed_drive_read_fuel == fuel /\
      completed_drive_input 'buffered result /\
      List.length chunks + SZ.v (BS.drive_fuel_left result.completed_drive_outcome) == SZ.v fuel /\
      B.length buffered_after == SZ.v result.completed_drive_pending_len /\
      B.length network_out_bytes == SZ.v network_out_capacity /\
      B.length app_out_bytes == SZ.v app_out_capacity /\
      st1.CS.cs_model.CS.model_config == 'st0.CS.cs_model.CS.model_config /\
      st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
        'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
      Sig.same 'st0 st1 /\ ST.server_end_to_end_invariant st1 /\
      completed_drive_correct 'st0 st1 'old_network_out network_out_bytes 'old_app_out app_out_bytes result)

inline_for_extraction
fn drive
  (d:DS.buffered_driver)
  (network_out:array U8.t)
  (network_out_capacity:SZ.t)
  (app_out:array U8.t)
  (app_out_capacity:SZ.t)
  (buffered_len:SZ.t)
  (fuel:SZ.t)
  requires
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      buffered_len **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'old_network_out == SZ.v network_out_capacity /\
      B.length 'old_app_out == SZ.v app_out_capacity /\
      TLS13.Impl.Messages.max_record_fragment_len <= SZ.v app_out_capacity)
  returns result:completed_drive
  ensures
    exists* st1 buffered_after network_out_bytes app_out_bytes.
      DS.buffered_driver_exactly
        d
        st1
        'certificate_chain
        'credential_identity
        buffered_after
        result.completed_drive_pending_len **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        Ghost.reveal result.completed_drive_read_fuel == fuel /\
        List.length (Ghost.reveal result.completed_drive_read_chunks) +
          SZ.v (BS.drive_fuel_left result.completed_drive_outcome) == SZ.v fuel /\
        B.length buffered_after == SZ.v result.completed_drive_pending_len /\
        B.length network_out_bytes == SZ.v network_out_capacity /\
        B.length app_out_bytes == SZ.v app_out_capacity /\
        st1.CS.cs_model.CS.model_config ==
          'st0.CS.cs_model.CS.model_config /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
        Sig.same 'st0 st1 /\
        ST.server_end_to_end_invariant st1 /\
        completed_drive_correct
          'st0
          st1
          'old_network_out
          network_out_bytes
          'old_app_out
          app_out_bytes
          result)
