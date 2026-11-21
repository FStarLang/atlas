module TLS13.Impl.Handle.Handshake

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CR = TLS13.Impl.ConnectionState.Repr
module CT = TLS13.Impl.Client.Types
module L = TLS13.Impl.Messages
module M = TLS13.Messages
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module WS = TLS13.Wire.Spec
module CM = TLS13.Impl.ConnectionState.Model
module Bounds = TLS13.Impl.ConnectionState.Bounds
module DW = TLS13.Impl.Parser.DecoderWF
module Sem = TLS13.Wire.Semantics
module R = TLS13.Record.Spec
module CQ = TLS13.Impl.ConnectionState.Queries

let protected_receive_ready
  (st:CS.connection_state) (msg:M.handshake_msg) (consumed:nat) : prop =
  let model = st.CS.cs_model in
  let hs = model.CS.model_handshake in
  model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  FStar.UInt64.fits (model.CS.model_record.CS.record_read.R.seq + 1) /\
  CS.legal_event model (CS.ConnNetworkEvent {
    TLS13.ConnectionLog.message_direction = TLS13.ConnectionLog.Received;
    TLS13.ConnectionLog.message_value = M.TlsHandshake msg;
  }) /\
  (match msg with
   | M.EncryptedExtensions _ ->
     model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
     hs.CS.hs_encrypted_extensions == None /\
     Some? hs.CS.hs_keys.CS.ks_server_handshake_traffic /\
     B.length hs.CS.hs_transcript + consumed <= Bounds.max_transcript_len
   | M.Certificate cert ->
     model.CS.model_control == CS.ControlHandshaking CS.HsEncryptedExtensionsReceived /\
     hs.CS.hs_certificate == None /\
     hs.CS.hs_buffers.CS.hb_certificate_leaf_der == None /\
     Sem.certificate_entries cert <> [] /\
     B.length hs.CS.hs_transcript + consumed <= Bounds.max_transcript_len
   | M.CertificateVerify _ ->
     model.CS.model_control == CS.ControlHandshaking CS.HsCertificateValidated /\
     hs.CS.hs_certificate_verify == None /\
     hs.CS.hs_buffers.CS.hb_certificate_verify_input == None /\
     Some? hs.CS.hs_validated_peer /\
     B.length hs.CS.hs_transcript + consumed <= Bounds.max_transcript_len
   | M.Finished _ ->
     model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified /\
     hs.CS.hs_server_finished == None /\
     Some? hs.CS.hs_keys.CS.ks_server_handshake_traffic /\
     Some? hs.CS.hs_keys.CS.ks_master_secret /\
     B.length hs.CS.hs_transcript + 36 <= Bounds.max_transcript_len
   | _ -> False)

let protected_receive_result
  (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes) : prop =
  let result (expected:CS.connection_state) =
    response.CT.network_out_len == 0sz /\ response.CT.app_out_len == 0sz /\
    (response.CT.status == CT.StepOk <==> protected_receive_ready before msg consumed) /\
    (if response.CT.status = CT.StepOk then after == expected
     else response.CT.status == CT.IllegalTransition /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error) in
  match msg with
  | M.EncryptedExtensions ee -> result (CM.received_encrypted_extensions_state before ee raw)
  | M.Certificate cert -> result (CM.received_certificate_state before cert raw)
  | M.CertificateVerify cv -> result (CM.received_certificate_verify_state before cv raw)
  | M.Finished fin -> result (CM.received_server_finished_state before fin raw)
  | _ -> True

let handshake_receive_result
  (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes) : prop =
  match msg with
  | M.HelloRetryRequest ->
    response.CT.network_out_len == 0sz /\ response.CT.app_out_len == 0sz /\
    (if before.cs_model.model_control = CS.ControlHandshaking CS.HsClientHelloSent &&
        before.cs_model.model_config.config_role = CS.ClientEndpoint then
       response.status == CT.ConnectionFailed /\
       after == CM.received_hello_retry_request_rejected_state before raw
     else response.status == CT.IllegalTransition /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  | M.ClientHello _ ->
    response.CT.network_out_len == 0sz /\ response.CT.app_out_len == 0sz /\
    response.status == CT.IllegalTransition /\ after == CM.local_fail_state before CM.tls_unexpected_message_error
  | M.ServerHello sh ->
    response.CT.network_out_len == 0sz /\ response.CT.app_out_len == 0sz /\
    (response.CT.status == CT.StepOk <==> CQ.server_hello_ready before consumed) /\
    (if response.CT.status = CT.StepOk then
       after == CM.received_server_hello_state before sh raw
     else response.CT.status == CT.IllegalTransition /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  | _ -> protected_receive_result before after response msg consumed raw

let handshake_fragment_result
  (before after:CS.connection_state) (response:CT.client_response)
  (content_type:U8.t) (fragment raw:B.bytes) : prop =
  match WS.parse_tls_message (DW.fragment_type content_type) fragment with
  | Some (M.TlsHandshake msg) ->
    handshake_receive_result before after response msg (B.length fragment) raw
  | _ -> True

fn handle_handshake_message
  (c:CR.connection_state)
  (content_type:U8.t)
  (l:L.tls_message)
  (raw:array U8.t)
  (raw_len:SZ.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           (exists* m.
             L.is_valid_tls_message l m **
             pure (CT.parsed_message_wire_success_for
               content_type
               (Ghost.reveal 'fragment_bytes)
               l
               m)) **
           pts_to raw 'raw_bytes **
           pts_to fragment 'fragment_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'raw_bytes == SZ.v raw_len /\
                 B.length 'fragment_bytes == SZ.v fragment_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 L.tls_message_is_handshake l /\
                 (exists ct msg.
                   L.content_type_matches content_type ct /\
                   WS.parse_tls_message ct (Ghost.reveal 'fragment_bytes) == Some msg) /\
                 CT.network_input_wf
                   'st0
                   content_type
                   (Ghost.reveal 'fragment_bytes)
                   (Ghost.reveal 'raw_bytes) /\
                 CT.parsed_message_wire_success
                   content_type
                   (Ghost.reveal 'fragment_bytes)
                   l)
  returns resp: CT.client_response
  ensures exists* st1.
          CR.connection_exactly c st1 **
          pts_to raw 'raw_bytes **
          pts_to fragment 'fragment_bytes **
          pts_to network_out 'old_network_out **
          pts_to app_out 'old_app_out **
          pure (B.length 'old_network_out == SZ.v network_out_len /\
               B.length 'old_app_out == SZ.v app_out_len /\
               handshake_fragment_result 'st0 st1 resp content_type 'fragment_bytes 'raw_bytes /\
               CT.legal_network_response
                 'st0
                 st1
                 resp
                 content_type
                 (Ghost.reveal 'fragment_bytes)
                 (Ghost.reveal 'raw_bytes)
                 'old_network_out
                 'old_app_out /\
               CT.some_legal_response
                 'st0
                 st1
                 resp
                 'old_network_out
                 'old_app_out /\
               (resp.CT.status == CT.NeedMoreInput ==> False) /\
               (resp.CT.status == CT.IllegalTransition ==>
                 CT.unexpected_message_response
                   'st0
                   st1
                   resp
                   'old_network_out
                   'old_app_out) /\
               (resp.CT.status == CT.OutputBufferTooSmall ==> False))
