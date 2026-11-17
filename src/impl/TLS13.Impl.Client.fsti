module TLS13.Impl.Client

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CR = TLS13.Impl.ConnectionState.Repr
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CT = TLS13.Impl.Client.Types
module L = TLS13.Impl.Messages
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module R = TLS13.Record.Spec
module Seq = FStar.Seq
module X = TLS13.X509.Spec
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module WS = TLS13.Wire.Spec
module HLocal = TLS13.Impl.Handle.Local
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference

type client = CR.connection_state

let connection_exactly (c:client) (st:CS.connection_state) : slprop =
  CR.connection_exactly c st

let connection_released (c:client) (st:CS.connection_state) : slprop =
  CR.connection_released c st

let protected_drain_ready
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

let protected_head_ready
  (st:CS.connection_state) (msg:M.handshake_msg) (consumed:nat) : prop =
  CS.protected_handshake_buffer_empty st.CS.cs_model /\
  (match msg with
   | M.EncryptedExtensions _ ->
     st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
     st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
     st.CS.cs_model.CS.model_handshake.CS.hs_encrypted_extensions == None /\
     Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_server_handshake_traffic /\
     FStar.UInt64.fits (st.CS.cs_model.CS.model_record.CS.record_read.R.seq + 1) /\
     B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript + consumed <= Bounds.max_transcript_len /\
     CS.legal_event st.CS.cs_model (CS.ConnNetworkEvent {
       TLS13.ConnectionLog.message_direction = TLS13.ConnectionLog.Received;
       TLS13.ConnectionLog.message_value = M.TlsHandshake msg;
     })
   | M.Certificate _ | M.CertificateVerify _ -> protected_drain_ready st msg consumed
   | _ -> False)

let head_step (fragment:B.bytes) (msg:M.handshake_msg) (consumed:nat)
  : CS.protected_handshake_step =
  {
    CS.protected_handshake_message = msg;
    CS.protected_handshake_fragment = fragment;
    CS.protected_handshake_offset = 0;
    CS.protected_handshake_consumed = consumed;
    CS.protected_handshake_head = true;
    CS.protected_handshake_buffering = false;
  }

let protected_buffer_ready (st:CS.connection_state) (fragment:B.bytes) : prop =
  let buffer = st.CS.cs_model.CS.model_handshake.CS.hs_buffers in
  let length = B.length buffer.CS.hb_encrypted_server_handshake_bytes in
  let offset = buffer.CS.hb_encrypted_server_handshake_parsed in
  st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  FStar.UInt64.fits (st.CS.cs_model.CS.model_record.CS.record_read.R.seq + 1) /\
  (match st.CS.cs_model.CS.model_control with
   | CS.ControlHandshaking stage -> CS.protected_handshake_buffering_stage stage
   | _ -> False) /\
  0 < B.length fragment /\ B.length fragment <= Bounds.max_handshake_flight_len /\
  (if offset >= length then TLS13.Impl.Parser.handshake_prefix_rejected fragment
   else length - offset + B.length fragment <= Bounds.max_handshake_flight_len)

let buffer_step (fragment:B.bytes) : CS.protected_handshake_step =
  {
    CS.protected_handshake_message = M.HelloRetryRequest;
    CS.protected_handshake_fragment = fragment;
    CS.protected_handshake_offset = 0;
    CS.protected_handshake_consumed = 0;
    CS.protected_handshake_head = true;
    CS.protected_handshake_buffering = true;
  }

let coalesced_protected_response
  (st0 st1:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network network old_app app:B.bytes)
  (count:nat) (step:CS.protected_handshake_step) : prop =
  SZ.v response.CT.consumed_len == count /\
  response.CT.response.CT.status == CT.StepOk /\
  Seq.equal network old_network /\ Seq.equal app old_app /\
  CT.protected_handshake_step_correct st0 st1 response.CT.response step
    (CT.network_consumed_prefix input response.CT.consumed_len) network app

let coalesced_execution
  (st0 st1:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network network old_app app:B.bytes) : prop =
  let direct = CT.network_bytes_end_to_end_correct
    st0 st1 response input old_network network old_app app in
  match TLS13.Impl.Parser.DecoderWF.buffered_plaintext
    st0.CS.cs_model.CS.model_record.CS.record_read input with
  | Some (count, true, pt) ->
    if pt.M.content_type = TLS13.Types.Handshake &&
       None? (WS.parse_tls_message pt.M.content_type pt.M.fragment) then
      let handled = coalesced_protected_response
        st0 st1 response input old_network network old_app app count in
      let buffered =
        (protected_buffer_ready st0 pt.M.fragment ==>
          handled (buffer_step pt.M.fragment)) /\
        (~(protected_buffer_ready st0 pt.M.fragment) ==> direct) in
      (match WS.parse_handshake pt.M.fragment with
       | Some (msg, consumed) ->
         (protected_head_ready st0 msg consumed ==>
           handled (head_step pt.M.fragment msg consumed)) /\
         (~(protected_head_ready st0 msg consumed) ==> buffered)
       | None -> buffered)
    else direct
  | _ -> direct

let pending_step (st:CS.connection_state) (msg:M.handshake_msg) (consumed:nat)
  : CS.protected_handshake_step =
  let buffer = st.CS.cs_model.CS.model_handshake.CS.hs_buffers in
  {
    CS.protected_handshake_message = msg;
    CS.protected_handshake_fragment = buffer.CS.hb_encrypted_server_handshake_bytes;
    CS.protected_handshake_offset = buffer.CS.hb_encrypted_server_handshake_parsed;
    CS.protected_handshake_consumed = consumed;
    CS.protected_handshake_head = false;
    CS.protected_handshake_buffering = false;
  }

let local_action_enabled (st:CS.connection_state) (network_len certificate_len:nat)
  (kind:CT.local_event_kind) : prop =
  let model = st.CS.cs_model in
  let hs = model.CS.model_handshake in
  let keys = hs.CS.hs_keys in
  let client = model.CS.model_config.CS.config_role == CS.ClientEndpoint in
  match kind with
  | CT.LocalStartHandshake ->
    client /\ model.CS.model_control == CS.ControlNew /\ hs.CS.hs_start == None
  | CT.LocalSendClientHello ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsStarted /\
    Some? hs.CS.hs_start /\ hs.CS.hs_client_hello == None /\
    B.length hs.CS.hs_transcript <= Bounds.max_transcript_len - Bounds.max_client_hello_len /\
    1766 <= network_len
  | CT.LocalDeriveSharedSecret ->
    model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
    not (Some? keys.CS.ks_handshake_secret)
  | CT.LocalInstallClientHandshakeTrafficKeys ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
    Some? keys.CS.ks_handshake_secret /\ not (Some? keys.CS.ks_client_handshake_traffic)
  | CT.LocalInstallServerHandshakeTrafficKeys ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
    Some? keys.CS.ks_handshake_secret /\ Some? keys.CS.ks_client_handshake_traffic /\
    not (Some? keys.CS.ks_server_handshake_traffic)
  | CT.LocalValidateCertificate ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsCertificateReceived /\
    hs.CS.hs_validated_peer == None /\ Some? hs.CS.hs_certificate /\
    Some? hs.CS.hs_buffers.CS.hb_certificate_leaf_der /\ certificate_len <= Bounds.max_public_key_len
  | CT.LocalVerifyCertificateSignature ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
    Some? hs.CS.hs_validated_peer /\ Some? hs.CS.hs_certificate_verify /\
    Some? hs.CS.hs_buffers.CS.hb_certificate_verify_input /\
    hs.CS.hs_certificate_verify_verified == false
  | CT.LocalVerifyFinished ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsServerFinishedReceived /\
    Some? hs.CS.hs_server_finished /\ Some? keys.CS.ks_server_handshake_traffic /\
    hs.CS.hs_server_finished_verified == false /\
    B.length hs.CS.hs_transcript + 36 <= Bounds.max_transcript_len
  | CT.LocalInstallClientApplicationTrafficKeys ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
    Some? keys.CS.ks_master_secret /\ not (Some? keys.CS.ks_client_application_traffic)
  | CT.LocalInstallServerApplicationTrafficKeys ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
    Some? keys.CS.ks_master_secret /\ Some? keys.CS.ks_client_application_traffic /\
    not (Some? keys.CS.ks_server_application_traffic)
  | CT.LocalSendClientFinished ->
    client /\ model.CS.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
    CS.protected_handshake_buffer_empty model /\ hs.CS.hs_client_finished == None /\
    Some? keys.CS.ks_client_handshake_traffic /\ Some? keys.CS.ks_client_application_traffic /\
    Some? keys.CS.ks_server_application_traffic /\
    Some? model.CS.model_record.CS.record_write.R.key /\
    Some? model.CS.model_record.CS.record_write.R.static_iv /\
    FStar.UInt64.fits (model.CS.model_record.CS.record_write.R.seq + 1) /\
    B.length hs.CS.hs_transcript + 36 <= Bounds.max_transcript_len /\ 58 <= network_len
  | CT.LocalSendKeyUpdate ->
    client /\ model.CS.model_control == CS.ControlApplicationData /\
    model.CS.model_application.CS.app_key_update_response_pending /\
    Some? keys.CS.ks_client_application_traffic /\
    FStar.UInt64.fits (model.CS.model_record.CS.record_write.R.seq + 1) /\ 27 <= network_len
  | _ -> False

let next_local_action_exact (st:CS.connection_state) (network_len certificate_len:nat)
  (action:CT.next_local_action) : prop =
  (action.CT.next_local_ready <==>
    local_action_enabled st network_len certificate_len action.CT.next_local_kind) /\
  (forall kind. local_action_enabled st network_len certificate_len kind ==>
    action.CT.next_local_ready /\ action.CT.next_local_kind == kind) /\
  (not action.CT.next_local_ready ==> action.CT.next_local_kind == CT.LocalFail) /\
  action.CT.next_local_payload ==
    (if action.CT.next_local_ready && CT.LocalValidateCertificate? action.CT.next_local_kind
     then CT.LocalPayloadCertificatePublicKey else CT.LocalPayloadNone)

noextract
let next_local_action_internal_input_ready
  (st:CS.connection_state)
  (action:CT.next_local_action)
  : prop =
  action.CT.next_local_ready ==> (
  match action.CT.next_local_kind with
  | CT.LocalValidateCertificate
  | CT.LocalVerifyCertificateSignature ->
    True
  | _ ->
    CT.local_input_wf st action.CT.next_local_kind B.empty)

noextract
let next_local_action_sound
  (st:CS.connection_state)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (action:CT.next_local_action)
  : prop =
  if action.CT.next_local_ready then
    next_local_action_internal_input_ready st action /\
    (match action.CT.next_local_kind with
    | CT.LocalStartHandshake ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control == CS.ControlNew /\
      st.CS.cs_model.CS.model_handshake.CS.hs_start == None
    | CT.LocalSendClientHello ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsStarted /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_start /\
      st.CS.cs_model.CS.model_handshake.CS.hs_client_hello == None /\
      B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript
        <= Bounds.max_transcript_len - Bounds.max_client_hello_len /\
      1766 <= SZ.v network_out_len
    | CT.LocalDeriveSharedSecret ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerHelloReceived /\
      not (Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret)
    | CT.LocalInstallClientHandshakeTrafficKeys ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerHelloReceived /\
      Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret /\
      not (Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_handshake_traffic)
    | CT.LocalInstallServerHandshakeTrafficKeys ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerHelloReceived /\
      Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret /\
      not (Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_server_handshake_traffic)
    | CT.LocalValidateCertificate ->
      action.CT.next_local_payload == CT.LocalPayloadCertificatePublicKey /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsCertificateReceived /\
      st.CS.cs_model.CS.model_handshake.CS.hs_validated_peer == None /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_certificate /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der /\
      SZ.v certificate_public_key_len <= Bounds.max_public_key_len
    | CT.LocalVerifyCertificateSignature ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_validated_peer /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify /\
      Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input /\
      st.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify_verified == false
    | CT.LocalVerifyFinished ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerFinishedReceived /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_server_finished /\
      Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_server_handshake_traffic /\
      st.CS.cs_model.CS.model_handshake.CS.hs_server_finished_verified == false /\
      B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript + 36 <=
        Bounds.max_transcript_len
    | CT.LocalInstallClientApplicationTrafficKeys ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerFinishedVerified /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret /\
      not (Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_application_traffic)
    | CT.LocalInstallServerApplicationTrafficKeys ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerFinishedVerified /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret /\
      not (Some?
        st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_server_application_traffic)
    | CT.LocalSendClientFinished ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerFinishedVerified /\
      st.CS.cs_model.CS.model_handshake.CS.hs_client_finished == None /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_handshake_traffic /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_application_traffic /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_server_application_traffic /\
      FStar.UInt64.fits
        (st.CS.cs_model.CS.model_record.CS.record_write.R.seq + 1) /\
      B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript + 36
        <= Bounds.max_transcript_len /\
      58 <= SZ.v network_out_len
    | CT.LocalSendKeyUpdate ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control == CS.ControlApplicationData /\
      st.CS.cs_model.CS.model_application.CS.app_key_update_response_pending /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_application_traffic /\
      FStar.UInt64.fits
        (st.CS.cs_model.CS.model_record.CS.record_write.R.seq + 1) /\
      27 <= SZ.v network_out_len
    (* Spontaneous initiation: no pending-response obligation is required. *)
    | CT.LocalSendKeyUpdateRequested ->
      action.CT.next_local_payload == CT.LocalPayloadNone /\
      st.CS.cs_model.CS.model_control == CS.ControlApplicationData /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_application_traffic /\
      FStar.UInt64.fits
        (st.CS.cs_model.CS.model_record.CS.record_write.R.seq + 1) /\
      27 <= SZ.v network_out_len
    | _ ->
      False)
  else
    action.CT.next_local_kind == CT.LocalFail /\
    action.CT.next_local_payload == CT.LocalPayloadNone

noextract
let client_state_ref (c:client) : CR.state_ref =
  CR.connection_state_ref c

fn new_client_default ()
  returns c:client
  ensures CR.connection_exactly c CR.default_initial_state **
          pure (CT.client_state_correct CR.default_initial_state /\
                CT.client_end_to_end_invariant CR.default_initial_state /\
                TLS13.Spec.StateMachine.Replay.connection_state_raw_to_message_replay_consistent
                  CR.default_initial_state /\
                TLS13.Spec.StateMachine.Replay.connection_state_sent_seal_replay_consistent
                  CR.default_initial_state /\
                TLS13.Spec.StateMachine.Replay.connection_state_sent_seal_key_schedule_replay_consistent
                  CR.default_initial_state /\
                TLS13.Spec.StateMachine.Replay.connection_state_received_decode_replay_consistent
                  CR.default_initial_state /\
                TLS13.Spec.StateMachine.Replay.connection_state_received_decode_key_schedule_replay_consistent
                  CR.default_initial_state /\
                TLS13.Spec.StateMachine.Replay.connection_state_protected_raw_segmented_replay_consistent
                  CR.default_initial_state)

fn new_client
  (server_name:array U8.t)
  (server_name_len:SZ.t)
  (trust_anchors:array U8.t)
  (trust_anchors_len:SZ.t)
  (validation_time_seconds:SZ.t)
  requires pts_to server_name 'server_name_bytes **
           pts_to trust_anchors 'trust_anchors_bytes **
           pure (B.length 'server_name_bytes == SZ.v server_name_len /\
                 B.length 'trust_anchors_bytes == SZ.v trust_anchors_len /\
                 SZ.v server_name_len <= Bounds.max_hostname_len /\
                 SZ.v trust_anchors_len <= Bounds.max_trust_anchors_len)
  returns c:client
  ensures pts_to server_name 'server_name_bytes **
          pts_to trust_anchors 'trust_anchors_bytes **
          CR.connection_exactly
            c
            (CR.configured_initial_state
              (Ghost.reveal 'server_name_bytes)
              (Ghost.reveal 'trust_anchors_bytes)
              validation_time_seconds) **
          pure (CT.client_state_correct
            (CR.configured_initial_state
              (Ghost.reveal 'server_name_bytes)
              (Ghost.reveal 'trust_anchors_bytes)
              validation_time_seconds) /\
                CT.client_end_to_end_invariant
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds) /\
                TLS13.Spec.StateMachine.Replay.connection_state_raw_to_message_replay_consistent
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds) /\
                TLS13.Spec.StateMachine.Replay.connection_state_sent_seal_replay_consistent
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds) /\
                TLS13.Spec.StateMachine.Replay.connection_state_sent_seal_key_schedule_replay_consistent
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds) /\
                TLS13.Spec.StateMachine.Replay.connection_state_received_decode_replay_consistent
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds) /\
                TLS13.Spec.StateMachine.Replay.connection_state_received_decode_key_schedule_replay_consistent
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds) /\
                TLS13.Spec.StateMachine.Replay.connection_state_protected_raw_segmented_replay_consistent
                  (CR.configured_initial_state
                    (Ghost.reveal 'server_name_bytes)
                    (Ghost.reveal 'trust_anchors_bytes)
                    validation_time_seconds))

fn control_snapshot
  (c:client)
  requires CR.connection_exactly c 'st0
  returns snapshot:CR.control_snapshot
  ensures CR.connection_exactly c 'st0 **
          pure (CR.control_snapshot_matches snapshot 'st0)

(** Does the client still hold undrained protected-handshake plaintext?

    [true] means the pending buffer is empty, so no internal step is enabled.
    The driver uses this to distinguish "the handshake reached
    [ControlApplicationData]" from "the handshake is finished": reaching
    application data with plaintext still buffered leaves internal work to do. *)
fn protected_handshake_buffer_empty
  (c:client)
  requires CR.connection_exactly c 'st0
  returns empty:bool
  ensures CR.connection_exactly c 'st0 **
          pure (empty <==>
            CS.protected_handshake_buffer_empty 'st0.CS.cs_model)

fn next_local_action
  (c:client)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  requires CR.connection_exactly c 'st0
  returns action:CT.next_local_action
  ensures CR.connection_exactly c 'st0 **
          pure (next_local_action_sound
            'st0
            network_out_len
            certificate_public_key_len
            server_finished_payload_len
            action /\
            next_local_action_exact 'st0 (SZ.v network_out_len)
              (SZ.v certificate_public_key_len) action)

fn copy_certificate_leaf_der
  (c:client)
  (out:array U8.t)
  (out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_handshake_flight_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          CR.connection_exactly c 'st0 **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der with
                | Some leaf ->
                  SZ.v copied_len == B.length leaf /\
                  Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) leaf
                | None -> False))

fn copy_certificate_chain
  (c:client)
  (chain_out:array U8.t)
  (chain_out_len:SZ.t)
  (offsets_out:array SZ.t)
  (offsets_out_len:SZ.t)
  (lens_out:array SZ.t)
  (lens_out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to chain_out 'old_chain_out **
           pts_to offsets_out 'old_offsets_out **
           pts_to lens_out 'old_lens_out **
           pure (B.length 'old_chain_out == SZ.v chain_out_len /\
                Seq.length 'old_offsets_out == SZ.v offsets_out_len /\
                Seq.length 'old_lens_out == SZ.v lens_out_len /\
                SZ.v chain_out_len == L.max_certificate_chain_bytes /\
                SZ.v offsets_out_len == L.max_certificate_chain_entries /\
                SZ.v lens_out_len == L.max_certificate_chain_entries /\
                Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate)
  returns snapshot:CR.certificate_chain_snapshot
  ensures exists* chain_bytes offsets lens.
          CR.connection_exactly c 'st0 **
          pts_to chain_out chain_bytes **
          pts_to offsets_out offsets **
          pts_to lens_out lens **
          pure (B.length chain_bytes == SZ.v chain_out_len /\
                Seq.length offsets == SZ.v offsets_out_len /\
                Seq.length lens == SZ.v lens_out_len /\
                SZ.v snapshot.CR.certificate_chain_bytes_len <=
                 B.length chain_bytes /\
                SZ.v snapshot.CR.certificate_chain_cert_count <=
                 Seq.length offsets /\
                SZ.v snapshot.CR.certificate_chain_cert_count <=
                 Seq.length lens /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate with
                | Some cert ->
                  L.certificate_chain_matches
                    chain_bytes
                    (SZ.v snapshot.CR.certificate_chain_bytes_len)
                    offsets
                    lens
                    (SZ.v snapshot.CR.certificate_chain_cert_count)
                    (Sem.certificate_entries cert)
                | None -> False))

fn can_verify_certificate_signature
  (c:client)
  requires CR.connection_exactly c 'st0
  returns ok:bool
  ensures CR.connection_exactly c 'st0 **
          pure (ok ==>
            'st0.CS.cs_model.CS.model_control ==
              CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
            'st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
            Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer /\
            Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify /\
            Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input)

fn copy_validated_peer_public_key
  (c:client)
  (out:array U8.t)
  (out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_public_key_len <= SZ.v out_len /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          CR.connection_exactly c 'st0 **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer with
                | Some peer ->
                  SZ.v copied_len == B.length peer.X.leaf_public_key /\
                  Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) peer.X.leaf_public_key
                | None -> False))

fn copy_certificate_verify_input
  (c:client)
  (out:array U8.t)
  (out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          CR.connection_exactly c 'st0 **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input with
                | Some input ->
                  SZ.v copied_len == B.length input /\
                  Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) input
                | None -> False))

fn copy_certificate_verify_signature
  (c:client)
  (out:array U8.t)
  (out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 L.max_signature_len <= SZ.v out_len /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify)
  returns snapshot:CR.certificate_verify_signature_snapshot
  ensures exists* out_bytes.
          CR.connection_exactly c 'st0 **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v snapshot.CR.cv_signature_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify with
                | Some cv ->
                  L.signature_scheme_matches snapshot.CR.cv_signature_scheme (Sem.certificateVerify_scheme cv) /\
                  SZ.v snapshot.CR.cv_signature_len == B.length (Sem.certificateVerify_signature_bytes cv) /\
                  Seq.equal
                    (Seq.slice out_bytes 0 (SZ.v snapshot.CR.cv_signature_len))
                    (Sem.certificateVerify_signature_bytes cv)
                | None -> False))

fn process_coalesced_network_bytes
  (c:client)
  (raw:array U8.t)
  (raw_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to raw 'raw_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'raw_bytes == SZ.v raw_len /\
                B.length 'old_network_out == SZ.v network_out_len /\
                B.length 'old_app_out == SZ.v app_out_len /\
                L.max_record_fragment_len <= SZ.v app_out_len /\
                CT.client_end_to_end_invariant 'st0)
  returns buffer_resp: CT.client_buffer_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          CR.connection_exactly c st1 **
          pts_to raw 'raw_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                coalesced_execution 'st0 st1 buffer_resp 'raw_bytes
                  'old_network_out network_out_bytes 'old_app_out app_out_bytes /\
                CT.coalesced_network_bytes_end_to_end_correct
                 'st0
                 st1
                 buffer_resp
                 (Ghost.reveal 'raw_bytes)
                 'old_network_out
                 network_out_bytes
                 'old_app_out
                 app_out_bytes /\
                CT.client_end_to_end_invariant st1 /\
                (buffer_resp.CT.response.CT.status == CT.NeedMoreInput <==>
                 WS.record_prefix_incomplete (Ghost.reveal 'raw_bytes)) /\
                (buffer_resp.CT.response.CT.status == CT.NeedMoreInput ==>
                buffer_resp.CT.consumed_len == 0sz /\
                WS.record_prefix_incomplete (Ghost.reveal 'raw_bytes) /\
                WS.parse_record_wire (Ghost.reveal 'raw_bytes) == None /\
                CT.response_stuttered
                  'st0
                  st1
                  buffer_resp.CT.response
                  'old_network_out
                  network_out_bytes
                  'old_app_out
                  app_out_bytes) /\
                (buffer_resp.CT.response.CT.status == CT.StepOk ==>
                0 < SZ.v buffer_resp.CT.consumed_len) /\
                (buffer_resp.CT.response.CT.status == CT.DecodeError ==>
                buffer_resp.CT.consumed_len == 0sz) /\
                (buffer_resp.CT.response.CT.status == CT.IllegalTransition ==>
                buffer_resp.CT.consumed_len == 0sz) /\
                (SZ.v buffer_resp.CT.response.CT.app_out_len > 0 ==>
                buffer_resp.CT.response.CT.status == CT.StepOk /\
                buffer_resp.CT.response.CT.network_out_len == 0sz) /\
                (buffer_resp.CT.response.CT.status == CT.OutputBufferTooSmall ==>
                False))

let pending_prefix (st:CS.connection_state) : GTot (option (M.handshake_msg & nat)) =
  let buffer = st.CS.cs_model.CS.model_handshake.CS.hs_buffers in
  let input = buffer.CS.hb_encrypted_server_handshake_bytes in
  let offset = buffer.CS.hb_encrypted_server_handshake_parsed in
  if offset < B.length input && B.length input - offset <= 16640 then
    WS.parse_handshake (Seq.slice input offset (B.length input))
  else None

let pending_dispatch_ready (st:CS.connection_state) : prop =
  match pending_prefix st with
  | Some (msg, consumed) -> protected_drain_ready st msg consumed
  | None -> False

let pending_input_result
  (st after:CS.connection_state) (result:option CT.client_response) : prop =
  let buffer = st.CS.cs_model.CS.model_handshake.CS.hs_buffers in
  let offset = buffer.CS.hb_encrypted_server_handshake_parsed in
  let length = B.length buffer.CS.hb_encrypted_server_handshake_bytes in
  match result with
  | None -> offset >= length
  | Some response ->
    offset < length /\
    (response.CT.status == CT.NeedMoreInput <==> pending_prefix st == None) /\
    (response.CT.status == CT.StepOk <==> pending_dispatch_ready st) /\
    (response.CT.status == CT.StepOk ==>
      (match pending_prefix st with
       | Some (msg, consumed) ->
         CT.protected_handshake_step_correct st after response
           (pending_step st msg consumed) B.empty B.empty B.empty
       | None -> False)) /\
    (response.CT.status == CT.NeedMoreInput \/
     response.CT.status == CT.IllegalTransition \/ response.CT.status == CT.StepOk)

fn process_pending_protected_handshake
  (c:client)
  (empty:array U8.t)
  requires CR.connection_exactly c 'st0 **
           pts_to empty 'empty_bytes **
           pure (Seq.equal (Ghost.reveal 'empty_bytes) B.empty /\
                CT.client_end_to_end_invariant 'st0)
  returns result:option CT.client_response
  ensures exists* st1.
          CR.connection_exactly c st1 **
          pts_to empty 'empty_bytes **
          pure (
            CT.pending_protected_handshake_result_correct
              'st0 st1 result /\
            pending_input_result 'st0 st1 result /\
            CT.client_end_to_end_invariant st1)

fn process_local_event_traced
  (#log:GR.ref RT.trace)
  (c:client)
  (kind:CT.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           GR.pts_to log 'history **
           pts_to payload 'payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'payload_bytes == SZ.v payload_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 CT.local_input_wf 'st0 kind (Ghost.reveal 'payload_bytes))
  returns resp: CT.client_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          CR.connection_exactly c st1 **
          HLocal.traced_local_event log 'history 'st0 st1 kind resp **
          pure (HLocal.local_execution_result 'st0 st1 kind resp (SZ.v network_out_len)) **
          pts_to payload 'payload_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                CT.local_event_end_to_end_correct 'st0 st1 resp kind
                  (Ghost.reveal 'payload_bytes) network_out_bytes app_out_bytes /\
                (resp.CT.status == CT.StepOk \/
                 resp.CT.status == CT.IllegalTransition \/
                 resp.CT.status == CT.ConnectionFailed))

fn process_local_event
  (c:client)
  (kind:CT.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires CR.connection_exactly c 'st0 **
           pts_to payload 'payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'payload_bytes == SZ.v payload_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 CT.local_input_wf
                   'st0
                   kind
                   (Ghost.reveal 'payload_bytes))
  returns resp: CT.client_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          CR.connection_exactly c st1 **
          pts_to payload 'payload_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                CT.local_event_end_to_end_correct
                  'st0
                  st1
                  resp
                  kind
                  (Ghost.reveal 'payload_bytes)
                  network_out_bytes
                  app_out_bytes /\
                (resp.CT.status == CT.StepOk \/
                 resp.CT.status == CT.IllegalTransition \/
                 resp.CT.status == CT.ConnectionFailed))

fn free_client
  (c:client)
  requires connection_exactly c 'st0
  ensures connection_released c 'st0
