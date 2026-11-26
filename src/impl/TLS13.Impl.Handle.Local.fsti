module TLS13.Impl.Handle.Local

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CR = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CLS = TLS13.Impl.ConnectionState.LocalSend
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module L = FStar.List.Tot
module X = TLS13.X509.Spec
module Bounds = TLS13.Impl.ConnectionState.Bounds

let validation_peer (before:CS.connection_state) : GTot (option X.peer_identity) =
  let cfg = before.CS.cs_model.CS.model_config in
  match before.CS.cs_model.CS.model_handshake.CS.hs_certificate with
  | None -> None
  | Some cert ->
    X.validate_chain cfg.CS.config_server_name cfg.CS.config_validation_time
      cfg.CS.config_trust_store (TLS13.Wire.Semantics.certificate_entries cert)

let validation_ready (before:CS.connection_state) : prop =
  let model = before.CS.cs_model in
  let hs = model.CS.model_handshake in
  model.CS.model_control == CS.ControlHandshaking CS.HsCertificateReceived /\
  model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  hs.CS.hs_validated_peer == None /\ Some? hs.CS.hs_certificate /\
  Some? hs.CS.hs_buffers.CS.hb_certificate_leaf_der /\
  (match validation_peer before with
   | None -> False
   | Some peer -> B.length peer.X.leaf_public_key <= Bounds.max_public_key_len)

let startup_response
  (before after:CS.connection_state)
  (resp:CT.client_response)
  (draws:RT.trace) : prop =
  resp.CT.network_out_len == 0sz /\ resp.CT.app_out_len == 0sz /\
  (if resp.CT.status == CT.StepOk then
    exists start.
      after == CM.started_handshake_state before start /\
      CM.can_start_handshake before start /\
      Some? start.CS.start_client_hybrid_private == TLS13.KEX.client_offers_hybrid /\
      (not TLS13.KEX.client_offers_hybrid ==> start.CS.start_client_hybrid_public == CS.start_hybrid_absent) /\
      draws == CLH.start_draws start /\
      CLH.successful_draws draws
  else
    resp.CT.status == CT.IllegalTransition /\
    after == CM.local_fail_state before CM.tls_unexpected_message_error /\
    CLH.failed_start_draws before draws)

let installation_ready (before:CS.connection_state) (epoch:CS.traffic_epoch) : prop =
  before.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  (match epoch with
   | CS.TrafficHandshake ->
     before.CS.cs_model.CS.model_control ==
       CS.ControlHandshaking CS.HsServerHelloReceived /\
     Some? before.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret
   | CS.TrafficApplication ->
     before.CS.cs_model.CS.model_control ==
       CS.ControlHandshaking CS.HsServerFinishedVerified /\
     Some? before.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret)

let installation_result
  (before after:CS.connection_state)
  (epoch:CS.traffic_epoch) (direction:CS.traffic_direction)
  (resp:CT.client_response) : prop =
  resp.CT.network_out_len == 0sz /\ resp.CT.app_out_len == 0sz /\
  (resp.CT.status == CT.StepOk <==> installation_ready before epoch) /\
  (if resp.CT.status == CT.StepOk then
     exists material.
       after == CM.installed_traffic_keys_state before {
         CS.install_epoch = epoch;
         CS.install_direction = direction;
         CS.install_material = material;
       }
   else
     resp.CT.status == CT.IllegalTransition /\
     after == CM.local_fail_state before CM.tls_unexpected_message_error)

let installation_response
  (before after:CS.connection_state)
  (kind:CT.local_event_kind) (resp:CT.client_response) : prop =
  match kind with
  | CT.LocalInstallClientHandshakeTrafficKeys ->
    installation_result before after CS.TrafficHandshake CS.TrafficWrite resp
  | CT.LocalInstallServerHandshakeTrafficKeys ->
    installation_result before after CS.TrafficHandshake CS.TrafficRead resp
  | CT.LocalInstallClientApplicationTrafficKeys ->
    installation_result before after CS.TrafficApplication CS.TrafficWrite resp
  | CT.LocalInstallServerApplicationTrafficKeys ->
    installation_result before after CS.TrafficApplication CS.TrafficRead resp
  | _ -> True

let signature_ready (before:CS.connection_state) : prop =
  let model = before.CS.cs_model in
  let hs = model.CS.model_handshake in
  model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
  model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  Some? hs.CS.hs_validated_peer /\ Some? hs.CS.hs_certificate_verify /\
  Some? hs.CS.hs_buffers.CS.hb_certificate_verify_input /\
  hs.CS.hs_certificate_verify_verified == false

let server_finished_result (before:CS.connection_state)
  : GTot (CT.client_status & CS.connection_state) =
  let model = before.CS.cs_model in
  let hs = model.CS.model_handshake in
  let unready = CT.IllegalTransition, CM.local_fail_state before CM.tls_unexpected_message_error in
  match model.CS.model_control, model.CS.model_config.CS.config_role,
        hs.CS.hs_server_finished, hs.CS.hs_keys.CS.ks_server_handshake_traffic with
  | CS.ControlHandshaking CS.HsServerFinishedReceived, CS.ClientEndpoint, Some fin, Some key ->
    if hs.CS.hs_server_finished_verified ||
       B.length hs.CS.hs_transcript + 36 > Bounds.max_transcript_len then unready
    else if TLS13.Handshake.Spec.verify_finished key.CS.traffic_secret
         (TLS13.Transcript.hash hs.CS.hs_transcript) fin then
      CT.StepOk, CM.verified_server_finished_state before fin
    else CT.ConnectionFailed, CM.local_fail_state before CM.tls_bad_finished_error
  | _ -> unready

let local_execution_result
  (before after:CS.connection_state) (kind:CT.local_event_kind)
  (resp:CT.client_response) (network_len:nat) : prop =
  if kind = CT.LocalSendClientHello then
    (resp.CT.status == CT.StepOk <==> CLH.client_hello_ready before network_len) /\
    resp.CT.app_out_len == 0sz /\
    (if resp.CT.status == CT.StepOk then
       exists (start:CS.handshake_start) (raw_sent:B.bytes).
         before.CS.cs_model.CS.model_handshake.CS.hs_start == Some start /\
         CM.valid_start start /\
         after == CM.sent_client_hello_state before (CM.client_hello_of_start start) raw_sent /\
         CM.can_send_client_hello before (CM.client_hello_of_start start) raw_sent /\
         SZ.v resp.CT.network_out_len == B.length raw_sent /\
         FStar.Seq.equal raw_sent (CS.serialized_cleartext_tls_message
           (TLS13.Messages.TlsHandshake (TLS13.Messages.ClientHello (CM.client_hello_of_start start))))
     else
       resp.CT.status == CT.IllegalTransition /\ resp.CT.network_out_len == 0sz /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  else if kind = CT.LocalSendClientFinished then
    (resp.CT.status == CT.StepOk <==> CLS.client_finished_ready before network_len) /\
    resp.CT.app_out_len == 0sz /\
    (if resp.CT.status == CT.StepOk then
       resp.CT.network_out_len == 58sz /\
       exists fin raw_sent.
         after == CM.sent_client_finished_state before fin raw_sent /\
         CM.can_send_client_finished before fin raw_sent
     else
       resp.CT.status == CT.IllegalTransition /\ resp.CT.network_out_len == 0sz /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  else if kind = CT.LocalVerifyFinished then
    resp.CT.network_out_len == 0sz /\ resp.CT.app_out_len == 0sz /\
    (resp.CT.status, after) == server_finished_result before
  else if kind = CT.LocalDeriveSharedSecret then
    resp.CT.network_out_len == 0sz /\ resp.CT.app_out_len == 0sz /\
    (CLH.client_dh_derivable before ==> resp.CT.status == CT.StepOk) /\
    (if resp.CT.status == CT.StepOk then
       exists shared.
         after == CM.derived_shared_secret_state before shared /\
         CS.legal_event before.CS.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared))
     else
       resp.CT.status == CT.IllegalTransition /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  else if kind = CT.LocalValidateCertificate then
    resp.CT.network_out_len == 0sz /\ resp.CT.app_out_len == 0sz /\
    (resp.CT.status == CT.StepOk <==> validation_ready before) /\
    (if resp.CT.status == CT.StepOk then
       exists peer.
         validation_peer before == Some peer /\
         after == CM.validated_certificate_state before peer
     else
       resp.CT.status == CT.IllegalTransition /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  else if kind = CT.LocalVerifyCertificateSignature then
    resp.CT.network_out_len == 0sz /\ resp.CT.app_out_len == 0sz /\
    (resp.CT.status == CT.StepOk <==> signature_ready before) /\
    (if resp.CT.status == CT.StepOk then
       exists cv.
         before.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == Some cv /\
         after == CM.verified_certificate_signature_state before cv
     else
       resp.CT.status == CT.IllegalTransition /\
       after == CM.local_fail_state before CM.tls_unexpected_message_error)
  else True

let local_event_trace
  (history:RT.trace)
  (before after:CS.connection_state)
  (kind:CT.local_event_kind) (resp:CT.client_response)
  (final_history:RT.trace) : prop =
  if kind = CT.LocalStartHandshake then
    exists draws.
      final_history == L.append history draws /\
      startup_response before after resp draws
  else
    final_history == history /\
    installation_response before after kind resp

let traced_local_event
  (log:GR.ref RT.trace) (history:RT.trace)
  (before after:CS.connection_state)
  (kind:CT.local_event_kind) (resp:CT.client_response) : slprop =
  exists* final_history.
    GR.pts_to log final_history **
    pure (local_event_trace history before after kind resp final_history)

fn handle_local_event_traced
  (#log:GR.ref RT.trace)
  (c:CR.connection_state)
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
          traced_local_event log 'history 'st0 st1 kind resp **
          pure (local_execution_result 'st0 st1 kind resp (SZ.v network_out_len)) **
          pts_to payload 'payload_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                CT.some_legal_response 'st0 st1 resp network_out_bytes app_out_bytes /\
                CT.legal_handled_local_response 'st0 st1 resp kind
                  (Ghost.reveal 'payload_bytes) network_out_bytes app_out_bytes /\
                CT.response_network_out_parse_success resp network_out_bytes /\
                (resp.CT.status == CT.StepOk \/
                 resp.CT.status == CT.IllegalTransition \/
                 resp.CT.status == CT.ConnectionFailed))

fn handle_local_event
  (c:CR.connection_state)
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
                CT.some_legal_response
                  'st0
                  st1
                  resp
                  network_out_bytes
                  app_out_bytes /\
                CT.legal_handled_local_response
                  'st0
                  st1
                  resp
                  kind
                  (Ghost.reveal 'payload_bytes)
                  network_out_bytes
                  app_out_bytes /\
                CT.response_network_out_parse_success resp network_out_bytes /\
                (resp.CT.status == CT.StepOk \/
                 resp.CT.status == CT.IllegalTransition \/
                 resp.CT.status == CT.ConnectionFailed))
