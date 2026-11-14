module TLS13.Impl.Server.Auth

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Crypto = TLS13.Crypto
module CS = TLS13.Spec.StateMachine
module CryptoSpec = TLS13.Crypto.Spec
module CSL = TLS13.ConnectionState.Lemmas
module CM = TLS13.Impl.ConnectionState.Model
module CF = TLS13.Impl.ConnectionState.Fail
module H = TLS13.Handshake.Spec
module CLA = TLS13.Impl.ConnectionState.LocalAuth
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CR = TLS13.Impl.ConnectionState.Repr
module IM = TLS13.Impl.Messages
module M = TLS13.Messages
module O = TLS13.Impl.ServerCredentials
module Ser = TLS13.Impl.Serializer
module ST = TLS13.Impl.Server.Types
module T = TLS13.Types
module Tr = TLS13.Transcript
module Seq = FStar.Seq
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module V = Pulse.Lib.Vec
module W = TLS13.Wire.Spec
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module CL = TLS13.ConnectionLog
module GCV = TLS13.Wire.Generated.CertificateVerify

type server = CR.connection_state

let connection_exactly (s:server) (st:CS.connection_state) : slprop =
  CR.connection_exactly s st

let signing_input (st:CS.connection_state) : GTot B.bytes =
  H.certificate_verify_input (Tr.hash st.CS.cs_model.CS.model_handshake.CS.hs_transcript)

let signing_state (before after:CS.connection_state) (identity output:B.bytes)
  (result:option SZ.t) : prop =
  match result with
  | None -> after == CM.local_fail_state before CM.tls_unexpected_message_error
  | Some len ->
    exists (cv:GCV.certificateVerify).
      cv.GCV.algorithm == CryptoSpec.credential_signature_scheme identity /\
      cv.GCV.signature == CL.raw_slice output 0 (SZ.v len) /\
      after == CM.signed_certificate_verify_state before cv

fn process_local_unexpected_message
  (s:server)
  (kind:ST.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           pts_to payload 'payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'payload_bytes == SZ.v payload_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0)
  returns resp:ST.server_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          connection_exactly s st1 **
          pts_to payload 'payload_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                resp.ST.status == ST.IllegalTransition /\
                SZ.v resp.ST.network_out_len == 0 /\ SZ.v resp.ST.app_out_len == 0 /\
                network_out_bytes == Ghost.reveal 'old_network_out /\
                app_out_bytes == Ghost.reveal 'old_app_out /\
                st1 == CM.local_fail_state 'st0 CM.tls_unexpected_message_error /\
                ST.server_local_event_end_to_end_correct
                  'st0
                  st1
                  resp
                  kind
                  (Ghost.reveal 'payload_bytes)
                  network_out_bytes
                  app_out_bytes)

fn process_sign_certificate_verify_traced
  (#log:GR.ref RT.trace)
  (s:server)
  (creds:O.server_credentials)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           GR.pts_to log 'history **
           O.is_server_credentials creds 'certificate_chain 'credential_identity **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0 /\
                 'st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
                 'st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate <> None /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == None /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input == None /\
                 (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
                  | Some selection ->
                    selection.CS.server_selected_signature_scheme ==
                      CryptoSpec.credential_signature_scheme
                        (Ghost.reveal 'credential_identity) /\
                    selection.CS.server_selected_credential ==
                      Ghost.reveal 'credential_identity /\
                    CS.signature_scheme_offered
                      'st0.CS.cs_model.CS.model_config.CS.config_signature_schemes
                      (CryptoSpec.credential_signature_scheme
                        (Ghost.reveal 'credential_identity))
                  | None -> False))
  returns resp:ST.server_response
  ensures exists* (sign_result:option SZ.t) signature_bytes st1 network_out_bytes app_out_bytes.
          connection_exactly s st1 **
          O.traced_signature log (Ghost.reveal 'history)
            (Ghost.reveal 'credential_identity) (O.private_material creds)
            (signing_input 'st0) 4096 signature_bytes sign_result **
          O.is_server_credentials creds 'certificate_chain 'credential_identity **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                B.length signature_bytes == 4096 /\
                (forall len. sign_result == Some len ==> SZ.v len <= 4096) /\
                signing_state 'st0 st1 'credential_identity signature_bytes sign_result /\
                resp.ST.status == (if Some? sign_result then ST.StepOk else ST.IllegalTransition) /\
                SZ.v resp.ST.network_out_len == 0 /\ SZ.v resp.ST.app_out_len == 0 /\
                network_out_bytes == Ghost.reveal 'old_network_out /\
                app_out_bytes == Ghost.reveal 'old_app_out /\
                Some? sign_result == (resp.ST.status = ST.StepOk) /\
                ST.server_local_event_end_to_end_correct
                  'st0 st1 resp ST.LocalSignCertificateVerify B.empty
                  network_out_bytes app_out_bytes)

fn process_sign_certificate_verify
  (s:server)
  (creds:O.server_credentials)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           O.is_server_credentials creds 'certificate_chain 'credential_identity **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0 /\
                 'st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
                 'st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate <> None /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == None /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input == None /\
                 (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
                  | Some selection ->
                    selection.CS.server_selected_signature_scheme ==
                      CryptoSpec.credential_signature_scheme
                        (Ghost.reveal 'credential_identity) /\
                    selection.CS.server_selected_credential ==
                      Ghost.reveal 'credential_identity /\
                    CS.signature_scheme_offered
                      'st0.CS.cs_model.CS.model_config.CS.config_signature_schemes
                      (CryptoSpec.credential_signature_scheme
                        (Ghost.reveal 'credential_identity))
                  | None -> False))
  returns resp:ST.server_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          connection_exactly s st1 **
          O.is_server_credentials creds 'certificate_chain 'credential_identity **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                ST.server_local_event_end_to_end_correct
                  'st0
                  st1
                  resp
                  ST.LocalSignCertificateVerify
                  B.empty
                  network_out_bytes
                  app_out_bytes)

fn process_verify_client_finished
  (s:server)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0 /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_finished /\
                 // TODO-A1: transcript+36 bound (was derived from the deleted
                 // W.lemma_serialize_finished_len) threaded as explicit precondition.
                 B.length 'st0.CS.cs_model.CS.model_handshake.CS.hs_transcript + 36 <=
                   Bounds.max_transcript_len /\
                 CM.can_verify_client_finished
                   'st0
                   (Some?.v 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_finished))
  returns resp:ST.server_response
  ensures exists* network_out_bytes app_out_bytes fin.
          connection_exactly
            s
            (CM.verified_client_finished_state 'st0 fin) **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                'st0.CS.cs_model.CS.model_handshake.CS.hs_client_finished ==
                  Some fin /\
                ST.server_local_event_end_to_end_correct
                        'st0
                        (CM.verified_client_finished_state 'st0 fin)
                        resp
                        ST.LocalVerifyClientFinished
                        B.empty
                        network_out_bytes
                        app_out_bytes)
