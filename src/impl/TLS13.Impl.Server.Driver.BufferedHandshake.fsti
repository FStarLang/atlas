module TLS13.Impl.Server.Driver.BufferedHandshake

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CR = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module CryptoSpec = TLS13.Crypto.Spec
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BT = Common.BufferedTCP
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module M = TLS13.Messages
module Seq = FStar.Seq
module SS = TLS13.Impl.Server.Send
module ST = TLS13.Impl.Server.Types
module Sig = TLS13.Impl.Server.SignaturePreservation
module SZ = FStar.SizeT
module T = TLS13.Types
module W = TLS13.Wire.Spec
module U8 = FStar.UInt8
module GSHbody = TLS13.Wire.Generated.ServerHello_body
module GNG = TLS13.Wire.Generated.NamedGroup
module MR = Pulse.Lib.MonotonicGhostRef
module CPI = Common.ProtocolImplementation

type server_flight_result =
  | ServerFlightOk
  | ServerFlightDeriveFailed
  | ServerFlightSendNotReady
  | ServerFlightTransportFailed

noeq type flight_output = {
  network: B.bytes;
  requested: SZ.t;
  written: SZ.t;
}

let flight_output_correct (before after:CS.connection_state)
  (result:server_flight_result) (output:flight_output) : prop =
  SZ.v output.written <= SZ.v output.requested /\
  SZ.v output.requested <= B.length output.network /\
  Seq.equal after.CS.cs_wire_log.CL.raw_sent
    (B.append before.CS.cs_wire_log.CL.raw_sent
      (CPI.output_prefix output.network output.requested)) /\
  (result == ServerFlightTransportFailed <==> not (SZ.eq output.written output.requested)) /\
  (result <> ServerFlightOk /\ result <> ServerFlightTransportFailed ==> output.requested == 0sz)

let flight_observation (d:DS.buffered_driver) (before after:CS.connection_state)
  (result:server_flight_result) : slprop =
  exists* received sent.
    MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received sent) **
    pure (exists (output:flight_output).
      flight_output_correct before after result output /\
      sent == B.append before.CS.cs_wire_log.CL.raw_sent
        (CPI.output_prefix output.network output.written))

let current_flight (d:DS.buffered_driver) (before after:CS.connection_state)
  (certificate_chain identity:B.bytes) (buffered:B.bytes) (buffered_len:SZ.t)
  (result:server_flight_result) : slprop =
  exists* (output:flight_output).
    Interrupted.after_write_sent (result <> ServerFlightTransportFailed)
      d after certificate_chain identity buffered buffered_len
      (B.append before.CS.cs_wire_log.CL.raw_sent
        (CPI.output_prefix output.network output.written)) **
    pure (flight_output_correct before after result output)

let current_flight_indexed (d:DS.buffered_driver)
  (model:BT.phys_buffer) (received committed:B.bytes) (before after:CS.connection_state)
  (certificate_chain identity:B.bytes) (buffered:B.bytes) (buffered_len:SZ.t)
  (result:server_flight_result) : slprop =
  exists* (output:flight_output).
    Interrupted.settled_indexed (result <> ServerFlightTransportFailed)
      d after certificate_chain identity buffered buffered_len model received committed
      (B.append before.CS.cs_wire_log.CL.raw_sent
        (CPI.output_prefix output.network output.written)) **
    pure (flight_output_correct before after result output)

ghost fn observe_flight (d:DS.buffered_driver) (result:server_flight_result)
  requires current_flight d 'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result
  ensures flight_observation d 'before 'after result **
    Interrupted.after_write (result <> ServerFlightTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len

noextract
let selected_material_from_payload (st:CS.connection_state) (payload:B.bytes) : prop =
  B.length payload == 128 /\
  (match st.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
  | None -> False
  | Some selection ->
    selection.CS.server_random == CL.raw_slice payload 0 32 /\
    ((selection.CS.server_key_share_private == Some (CL.raw_slice payload 32 64) /\
      selection.CS.server_p256_private == Some (CL.raw_slice payload 32 64) /\
      selection.CS.server_hybrid_private == None) \/
     (selection.CS.server_key_share_private == None /\
      selection.CS.server_p256_private == None /\
      selection.CS.server_hybrid_private == Some (CL.raw_slice payload 64 128))))

noextract
let selection_payload_transition
  (st0 st1:CS.connection_state) (payload:B.bytes) : prop =
  st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection \/
  selected_material_from_payload st1 payload

val lemma_select_server_parameters_input_ready_intro
  (st:CS.connection_state)
  (payload:B.bytes)
  (server_random server_private_key:B.bytes_of_len 32)
  : Lemma
      (requires
        B.length payload == 128 /\
        st.CS.cs_model.CS.model_config.CS.config_role ==
          CS.ServerEndpoint /\
        st.CS.cs_model.CS.model_control ==
          CS.ControlHandshaking CS.HsClientHelloReceived /\
        CR.server_selection_absent st.CS.cs_model.CS.model_handshake /\
        Some? st.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
        Some? st.CS.cs_model.CS.model_config.CS.config_server /\
        server_random == CL.raw_slice payload 0 32 /\
        server_private_key == CL.raw_slice payload 32 64 /\
        (match st.CS.cs_model.CS.model_handshake.CS.hs_client_hello,
               st.CS.cs_model.CS.model_config.CS.config_server with
         | Some ch, Some cfg ->
           CM.can_select_server_parameters st {
             CS.server_selected_client_hello = ch;
             CS.server_selected_cipher_suite =
               (CM.server_selected_suite st);
             CS.server_selected_group = CM.named_group_of_kex_group (CM.client_hello_kex_group_for (ch));
             CS.server_selected_signature_scheme =
               CryptoSpec.credential_signature_scheme
                 (cfg.CS.server_credential_identity);
             CS.server_random = server_random;
             CS.server_key_share_private = Some server_private_key;
             CS.server_key_share_public =
               CryptoSpec.x25519_public_from_private server_private_key;
             CS.server_p256_private = Some server_private_key;
             CS.server_p256_public =
               CryptoSpec.p256_public_from_private server_private_key;
             CS.server_hybrid_private = None;
             CS.server_hybrid_share = CS.server_hybrid_absent;
             CS.server_selected_credential =
               cfg.CS.server_credential_identity;
           }
         | _ -> False))
      (ensures
        ST.server_local_event_input_ready
          st
          ST.LocalSelectServerParameters
          payload)

noextract
let selection_from_payload_correct
  (st0 st1:CS.connection_state)
  (payload:B.bytes)
  : prop =
  B.length payload == 128 /\
  (match st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello,
         st0.CS.cs_model.CS.model_config.CS.config_server with
   | Some ch, Some cfg ->
     let selection = {
       CS.server_selected_client_hello = ch;
       CS.server_selected_cipher_suite = (CM.server_selected_suite st0);
       CS.server_selected_group = CM.named_group_of_kex_group (CM.client_hello_kex_group_for (ch));
       CS.server_selected_signature_scheme =
         CryptoSpec.credential_signature_scheme
           (cfg.CS.server_credential_identity);
       CS.server_random = CL.raw_slice payload 0 32;
       CS.server_key_share_private = Some (CL.raw_slice payload 32 64);
       CS.server_key_share_public =
         CryptoSpec.x25519_public_from_private (CL.raw_slice payload 32 64);
       CS.server_p256_private = Some (CL.raw_slice payload 32 64);
       CS.server_p256_public =
         CryptoSpec.p256_public_from_private (CL.raw_slice payload 32 64);
       CS.server_hybrid_private = None;
       CS.server_hybrid_share = CS.server_hybrid_absent;
       CS.server_selected_credential =
         cfg.CS.server_credential_identity;
     } in
     st1 == CM.selected_server_parameters_state st0 selection
   | _ -> False)

noextract
let server_hello_from_payload_correct
  (st0 st1:CS.connection_state)
  (payload:B.bytes)
  : prop =
  B.length payload == 128 /\
  (let sh =
     SS.mk_server_hello_witness (CM.stored_client_hello_named_group st0)
       (CL.raw_slice payload 0 32)
       (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group st0)
         (CL.raw_slice payload 32 64))
       (CM.stored_client_hello_session_id st0)
       (CM.server_selected_suite st0) in
   st1 ==
     CM.sent_server_hello_state
       st0
       sh
       (CS.serialized_cleartext_tls_message
         (M.TlsHandshake (M.ServerHello sh))))

noextract
let derive_shared_secret_from_payload_correct
  (st0 st1:CS.connection_state)
  (resp:ST.server_response)
  (payload:B.bytes)
  : prop =
  B.length payload == 128 /\
  (resp.ST.status == ST.StepOk ==>
   exists (shared:TLS13.Crypto.Spec.x25519_shared_secret).
     st1 == CM.derived_shared_secret_state st0 shared /\
     (* G2 stage S6.8d: group-agile; see BN.local_event_success_correct. *)
     (match st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
      | Some ch ->
       (let g = CM.client_hello_kex_group_for ch in
        match CS.client_hello_kex ch g with
        | Some client_public ->
          CryptoSpec.kex_shared
            g
            (CL.raw_slice payload 32 64)
            client_public == Some shared
        | None -> False)
      | None -> False)) /\
  (TLS13.Impl.ConnectionState.LocalHandshake.server_dh_derivable
    st0 (CL.raw_slice payload 32 64) ==> resp.ST.status == ST.StepOk)

noextract
let select_derive_from_payload_success_correct
  (st0 st2:CS.connection_state)
  (resp:ST.server_response)
  (payload:B.bytes)
  : prop =
  resp.ST.status == ST.StepOk ==>
  exists st1.
    selection_from_payload_correct st0 st1 payload /\
    derive_shared_secret_from_payload_correct st1 st2 resp payload

noextract
let classical_server_hello_produced
  (before after:CS.connection_state) (payload:B.bytes) : prop =
  exists (selected derived:CS.connection_state) (response:ST.server_response).
    selection_from_payload_correct before selected payload /\
    response.ST.status == ST.StepOk /\
    derive_shared_secret_from_payload_correct selected derived response payload /\
    server_hello_from_payload_correct derived after payload

noextract
let classical_send_possible (before:CS.connection_state) (payload:B.bytes) : prop =
  CLH.server_dh_derivable before (CL.raw_slice payload 32 64) /\
  before.CS.cs_model.CS.model_handshake.CS.hs_server_hello == None /\
  B.length before.CS.cs_model.CS.model_handshake.CS.hs_transcript + 155 <= Bounds.max_transcript_len

noextract
let classical_flight_ready (before:CS.connection_state) (payload:B.bytes) : prop =
  ~(CR.client_hello_offers_hybrid before.cs_model.model_handshake.hs_client_hello) /\ classical_send_possible before payload

noextract
let classical_flight_stopped (before after:CS.connection_state) (payload:B.bytes) (result:server_flight_result) : prop =
  match result with
  | ServerFlightDeriveFailed -> exists selected. selection_from_payload_correct before selected payload /\
      ~(CLH.server_dh_derivable selected (CL.raw_slice payload 32 64)) /\
      after == CM.local_fail_state selected CM.tls_unexpected_message_error
  | ServerFlightSendNotReady -> exists selected resp. selection_from_payload_correct before selected payload /\
      resp.ST.status == ST.StepOk /\ derive_shared_secret_from_payload_correct selected after resp payload /\
      ~(TLS13.Impl.ConnectionState.Queries.server_hello_send_ready after)
  | ServerFlightOk | ServerFlightTransportFailed ->
    before.CS.cs_model.CS.model_handshake.CS.hs_server_hello == None /\
    B.length before.CS.cs_model.CS.model_handshake.CS.hs_transcript + 155 <= Bounds.max_transcript_len

noextract
let classical_flight_correct (before after:CS.connection_state) (payload:B.bytes) (result:server_flight_result) =
  classical_flight_stopped before after payload result /\
  (classical_send_possible before payload ==> result == ServerFlightOk \/ result == ServerFlightTransportFailed) /\
  ((result == ServerFlightOk \/ result == ServerFlightTransportFailed) ==> classical_server_hello_produced before after payload)

noextract
[@@"opaque_to_smt"]
let server_hello_produced
  (before after:CS.connection_state) (payload:B.bytes) (result:server_flight_result) : prop =
  TLS13.Spec.StateMachine.Reachability.connection_state_consistent before /\
  B.length payload == 128 /\
  CL.raw_slice payload 0 32 <> GSHbody.serverHello_body_cst /\
  (~(CR.client_hello_offers_hybrid before.CS.cs_model.CS.model_handshake.CS.hs_client_hello) ==>
    classical_flight_stopped before after payload result) /\
  (classical_flight_ready before payload ==>
    (result == ServerFlightOk \/ result == ServerFlightTransportFailed)) /\
  ((result == ServerFlightOk \/ result == ServerFlightTransportFailed) ==>
    (classical_server_hello_produced before after payload \/
     (CR.client_hello_offers_hybrid before.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      (match after.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
      | Some selection -> selection.CS.server_selected_group == T.X25519mlkem768
      | None -> False))))

fn start_server_once_indexed
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      CM.can_start_server 'st0)
  returns resp:ST.server_response
  ensures
    exists* network_out_bytes app_out_bytes.
      DS.buffered_driver_indexed
        d (CM.started_server_state 'st0) 'certificate_chain 'credential_identity
        'buffered 'buffered_len 'model 'received 'committed 'sent **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)

fn start_server_once
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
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
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      CM.can_start_server 'st0)
  returns resp:ST.server_response
  ensures
    exists* network_out_bytes app_out_bytes.
      DS.buffered_driver_exactly
        d
        (CM.started_server_state 'st0)
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)

fn select_default_server_parameters_from_payload_once
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      ST.server_local_event_input_ready
        'st0
        ST.LocalSelectServerParameters
        (Ghost.reveal 'payload_bytes))
  returns resp:ST.server_response
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      DS.buffered_driver_indexed
        d
        st1
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len 'model 'received 'committed 'sent **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        st1.CS.cs_wire_log.CL.raw_sent == 'st0.CS.cs_wire_log.CL.raw_sent /\
        selection_from_payload_correct
          'st0
          st1
          (Ghost.reveal 'payload_bytes))

fn send_server_hello_from_payload_once
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to payload 'payload_bytes **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_app_out == SZ.v app_out_len /\
      ST.server_local_event_input_ready
        'st0
        ST.LocalSendServerHello
        (Ghost.reveal 'payload_bytes) /\
      (Seq.length (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32) == 32 ==>
       (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32 <: Seq.lseq U8.t 32) <>
         GSHbody.serverHello_body_cst) /\
      (let sh =
         SS.mk_server_hello_witness (CM.stored_client_hello_named_group 'st0)
           (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32)
           (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group 'st0)
             (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64))
           (CM.stored_client_hello_session_id 'st0)
           (CM.server_selected_suite 'st0) in
       CM.can_send_server_hello
         'st0
         sh
         (CS.serialized_cleartext_tls_message
           (M.TlsHandshake (M.ServerHello sh)))))
  returns result:BN.local_write_result
  ensures
    exists* st1 app_out_bytes network_out_bytes.
      MR.snapshot d.DS.buffered_driver_tcp_history
        (DS.server_driver_history 'received
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.BN.local_write_written))) **
      Interrupted.settled_indexed
        (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
        d
        st1
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len 'model 'received 'committed
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.BN.local_write_written)) **
      pts_to payload 'payload_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length app_out_bytes == SZ.v app_out_len /\
        SZ.v result.BN.local_write_written <= SZ.v result.BN.local_write_resp.ST.network_out_len /\
        SZ.v result.BN.local_write_resp.ST.network_out_len <= B.length network_out_bytes /\
        ST.server_local_event_end_to_end_correct 'st0 st1 result.BN.local_write_resp
          ST.LocalSendServerHello 'payload_bytes network_out_bytes app_out_bytes /\
        server_hello_from_payload_correct
          'st0
          st1
          (Ghost.reveal 'payload_bytes) /\
        ST.server_local_event_end_to_end_correct
          'st0
          st1
          result.BN.local_write_resp
          ST.LocalSendServerHello
          (Ghost.reveal 'payload_bytes)
          (CS.serialized_cleartext_tls_message
            (M.TlsHandshake
              (M.ServerHello
                (SS.mk_server_hello_witness (CM.stored_client_hello_named_group 'st0)
                  (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32)
                  (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group 'st0)
                    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64))
                  (CM.stored_client_hello_session_id 'st0)
                  (CM.server_selected_suite 'st0)))))
          app_out_bytes)

fn derive_shared_secret_from_payload_once
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      ST.server_local_event_input_ready
        'st0
        ST.LocalDeriveSharedSecret
        (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64))
  returns resp:ST.server_response
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      DS.buffered_driver_indexed
        d
        st1
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len 'model 'received 'committed 'sent **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        st1.CS.cs_wire_log.CL.raw_sent == 'st0.CS.cs_wire_log.CL.raw_sent /\
        ST.server_local_event_end_to_end_correct
          'st0
          st1
          resp
          ST.LocalDeriveSharedSecret
          (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64)
          network_out_bytes
          app_out_bytes /\
        derive_shared_secret_from_payload_correct
          'st0
          st1
          resp
          (Ghost.reveal 'payload_bytes) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)

fn select_derive_send_server_hello_from_payload_once_indexed
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      ST.server_local_event_input_ready
        'st0
        ST.LocalSelectServerParameters
        (Ghost.reveal 'payload_bytes) /\
      (Seq.length
         (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32) == 32 ==>
       (CL.raw_slice
          (Ghost.reveal 'payload_bytes)
          0
          32 <: Seq.lseq U8.t 32) <>
         GSHbody.serverHello_body_cst) /\
      (let sh =
         SS.mk_server_hello_witness (CM.stored_client_hello_named_group 'st0)
           (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32)
           (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group 'st0)
             (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64))
           (CM.stored_client_hello_session_id 'st0)
           (CM.server_selected_suite 'st0) in
       B.length (TLS13.Wire.Spec.serialize_handshake (M.ServerHello sh)) ==
         58 + CryptoSpec.kex_public_len (CM.stored_client_hello_kex_group 'st0) + Seq.length (CM.stored_client_hello_session_id 'st0)))
  returns result:server_flight_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_flight_indexed d 'model 'received 'committed
        'st0 st1 'certificate_chain 'credential_identity 'buffered 'buffered_len result **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result == ServerFlightOk ==>
         st1.CS.cs_model.CS.model_control ==
           CS.ControlHandshaking CS.HsServerHelloSent) /\
        selection_payload_transition 'st0 st1 (Ghost.reveal 'payload_bytes) /\
        classical_flight_correct 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        server_hello_produced 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        Sig.same 'st0 st1)

fn select_derive_send_server_hello_from_payload_once
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      ST.server_local_event_input_ready
        'st0 ST.LocalSelectServerParameters (Ghost.reveal 'payload_bytes) /\
      (Seq.length (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32) == 32 ==>
       (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32 <: Seq.lseq U8.t 32) <>
         GSHbody.serverHello_body_cst) /\
      (let sh =
         SS.mk_server_hello_witness (CM.stored_client_hello_named_group 'st0)
           (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32)
           (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group 'st0)
             (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64))
           (CM.stored_client_hello_session_id 'st0) (CM.server_selected_suite 'st0) in
       B.length (W.serialize_handshake (M.ServerHello sh)) ==
         58 + CryptoSpec.kex_public_len (CM.stored_client_hello_kex_group 'st0) +
           Seq.length (CM.stored_client_hello_session_id 'st0)))
  returns result:server_flight_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_flight d 'st0 st1 'certificate_chain 'credential_identity 'buffered 'buffered_len result **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result == ServerFlightOk ==>
         st1.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloSent) /\
        selection_payload_transition 'st0 st1 (Ghost.reveal 'payload_bytes) /\
        server_hello_produced 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        Sig.same 'st0 st1)

(** Whether the stored ClientHello may be answered with X25519MLKEM768
    (RFC 10024): it made a well-formed hybrid offer and the server's (EC)DH
    policy reads it as X25519, which is the group the runtime's selection pin
    records for a hybrid selection. *)
fn hybrid_server_hello_eligible_indexed
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent
  returns ok:bool
  ensures
    DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (ok <==>
      CR.client_hello_offers_hybrid
        'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      CM.stored_client_hello_kex_group 'st0 == CryptoSpec.KexX25519)

fn hybrid_server_hello_eligible
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len
  returns ok:bool
  ensures
    DS.buffered_driver_exactly
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len **
    pure (ok <==>
      CR.client_hello_offers_hybrid
        'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      CM.stored_client_hello_kex_group 'st0 == CryptoSpec.KexX25519)

noextract
let hybrid_selection_of
  (st:CS.connection_state{Some? st.cs_model.model_handshake.hs_client_hello /\ Some? st.cs_model.model_config.config_server})
  (rnd:B.bytes_of_len 32) (seed:B.bytes_of_len 64) (share:B.bytes_of_len 1120)
  : GTot CS.server_handshake_selection =
  let cfg = Some?.v st.cs_model.model_config.config_server in
  { CS.server_selected_client_hello = Some?.v st.cs_model.model_handshake.hs_client_hello;
    server_selected_cipher_suite = CM.server_selected_suite st;
    server_selected_group = T.X25519mlkem768;
    server_selected_signature_scheme = CryptoSpec.credential_signature_scheme cfg.server_credential_identity;
    server_random = rnd; server_key_share_private = None; server_key_share_public = B.zeros 32;
    server_p256_private = None; server_p256_public = CS.server_p256_absent;
    server_hybrid_private = Some seed; server_hybrid_share = share;
    server_selected_credential = cfg.server_credential_identity }

noextract
let hybrid_flight_correct (before after:CS.connection_state) (payload:B.bytes) (result:server_flight_result) : prop =
  B.length payload == 128 /\
  (let rnd = CL.raw_slice payload 0 32 in let seed = CL.raw_slice payload 64 128 in
   B.length rnd == 32 /\ rnd <> GSHbody.serverHello_body_cst /\ B.length seed == 64 /\
   Some? before.cs_model.model_config.config_server /\
   (match before.cs_model.model_handshake.hs_client_hello with
   | None -> False
   | Some ch -> (match CS.client_hello_hybrid_key_share ch with
     | None -> False
     | Some peer ->
       let g = CryptoSpec.KexX25519MLKEM768 in
       match TLS13.Crypto.Kex.Spec.kex_server_shared g seed peer with
       | None -> result == ServerFlightDeriveFailed /\ after == before
       | Some ss -> (match TLS13.Crypto.Kex.Spec.kex_server_share g seed peer with
         | None -> False
         | Some share ->
           let sel = hybrid_selection_of before rnd seed share in
           let derived = CM.derived_shared_secret_state (CM.selected_server_parameters_state before sel) ss in
           let ready = TLS13.Impl.ConnectionState.Queries.hybrid_server_hello_send_ready derived in
           match result with
           | ServerFlightDeriveFailed -> False
           | ServerFlightOk | ServerFlightTransportFailed ->
             let sh = SS.hybrid_server_hello_witness derived rnd share in ready /\
             after == CM.sent_server_hello_state derived sh
               (CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello sh)))
           | ServerFlightSendNotReady -> ~ready /\ after == derived))))

noextract
let uses_hybrid_flight (st:CS.connection_state) =
  TLS13.KEX.server_prefers_hybrid &&
  CR.client_hello_offers_hybrid st.cs_model.model_handshake.hs_client_hello &&
  CM.stored_client_hello_kex_group st = CryptoSpec.KexX25519

(** The X25519MLKEM768 counterpart of
    [select_derive_send_server_hello_from_payload_once]: the payload's first 32
    bytes are the server random and bytes [64,128) the encapsulation
    randomness.  The encapsulation runs before the selection, which must carry
    its ciphertext; a failed encapsulation aborts with the state unchanged. *)
fn select_derive_send_hybrid_server_hello_from_payload_once_indexed
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      ST.server_local_event_input_ready
        'st0
        ST.LocalSelectServerParameters
        (Ghost.reveal 'payload_bytes) /\
      (Seq.length
         (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32) == 32 ==>
       (CL.raw_slice
          (Ghost.reveal 'payload_bytes)
          0
          32 <: Seq.lseq U8.t 32) <>
         GSHbody.serverHello_body_cst) /\
      CR.client_hello_offers_hybrid
        'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      CM.stored_client_hello_kex_group 'st0 == CryptoSpec.KexX25519)
  returns result:server_flight_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_flight_indexed d 'model 'received 'committed
        'st0 st1 'certificate_chain 'credential_identity 'buffered 'buffered_len result **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result == ServerFlightOk ==>
         st1.CS.cs_model.CS.model_control ==
           CS.ControlHandshaking CS.HsServerHelloSent) /\
        selection_payload_transition 'st0 st1 (Ghost.reveal 'payload_bytes) /\
        hybrid_flight_correct 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        server_hello_produced 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        Sig.same 'st0 st1)

fn select_derive_send_hybrid_server_hello_from_payload_once
  (d:DS.buffered_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      SZ.v payload_len == 128 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      ST.server_local_event_input_ready
        'st0 ST.LocalSelectServerParameters (Ghost.reveal 'payload_bytes) /\
      (Seq.length (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32) == 32 ==>
       (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32 <: Seq.lseq U8.t 32) <>
         GSHbody.serverHello_body_cst) /\
      CR.client_hello_offers_hybrid
        'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      CM.stored_client_hello_kex_group 'st0 == CryptoSpec.KexX25519)
  returns result:server_flight_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_flight d 'st0 st1 'certificate_chain 'credential_identity 'buffered 'buffered_len result **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (result == ServerFlightOk ==>
         st1.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloSent) /\
        selection_payload_transition 'st0 st1 (Ghost.reveal 'payload_bytes) /\
        hybrid_flight_correct 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        server_hello_produced 'st0 st1 (Ghost.reveal 'payload_bytes) result /\
        Sig.same 'st0 st1)
