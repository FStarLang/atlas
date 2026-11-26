module TLS13.Impl.ConnectionState.LocalHandshake

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Box { box, (!), (:=) }
open FStar.List.Tot

module B = TLS13.Bytes
module Box = Pulse.Lib.Box
module CL = TLS13.ConnectionLog
module Crypto = TLS13.Crypto
module CS = TLS13.Spec.StateMachine
module CryptoSpec = TLS13.Crypto.Spec
module H = TLS13.Handshake.Spec
module IM = TLS13.Impl.Messages
module K = TLS13.Keys
module KS = TLS13.KeySchedule
module M = TLS13.Messages
module MR = Pulse.Lib.MonotonicGhostRef
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Model = TLS13.Impl.ConnectionState.Model
module Queries = TLS13.Impl.ConnectionState.Queries
module Repr = TLS13.Impl.ConnectionState.Repr
module Tags = TLS13.Impl.ConnectionState.Tags
module Arr = Pulse.Lib.Array
module ArrPts = Pulse.Lib.Array.PtsTo
module R = TLS13.Record.Spec
module Rec = TLS13.Record
module Ser = TLS13.Impl.Serializer
module Seq = FStar.Seq
module SeqP = FStar.Seq.Properties
module SM = TLS13.Spec.StateMachine.ClientTrace
module Slice = Pulse.Lib.Slice
module SZ = FStar.SizeT
module T = TLS13.Types
module Tr = TLS13.Transcript
module U8 = FStar.UInt8
module U16 = FStar.UInt16
module U64 = FStar.UInt64
module V = Pulse.Lib.Vec
module W = TLS13.Wire.Spec
module X = TLS13.X509.Spec
module Sem = TLS13.Wire.Semantics
module GCH = TLS13.Wire.Generated.ClientHello
module GSH = TLS13.Wire.Generated.ServerHello
module GEE = TLS13.Wire.Generated.EncryptedExtensions
module GCert = TLS13.Wire.Generated.Certificate
module GCV = TLS13.Wire.Generated.CertificateVerify
module GFin = TLS13.Wire.Generated.Finished
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module KEX = TLS13.KEX
module L = FStar.List.Tot

open TLS13.Impl.ConnectionState.Bounds
open TLS13.Impl.ConnectionState.Model
open TLS13.Impl.ConnectionState.Queries
open TLS13.Impl.ConnectionState.Repr

let startup_draws (random x25519 p256:option (B.bytes_of_len 32))
  (hybrid:option (B.bytes_of_len 96)) : RT.trace =
  L.append
    [{RT.width=32;RT.value=random}; {RT.width=32;RT.value=x25519}; {RT.width=32;RT.value=p256}]
    (if KEX.client_offers_hybrid then [{RT.width=96;RT.value=hybrid}] else [])

let start_draws (start:CS.handshake_start) : RT.trace =
  startup_draws (Some start.CS.start_client_random)
    start.CS.start_client_key_share_private start.CS.start_client_p256_private
    start.CS.start_client_hybrid_private

let successful_draws (draws:RT.trace) : bool =
  not (L.existsb (fun event -> None? event.RT.value) draws)

let failed_draws (draws:RT.trace) : prop =
  draws == [] \/
  (L.map (fun event -> event.RT.width) draws ==
    L.append [32;32;32] (if KEX.client_offers_hybrid then [96] else []) /\
   not (successful_draws draws))

let failed_start_draws (st:CS.connection_state) (draws:RT.trace) : prop =
  failed_draws draws /\
  (draws == [] <==> ~(TLS13.Impl.ConnectionState.Queries.client_start_ready st))

fn try_start_handshake_traced
  (#log:GR.ref RT.trace)
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 ** GR.pts_to log 'history
  returns ok: bool
  ensures (if ok then
             exists* start.
               connection_exactly c (started_handshake_state st0 start) **
               GR.pts_to log (L.append (Ghost.reveal 'history) (start_draws start)) **
               pure (can_start_handshake st0 start /\
                     successful_draws (start_draws start) /\
                     Some? start.CS.start_client_hybrid_private == KEX.client_offers_hybrid /\
                     (not KEX.client_offers_hybrid ==> start.CS.start_client_hybrid_public == CS.start_hybrid_absent) /\
                     CS.legal_connection_delta
                       st0
                       {
                         CS.delta_event =
                           CS.ConnLocalEvent (CS.LocalStartHandshake start);
                         CS.delta_raw_sent = B.empty;
                         CS.delta_raw_received = B.empty;
                       }
                       (started_handshake_state st0 start))
           else
             exists* draws.
               connection_exactly c st0 **
               GR.pts_to log (L.append (Ghost.reveal 'history) draws) **
               pure (failed_start_draws (Ghost.reveal st0) draws))

fn try_start_handshake
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0
  returns ok: bool
  ensures (if ok then
             exists* start.
               connection_exactly c (started_handshake_state st0 start) **
               pure (can_start_handshake st0 start /\
                     CS.legal_connection_delta
                       st0
                       {
                         CS.delta_event =
                           CS.ConnLocalEvent (CS.LocalStartHandshake start);
                         CS.delta_raw_sent = B.empty;
                         CS.delta_raw_received = B.empty;
                       }
                       (started_handshake_state st0 start))
           else
             connection_exactly c st0)

fn try_start_server
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (Some? st0.CS.cs_model.CS.model_config.CS.config_server)
  returns ok: bool
  ensures (if ok then
            connection_exactly c (started_server_state st0) **
            pure (can_start_server st0 /\
                  CS.legal_connection_delta
                    st0
                    {
                      CS.delta_event = CS.ConnLocalEvent CS.LocalStartServer;
                      CS.delta_raw_sent = B.empty;
                      CS.delta_raw_received = B.empty;
                    }
                    (started_server_state st0))
           else
            connection_exactly c st0)

fn start_server
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (can_start_server st0)
  ensures connection_exactly c (started_server_state st0) **
          pure (CS.legal_connection_delta
            st0
            {
             CS.delta_event = CS.ConnLocalEvent CS.LocalStartServer;
             CS.delta_raw_sent = B.empty;
             CS.delta_raw_received = B.empty;
            }
            (started_server_state st0))

fn select_server_parameters
  (c:connection_state)
  (#selection:erased CS.server_handshake_selection)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (can_select_server_parameters st0 selection /\
                 // The runtime stores no group tag, so the caller has to name the
                 // selection's group.  Since G2 stage S6.8d the group is the one
                 // the stored ClientHello's accepted key_share offer names, and
                 // CR.server_selection_group_pinned records that policy in the
                 // representation; the runtime reads it back off the ClientHello
                 // metadata box.
                 CS.server_selected_kex_group selection == stored_client_hello_kex_group st0 /\
                 server_selection_absent
                   st0.CS.cs_model.CS.model_handshake /\
                 server_selection_private_absent selection)
  ensures connection_exactly c (selected_server_parameters_state st0 selection) **
          pure (CS.legal_connection_delta
            st0
            {
              CS.delta_event =
                CS.ConnLocalEvent (CS.LocalSelectServerParameters selection);
              CS.delta_raw_sent = B.empty;
              CS.delta_raw_received = B.empty;
            }
            (selected_server_parameters_state st0 selection))

fn select_server_parameters_with_private_from_array
  (c:connection_state)
  (server_private_key:array U8.t)
  (#selection:erased CS.server_handshake_selection)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to server_private_key 'server_private_key_bytes **
           pure (B.length 'server_private_key_bytes == 32 /\
                 can_select_server_parameters st0 selection /\
                 // The runtime stores no group tag, so the caller has to name the
                 // selection's group.  Since G2 stage S6.8d the group is the one
                 // the stored ClientHello's accepted key_share offer names, and
                 // CR.server_selection_group_pinned records that policy in the
                 // representation; the runtime reads it back off the ClientHello
                 // metadata box.
                 CS.server_selected_kex_group selection == stored_client_hello_kex_group st0 /\
                 not (CS.server_selects_hybrid selection) /\
                 server_selection_absent
                   st0.CS.cs_model.CS.model_handshake /\
                 Some? selection.CS.server_key_share_private /\
                 Some?.v selection.CS.server_key_share_private ==
                   Ghost.reveal 'server_private_key_bytes)
  ensures connection_exactly c (selected_server_parameters_state st0 selection) **
          ArrPts.pts_to server_private_key 'server_private_key_bytes **
          pure (CS.legal_connection_delta
            st0
            {
              CS.delta_event =
                CS.ConnLocalEvent (CS.LocalSelectServerParameters selection);
              CS.delta_raw_sent = B.empty;
              CS.delta_raw_received = B.empty;
            }
            (selected_server_parameters_state st0 selection))

fn mark_sent_server_hello
  (c:connection_state)
  (raw:array U8.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (lsh:IM.server_hello)
  (#sh:erased GSH.serverHello)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to raw 'raw_bytes **
           ArrPts.pts_to fragment 'fragment_bytes **
           IM.is_valid_server_hello lsh sh **
           pure (B.length 'fragment_bytes == SZ.v fragment_len /\
                 Seq.equal
                   (Ghost.reveal 'fragment_bytes)
                   (W.serialize_handshake (M.ServerHello sh)) /\
                 SZ.v fragment_len <= max_server_hello_len /\
                 can_send_server_hello st0 sh (Ghost.reveal 'raw_bytes))
  ensures connection_exactly
            c
            (sent_server_hello_state st0 sh (Ghost.reveal 'raw_bytes)) **
          ArrPts.pts_to raw 'raw_bytes **
          ArrPts.pts_to fragment 'fragment_bytes

fn mark_sent_encrypted_extensions
  (c:connection_state)
  (raw:array U8.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (lee:IM.encrypted_extensions)
  (#ee:erased GEE.encryptedExtensions)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
          ArrPts.pts_to raw 'raw_bytes **
          ArrPts.pts_to fragment 'fragment_bytes **
          IM.is_valid_encrypted_extensions lee ee **
          pure (B.length 'fragment_bytes == SZ.v fragment_len /\
                Seq.equal
                  (Ghost.reveal 'fragment_bytes)
                  (W.serialize_handshake (M.EncryptedExtensions ee)) /\
                can_send_encrypted_extensions st0 ee (Ghost.reveal 'raw_bytes))
  ensures connection_exactly
           c
           (sent_encrypted_extensions_state st0 ee (Ghost.reveal 'raw_bytes)) **
          ArrPts.pts_to raw 'raw_bytes **
          ArrPts.pts_to fragment 'fragment_bytes

fn mark_sent_certificate
  (c:connection_state)
  (raw:array U8.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (lcert:IM.certificate_msg)
  (#cert:erased GCert.certificate)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to raw 'raw_bytes **
           ArrPts.pts_to fragment 'fragment_bytes **
           IM.is_valid_certificate_msg lcert cert **
           pure (B.length 'fragment_bytes == SZ.v fragment_len /\
                 Seq.equal
                   (Ghost.reveal 'fragment_bytes)
                   (W.serialize_handshake (M.Certificate cert)) /\
                 st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der == None /\
                 Sem.certificate_entries (Ghost.reveal cert) <> [] /\
                 can_send_certificate st0 cert (Ghost.reveal 'raw_bytes))
  ensures connection_exactly
            c
            (sent_certificate_state st0 cert (Ghost.reveal 'raw_bytes)) **
          ArrPts.pts_to raw 'raw_bytes **
          ArrPts.pts_to fragment 'fragment_bytes **
          pure (match Sem.certificate_entries (Ghost.reveal cert) with
                | leaf :: _ ->
                  (sent_certificate_state st0 cert (Ghost.reveal 'raw_bytes)).
                    CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der ==
                    Some leaf
                | [] -> False)

fn mark_signed_certificate_verify
  (c:connection_state)
  (lcv:IM.certificate_verify)
  (#cv:erased GCV.certificateVerify)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           IM.is_valid_certificate_verify lcv cv **
           pure (can_sign_certificate_verify st0 cv)
  ensures connection_exactly
            c
            (signed_certificate_verify_state st0 cv) **
          pure ((signed_certificate_verify_state st0 cv).
                  CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input ==
                Some
                  (H.certificate_verify_input
                    (Tr.hash st0.CS.cs_model.CS.model_handshake.CS.hs_transcript)))

fn mark_sent_certificate_verify
  (c:connection_state)
  (raw:array U8.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (#cv:erased GCV.certificateVerify)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to raw 'raw_bytes **
           ArrPts.pts_to fragment 'fragment_bytes **
           pure (B.length 'fragment_bytes == SZ.v fragment_len /\
                 Seq.equal
                   (Ghost.reveal 'fragment_bytes)
                   (W.serialize_handshake (M.CertificateVerify cv)) /\
                 can_send_certificate_verify st0 cv (Ghost.reveal 'raw_bytes))
  ensures connection_exactly
            c
            (sent_certificate_verify_state st0 cv (Ghost.reveal 'raw_bytes)) **
          ArrPts.pts_to raw 'raw_bytes **
          ArrPts.pts_to fragment 'fragment_bytes

fn serialize_stored_certificate_verify_fragment
  (c:connection_state)
  (#cv:erased GCV.certificateVerify)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
          ArrPts.pts_to fragment 'old_fragment_bytes **
          pure (B.length 'old_fragment_bytes == SZ.v fragment_len /\
                st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify ==
                  Some (Ghost.reveal cv) /\
                SZ.v fragment_len ==
                  B.length (W.serialize_handshake
                    (M.CertificateVerify (Ghost.reveal cv))))
  returns written_fragment:(n:SZ.t{SZ.v n <= SZ.v fragment_len})
  ensures exists* fragment_bytes.
          connection_exactly c st0 **
          ArrPts.pts_to fragment fragment_bytes **
          pure (B.length fragment_bytes == SZ.v fragment_len /\
                SZ.v written_fragment == SZ.v fragment_len /\
                Seq.equal
                  fragment_bytes
                  (W.serialize_handshake
                    (M.CertificateVerify (Ghost.reveal cv))))

fn mark_sent_server_finished
  (c:connection_state)
  (raw:array U8.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (lfin:IM.finished)
  (#fin:erased GFin.finished)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to raw 'raw_bytes **
           ArrPts.pts_to fragment 'fragment_bytes **
           IM.is_valid_finished lfin fin **
           pure (B.length 'fragment_bytes == SZ.v fragment_len /\
                 Seq.equal
                   (Ghost.reveal 'fragment_bytes)
                   (W.serialize_handshake (M.Finished fin)) /\
                 can_send_server_finished st0 fin (Ghost.reveal 'raw_bytes))
  ensures connection_exactly
            c
            (sent_server_finished_state st0 fin (Ghost.reveal 'raw_bytes)) **
          ArrPts.pts_to raw 'raw_bytes **
          ArrPts.pts_to fragment 'fragment_bytes

let client_hello_ready (st:CS.connection_state) (network_len:nat) : prop =
  st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsStarted /\
  st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  st.CS.cs_model.CS.model_handshake.CS.hs_client_hello == None /\
  B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript <= max_transcript_len - max_client_hello_len /\
  1766 <= network_len /\
  (match st.CS.cs_model.CS.model_handshake.CS.hs_start with
   | Some start -> valid_start start
   | None -> False)

fn try_send_client_hello
  (c:connection_state)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to network_out 'old_network_out **
           pure (B.length 'old_network_out == SZ.v network_out_len)
  returns written: option (n:SZ.t{SZ.v n <= SZ.v network_out_len})
  ensures pure (Some? written <==> client_hello_ready st0 (SZ.v network_out_len)) **
          (match written with
           | Some n ->
             exists* ch raw_sent network_out_bytes.
               connection_exactly c (sent_client_hello_state st0 ch raw_sent) **
               ArrPts.pts_to network_out network_out_bytes **
               pure (B.length network_out_bytes == SZ.v network_out_len /\
                     5 <= SZ.v n /\
                     SZ.v n <= B.length network_out_bytes /\
                     (match st0.CS.cs_model.CS.model_handshake.CS.hs_start with
                      | Some start -> valid_start start /\ ch == client_hello_of_start start
                      | None -> False) /\
                     can_send_client_hello st0 ch raw_sent /\
                     Seq.equal raw_sent (CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ClientHello ch))) /\
                     W.parse_record (Seq.slice network_out_bytes 0 (SZ.v n)) ==
                       Some
                         (T.Handshake,
                          W.serialize_handshake (M.ClientHello ch),
                          SZ.v n) /\
                     Seq.equal raw_sent (Seq.slice network_out_bytes 0 (SZ.v n)))
           | None ->
             connection_exactly c st0 **
             ArrPts.pts_to network_out 'old_network_out)

fn derive_shared_secret_from_bytes
  (c:connection_state)
  (shared_src:array U8.t)
  (#shared:erased TLS13.Crypto.Spec.x25519_shared_secret)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to shared_src shared **
           pure (B.length (Ghost.reveal shared) == 32 /\
                CS.legal_event
                  st0.CS.cs_model
                  (CS.ConnLocalEvent
                    (CS.LocalDeriveSharedSecret (Ghost.reveal shared))))
  ensures connection_exactly
           c
           (derived_shared_secret_state st0 (Ghost.reveal shared)) **
          ArrPts.pts_to shared_src shared **
          pure (CS.legal_connection_delta
           st0
           {
             CS.delta_event =
               CS.ConnLocalEvent
                 (CS.LocalDeriveSharedSecret (Ghost.reveal shared));
             CS.delta_raw_sent = B.empty;
             CS.delta_raw_received = B.empty;
           }
           (derived_shared_secret_state st0 (Ghost.reveal shared)))

(* [derive_shared_secret_from_bytes] at the 64-byte X25519MLKEM768 width. *)
fn derive_shared_secret_64_from_bytes
  (c:connection_state)
  (shared_src:array U8.t)
  (#shared:erased TLS13.Crypto.Spec.kex_shared_secret_any)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to shared_src shared **
           pure (B.length (Ghost.reveal shared) == 64 /\
                 CS.legal_event
                   st0.CS.cs_model
                   (CS.ConnLocalEvent
                     (CS.LocalDeriveSharedSecret (Ghost.reveal shared))))
  ensures connection_exactly
            c
            (derived_shared_secret_state st0 (Ghost.reveal shared)) **
          ArrPts.pts_to shared_src shared **
          pure (CS.legal_connection_delta
            st0
            {
              CS.delta_event =
                CS.ConnLocalEvent
                  (CS.LocalDeriveSharedSecret (Ghost.reveal shared));
              CS.delta_raw_sent = B.empty;
              CS.delta_raw_received = B.empty;
            }
            (derived_shared_secret_state st0 (Ghost.reveal shared)))

fn install_server_handshake_write_traffic_keys_from_material
  (c:connection_state)
  (traffic_secret_src:array U8.t)
  (traffic_key_src:array U8.t)
  (traffic_iv_src:array U8.t)
  (#material:erased CS.traffic_key_material)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
           ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
           ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
           pure (CS.legal_event
            st0.CS.cs_model
            (CS.ConnLocalEvent
              (CS.LocalInstallTrafficKeysForRole {
                CS.install_role = CS.ServerEndpoint;
                CS.install_payload = {
                  CS.install_epoch = CS.TrafficHandshake;
                  CS.install_direction = CS.TrafficWrite;
                  CS.install_material = Ghost.reveal material;
                };
              })))
  ensures connection_exactly
           c
           (installed_traffic_keys_for_role_state st0 {
             CS.install_role = CS.ServerEndpoint;
             CS.install_payload = {
               CS.install_epoch = CS.TrafficHandshake;
               CS.install_direction = CS.TrafficWrite;
               CS.install_material = Ghost.reveal material;
             };
           }) **
          ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
          ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
          ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
          pure (CS.legal_connection_delta
           st0
           {
             CS.delta_event =
               CS.ConnLocalEvent
                 (CS.LocalInstallTrafficKeysForRole {
                   CS.install_role = CS.ServerEndpoint;
                   CS.install_payload = {
                     CS.install_epoch = CS.TrafficHandshake;
                     CS.install_direction = CS.TrafficWrite;
                     CS.install_material = Ghost.reveal material;
                   };
                 });
             CS.delta_raw_sent = B.empty;
             CS.delta_raw_received = B.empty;
           }
           (installed_traffic_keys_for_role_state st0 {
             CS.install_role = CS.ServerEndpoint;
             CS.install_payload = {
               CS.install_epoch = CS.TrafficHandshake;
               CS.install_direction = CS.TrafficWrite;
               CS.install_material = Ghost.reveal material;
             };
           }))

fn install_client_handshake_read_traffic_keys_from_material
  (c:connection_state)
  (traffic_secret_src:array U8.t)
  (traffic_key_src:array U8.t)
  (traffic_iv_src:array U8.t)
  (#material:erased CS.traffic_key_material)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
           ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
           ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
           pure (CS.legal_event
            st0.CS.cs_model
            (CS.ConnLocalEvent
              (CS.LocalInstallTrafficKeysForRole {
                CS.install_role = CS.ServerEndpoint;
                CS.install_payload = {
                  CS.install_epoch = CS.TrafficHandshake;
                  CS.install_direction = CS.TrafficRead;
                  CS.install_material = Ghost.reveal material;
                };
              })))
  ensures connection_exactly
           c
           (installed_traffic_keys_for_role_state st0 {
             CS.install_role = CS.ServerEndpoint;
             CS.install_payload = {
               CS.install_epoch = CS.TrafficHandshake;
               CS.install_direction = CS.TrafficRead;
               CS.install_material = Ghost.reveal material;
             };
           }) **
          ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
          ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
          ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
          pure (CS.legal_connection_delta
           st0
           {
             CS.delta_event =
               CS.ConnLocalEvent
                 (CS.LocalInstallTrafficKeysForRole {
                   CS.install_role = CS.ServerEndpoint;
                   CS.install_payload = {
                     CS.install_epoch = CS.TrafficHandshake;
                     CS.install_direction = CS.TrafficRead;
                     CS.install_material = Ghost.reveal material;
                   };
                 });
             CS.delta_raw_sent = B.empty;
             CS.delta_raw_received = B.empty;
           }
           (installed_traffic_keys_for_role_state st0 {
             CS.install_role = CS.ServerEndpoint;
             CS.install_payload = {
               CS.install_epoch = CS.TrafficHandshake;
               CS.install_direction = CS.TrafficRead;
               CS.install_material = Ghost.reveal material;
             };
           }))

fn install_server_application_write_traffic_keys_from_material
  (c:connection_state)
  (traffic_secret_src:array U8.t)
  (traffic_key_src:array U8.t)
  (traffic_iv_src:array U8.t)
  (#material:erased CS.traffic_key_material)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
           ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
           ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
           pure (CS.legal_event
            st0.CS.cs_model
            (CS.ConnLocalEvent
              (CS.LocalInstallTrafficKeysForRole {
                CS.install_role = CS.ServerEndpoint;
                CS.install_payload = {
                  CS.install_epoch = CS.TrafficApplication;
                  CS.install_direction = CS.TrafficWrite;
                  CS.install_material = Ghost.reveal material;
                };
              })))
  ensures connection_exactly
           c
           (installed_traffic_keys_for_role_state st0 {
            CS.install_role = CS.ServerEndpoint;
            CS.install_payload = {
              CS.install_epoch = CS.TrafficApplication;
              CS.install_direction = CS.TrafficWrite;
              CS.install_material = Ghost.reveal material;
            };
           }) **
          ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
          ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
          ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
          pure (CS.legal_connection_delta
           st0
           {
             CS.delta_event =
               CS.ConnLocalEvent
                 (CS.LocalInstallTrafficKeysForRole {
                   CS.install_role = CS.ServerEndpoint;
                   CS.install_payload = {
                     CS.install_epoch = CS.TrafficApplication;
                     CS.install_direction = CS.TrafficWrite;
                     CS.install_material = Ghost.reveal material;
                   };
                 });
             CS.delta_raw_sent = B.empty;
             CS.delta_raw_received = B.empty;
           }
           (installed_traffic_keys_for_role_state st0 {
             CS.install_role = CS.ServerEndpoint;
             CS.install_payload = {
               CS.install_epoch = CS.TrafficApplication;
               CS.install_direction = CS.TrafficWrite;
               CS.install_material = Ghost.reveal material;
             };
           }))

fn install_client_application_read_traffic_keys_from_material
  (c:connection_state)
  (traffic_secret_src:array U8.t)
  (traffic_key_src:array U8.t)
  (traffic_iv_src:array U8.t)
  (#material:erased CS.traffic_key_material)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
           ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
           ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
           pure (CS.legal_event
            st0.CS.cs_model
            (CS.ConnLocalEvent
              (CS.LocalInstallTrafficKeysForRole {
                CS.install_role = CS.ServerEndpoint;
                CS.install_payload = {
                  CS.install_epoch = CS.TrafficApplication;
                  CS.install_direction = CS.TrafficRead;
                  CS.install_material = Ghost.reveal material;
                };
              })))
  ensures connection_exactly
           c
           (installed_traffic_keys_for_role_state st0 {
            CS.install_role = CS.ServerEndpoint;
            CS.install_payload = {
              CS.install_epoch = CS.TrafficApplication;
              CS.install_direction = CS.TrafficRead;
              CS.install_material = Ghost.reveal material;
            };
           }) **
          ArrPts.pts_to traffic_secret_src material.CS.traffic_secret **
          ArrPts.pts_to traffic_key_src (TLS13.Crypto.Spec.pad_key_32 material.CS.traffic_key) **
          ArrPts.pts_to traffic_iv_src material.CS.traffic_iv **
          pure (CS.legal_connection_delta
           st0
           {
             CS.delta_event =
               CS.ConnLocalEvent
                 (CS.LocalInstallTrafficKeysForRole {
                   CS.install_role = CS.ServerEndpoint;
                   CS.install_payload = {
                     CS.install_epoch = CS.TrafficApplication;
                     CS.install_direction = CS.TrafficRead;
                     CS.install_material = Ghost.reveal material;
                   };
                 });
             CS.delta_raw_sent = B.empty;
             CS.delta_raw_received = B.empty;
           }
           (installed_traffic_keys_for_role_state st0 {
             CS.install_role = CS.ServerEndpoint;
             CS.install_payload = {
               CS.install_epoch = CS.TrafficApplication;
               CS.install_direction = CS.TrafficRead;
               CS.install_material = Ghost.reveal material;
             };
           }))

fn derive_and_install_server_application_write_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsServerFinishedSent /\
                st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                Some?
                  st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret)
  ensures exists* material.
           connection_exactly c
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficApplication;
                 CS.install_direction = CS.TrafficWrite;
                 CS.install_material = material;
               };
             }) **
           pure (CS.legal_connection_delta
             st0
             {
               CS.delta_event =
                 CS.ConnLocalEvent
                   (CS.LocalInstallTrafficKeysForRole {
                     CS.install_role = CS.ServerEndpoint;
                     CS.install_payload = {
                       CS.install_epoch = CS.TrafficApplication;
                       CS.install_direction = CS.TrafficWrite;
                       CS.install_material = material;
                     };
                   });
               CS.delta_raw_sent = B.empty;
               CS.delta_raw_received = B.empty;
             }
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficApplication;
                 CS.install_direction = CS.TrafficWrite;
                 CS.install_material = material;
               };
             }))

fn derive_and_install_client_application_read_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsClientFinishedReceived /\
                st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                Some?
                  st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret)
  ensures exists* material.
           connection_exactly c
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficApplication;
                 CS.install_direction = CS.TrafficRead;
                 CS.install_material = material;
               };
             }) **
           pure (CS.legal_connection_delta
             st0
             {
               CS.delta_event =
                 CS.ConnLocalEvent
                   (CS.LocalInstallTrafficKeysForRole {
                     CS.install_role = CS.ServerEndpoint;
                     CS.install_payload = {
                       CS.install_epoch = CS.TrafficApplication;
                       CS.install_direction = CS.TrafficRead;
                       CS.install_material = material;
                     };
                   });
               CS.delta_raw_sent = B.empty;
               CS.delta_raw_received = B.empty;
             }
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficApplication;
                 CS.install_direction = CS.TrafficRead;
                 CS.install_material = material;
               };
             }))

fn derive_and_install_server_handshake_write_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsServerHelloSent /\
                st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                Some?
                  st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret)
  ensures exists* material.
           connection_exactly c
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficHandshake;
                 CS.install_direction = CS.TrafficWrite;
                 CS.install_material = material;
               };
             }) **
           pure (CS.legal_connection_delta
             st0
             {
               CS.delta_event =
                 CS.ConnLocalEvent
                   (CS.LocalInstallTrafficKeysForRole {
                     CS.install_role = CS.ServerEndpoint;
                     CS.install_payload = {
                       CS.install_epoch = CS.TrafficHandshake;
                       CS.install_direction = CS.TrafficWrite;
                       CS.install_material = material;
                     };
                   });
               CS.delta_raw_sent = B.empty;
               CS.delta_raw_received = B.empty;
             }
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficHandshake;
                 CS.install_direction = CS.TrafficWrite;
                 CS.install_material = material;
               };
             }))

fn derive_and_install_client_handshake_read_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           pure (st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsServerHelloSent /\
                st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                Some?
                  st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret)
  ensures exists* material.
            connection_exactly c
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficHandshake;
                 CS.install_direction = CS.TrafficRead;
                 CS.install_material = material;
               };
             }) **
            pure (CS.legal_connection_delta
             st0
             {
               CS.delta_event =
                 CS.ConnLocalEvent
                   (CS.LocalInstallTrafficKeysForRole {
                     CS.install_role = CS.ServerEndpoint;
                     CS.install_payload = {
                       CS.install_epoch = CS.TrafficHandshake;
                       CS.install_direction = CS.TrafficRead;
                       CS.install_material = material;
                     };
                   });
               CS.delta_raw_sent = B.empty;
               CS.delta_raw_received = B.empty;
             }
             (installed_traffic_keys_for_role_state st0 {
               CS.install_role = CS.ServerEndpoint;
               CS.install_payload = {
                 CS.install_epoch = CS.TrafficHandshake;
                 CS.install_direction = CS.TrafficRead;
                 CS.install_material = material;
               };
             }))

let client_dh_derivable (st:CS.connection_state) : GTot prop =
  st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
  st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
  st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret == None /\
  (match st.CS.cs_model.CS.model_handshake.CS.hs_start,
         st.CS.cs_model.CS.model_handshake.CS.hs_server_hello with
   | Some start, Some hello ->
     (match CS.server_hello_kex hello with
      | Some (| group,peer |) ->
        (match CS.start_kex_private start group with
         | Some seed -> Some? (CryptoSpec.kex_shared group seed peer)
         | None -> False)
      | None -> False)
   | _ -> False)

fn try_derive_shared_secret
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0
  returns ok: bool
  ensures (if ok then
             exists* shared.
               connection_exactly c (derived_shared_secret_state st0 shared) **
               pure (CS.legal_connection_delta
                 st0
                 {
                   CS.delta_event = CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared);
                   CS.delta_raw_sent = B.empty;
                   CS.delta_raw_received = B.empty;
                 }
                 (derived_shared_secret_state st0 shared))
           else
             connection_exactly c st0) **
          pure (client_dh_derivable st0 ==> ok)

let server_dh_derivable (st:CS.connection_state) (private_key:B.bytes) : GTot prop =
  let group = stored_client_hello_kex_group st in
  (match st.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
   | Some hello ->
     (match CS.client_hello_kex hello group with
      | Some peer -> Some? (CryptoSpec.kex_shared group private_key peer)
      | None -> False)
   | None -> False)

let server_x25519_derivable (st:CS.connection_state) (private_key:B.bytes) : GTot prop =
  stored_client_hello_kex_group st == CryptoSpec.KexX25519 /\ server_dh_derivable st private_key

fn try_derive_server_shared_secret_from_private_array
  (c:connection_state)
  (server_private_key:array U8.t)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0 **
           ArrPts.pts_to server_private_key 'server_private_key_bytes **
           pure (B.length 'server_private_key_bytes == 32 /\
                 st0.CS.cs_model.CS.model_config.CS.config_role ==
                   CS.ServerEndpoint /\
                 st0.CS.cs_model.CS.model_control ==
                   CS.ControlHandshaking CS.HsClientHelloReceived /\
                 st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret ==
                   None /\
                 Some? st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
                 (match st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
                  | Some selection ->
                    CS.server_selection_key_share_consistent selection /\
                    (* The ECDH is group-parametric in both the code and the
                       specification (G2 stage S6.8d): the body reads the
                       negotiated group off the client_hello_kex_group metadata
                       box and dispatches through KEX.kex_shared_split_runtime,
                       and this precondition -- and hence the postcondition
                       below -- names that same group rather than X25519.  The
                       group is pinned to the stored ClientHello's accepted
                       key_share offer, which is what the whole thread up
                       through Server.Keys, Server, the two drivers and the
                       canonical-protocol lemmas that discharge
                       server_local_event_input_ready now carries. *)
                    CS.server_selected_kex_group selection == stored_client_hello_kex_group st0 /\
                    st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello ==
                      Some selection.CS.server_selected_client_hello /\
                    Some? selection.CS.server_key_share_private /\
                    Some?.v selection.CS.server_key_share_private ==
                      Ghost.reveal 'server_private_key_bytes
                  | None -> False))
  returns ok: bool
  ensures (if ok then
             exists* (shared:TLS13.Crypto.Spec.x25519_shared_secret).
               connection_exactly c (derived_shared_secret_state st0 shared) **
               ArrPts.pts_to server_private_key 'server_private_key_bytes **
               pure ((match st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
                      | Some selection ->
                        (match CS.client_hello_kex
                                 selection.CS.server_selected_client_hello
                                 (CS.server_selected_kex_group selection) with
                         | Some k ->
                           TLS13.Crypto.Spec.kex_shared
                             (CS.server_selected_kex_group selection)
                             (Ghost.reveal 'server_private_key_bytes)
                             k == Some shared
                         | None -> False)
                      | None -> False) /\
                     CS.legal_connection_delta
                       st0
                       {
                         CS.delta_event =
                           CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared);
                         CS.delta_raw_sent = B.empty;
                         CS.delta_raw_received = B.empty;
                       }
                       (derived_shared_secret_state st0 shared))
           else
             connection_exactly c st0 **
             ArrPts.pts_to server_private_key 'server_private_key_bytes) **
           pure (server_dh_derivable st0 (Ghost.reveal 'server_private_key_bytes) ==> ok)

fn try_install_client_handshake_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0
  returns ok: bool
  ensures pure (ok <==>
            st0.CS.cs_model.CS.model_control ==
              CS.ControlHandshaking CS.HsServerHelloReceived /\
            st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
            Some? st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret) **
          (if ok then
             exists* material.
               connection_exactly c
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficHandshake;
                   CS.install_direction = CS.TrafficWrite;
                   CS.install_material = material;
                 }) **
               pure (CS.legal_connection_delta
                 st0
                 {
                   CS.delta_event =
                     CS.ConnLocalEvent
                       (CS.LocalInstallTrafficKeys {
                         CS.install_epoch = CS.TrafficHandshake;
                         CS.install_direction = CS.TrafficWrite;
                         CS.install_material = material;
                       });
                   CS.delta_raw_sent = B.empty;
                   CS.delta_raw_received = B.empty;
                 }
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficHandshake;
                   CS.install_direction = CS.TrafficWrite;
                   CS.install_material = material;
                 }))
           else
             connection_exactly c st0)

fn try_install_server_handshake_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0
  returns ok: bool
  ensures pure (ok <==>
            st0.CS.cs_model.CS.model_control ==
              CS.ControlHandshaking CS.HsServerHelloReceived /\
            st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
            Some? st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret) **
          (if ok then
             exists* material.
               connection_exactly c
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficHandshake;
                   CS.install_direction = CS.TrafficRead;
                   CS.install_material = material;
                 }) **
               pure (CS.legal_connection_delta
                 st0
                 {
                   CS.delta_event =
                     CS.ConnLocalEvent
                       (CS.LocalInstallTrafficKeys {
                         CS.install_epoch = CS.TrafficHandshake;
                         CS.install_direction = CS.TrafficRead;
                         CS.install_material = material;
                       });
                   CS.delta_raw_sent = B.empty;
                   CS.delta_raw_received = B.empty;
                 }
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficHandshake;
                   CS.install_direction = CS.TrafficRead;
                   CS.install_material = material;
                 }))
           else
             connection_exactly c st0)

fn try_install_client_application_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0
  returns ok: bool
  ensures pure (ok <==>
            st0.CS.cs_model.CS.model_control ==
              CS.ControlHandshaking CS.HsServerFinishedVerified /\
            st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
            Some? st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret) **
          (if ok then
             exists* material.
               connection_exactly c
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficApplication;
                   CS.install_direction = CS.TrafficWrite;
                   CS.install_material = material;
                 }) **
               pure (CS.legal_connection_delta
                 st0
                 {
                   CS.delta_event =
                     CS.ConnLocalEvent
                       (CS.LocalInstallTrafficKeys {
                         CS.install_epoch = CS.TrafficApplication;
                         CS.install_direction = CS.TrafficWrite;
                         CS.install_material = material;
                       });
                   CS.delta_raw_sent = B.empty;
                   CS.delta_raw_received = B.empty;
                 }
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficApplication;
                   CS.install_direction = CS.TrafficWrite;
                   CS.install_material = material;
                 }))
           else
             connection_exactly c st0)

fn try_install_server_application_traffic_keys
  (c:connection_state)
  (#st0:erased CS.connection_state)
  requires connection_exactly c st0
  returns ok: bool
  ensures pure (ok <==>
            st0.CS.cs_model.CS.model_control ==
              CS.ControlHandshaking CS.HsServerFinishedVerified /\
            st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
            Some? st0.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_master_secret) **
          (if ok then
             exists* material.
               connection_exactly c
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficApplication;
                   CS.install_direction = CS.TrafficRead;
                   CS.install_material = material;
                 }) **
               pure (CS.legal_connection_delta
                 st0
                 {
                   CS.delta_event =
                     CS.ConnLocalEvent
                       (CS.LocalInstallTrafficKeys {
                         CS.install_epoch = CS.TrafficApplication;
                         CS.install_direction = CS.TrafficRead;
                         CS.install_material = material;
                       });
                   CS.delta_raw_sent = B.empty;
                   CS.delta_raw_received = B.empty;
                 }
                 (installed_traffic_keys_state st0 {
                   CS.install_epoch = CS.TrafficApplication;
                   CS.install_direction = CS.TrafficRead;
                   CS.install_material = material;
                 }))
           else
             connection_exactly c st0)
