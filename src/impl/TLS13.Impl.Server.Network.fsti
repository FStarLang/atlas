module TLS13.Impl.Server.Network

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CR = TLS13.Impl.ConnectionState.Repr
module IM = TLS13.Impl.Messages
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module GCH = TLS13.Wire.Generated.ClientHello
module GFin = TLS13.Wire.Generated.Finished
module ST = TLS13.Impl.Server.Types
module Seq = FStar.Seq
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module W = TLS13.Wire.Spec
module DW = TLS13.Impl.Parser.DecoderWF
module T = TLS13.Types
module Q = TLS13.Impl.ConnectionState.Queries

type server = CR.connection_state

let connection_exactly (s:server) (st:CS.connection_state) : slprop =
  CR.connection_exactly s st

let awaiting_finished_result (st:CS.connection_state) (input:B.bytes)
  : GTot (ST.server_status & nat) =
  if W.record_prefix_incomplete input then (ST.NeedMoreInput, 0)
  else
    match DW.buffered_message st.CS.cs_model.CS.model_record.CS.record_read input with
    | None -> (ST.DecodeError, 0)
    | Some (consumed, message) ->
      match message with
      | M.TlsHandshake (M.Finished fin) ->
        if consumed <= B.length input then
          if CM.can_receive_client_finished st fin (Seq.slice input 0 consumed)
          then (ST.StepOk, consumed) else (ST.IllegalTransition, 0)
        else (ST.IllegalTransition, 0)
      | M.TlsChangeCipherSpec -> (ST.StepOk, consumed)
      | M.TlsAlert alert ->
        if alert = T.Close_notify then (ST.IllegalTransition, 0)
        else (ST.ConnectionFailed, consumed)
      | _ -> (ST.IllegalTransition, 0)

let client_hello_result (st after:CS.connection_state) (resp:ST.server_buffer_response) (input:B.bytes)
  : GTot prop =
  match DW.buffered_message st.CS.cs_model.CS.model_record.CS.record_read input with
  | Some (consumed, M.TlsHandshake (M.ClientHello ch)) ->
    resp.ST.response.ST.network_out_len == 0sz /\ resp.ST.response.ST.app_out_len == 0sz /\
    (resp.ST.response.ST.status == ST.StepOk <==>
      B.length (W.serialize_handshake (M.ClientHello ch)) <= Bounds.max_client_hello_len /\
      Q.client_hello_receive_ready st (B.length (W.serialize_handshake (M.ClientHello ch)))) /\
    (if resp.ST.response.ST.status = ST.StepOk then
       SZ.v resp.ST.consumed_len == consumed /\
       after == CM.received_client_hello_state st ch (Seq.slice input 0 consumed)
     else resp.ST.response.ST.status == ST.IllegalTransition /\ resp.ST.consumed_len == 0sz /\ after == st)
  | _ -> True

let hello_ready (st:CS.connection_state) (n:nat) : bool =
  st.cs_model.model_control = CS.ControlHandshaking CS.HsAwaitingClientHello &&
  st.cs_model.model_config.config_role = CS.ServerEndpoint && Some? st.cs_model.model_config.config_server &&
  None? st.cs_model.model_handshake.hs_client_hello && n <= Bounds.max_client_hello_len &&
  B.length st.cs_model.model_handshake.hs_transcript + n <= Bounds.max_transcript_len

let awaiting_hello_result (st:CS.connection_state) (input:B.bytes)
  : GTot (ST.server_status & nat & CS.connection_state) =
  if W.record_prefix_incomplete input then ST.NeedMoreInput,0,st else
  match DW.buffered_message st.cs_model.model_record.record_read input with
  | None -> ST.DecodeError,0,CM.local_fail_state st CM.tls_decode_error
  | Some (n,msg) ->
    if n > B.length input then ST.IllegalTransition,0,st else
    let raw = Seq.slice input 0 n in
    match msg with
    | M.TlsHandshake (M.ClientHello ch) ->
      let len = B.length (W.serialize_handshake (M.ClientHello ch)) in
      if hello_ready st len
      then ST.StepOk,n,CM.received_client_hello_state st ch raw else ST.IllegalTransition,0,st
    | M.TlsChangeCipherSpec -> ST.StepOk,n,CM.received_change_cipher_spec_state st raw
    | M.TlsAlert a -> if a = T.Close_notify then ST.IllegalTransition,0,st
      else ST.ConnectionFailed,n,CM.received_alert_failure_state st a raw
    | _ -> ST.IllegalTransition,0,st

[@@"opaque_to_smt"]
let decoded_input_result (st after:CS.connection_state) (resp:ST.server_buffer_response) (input:B.bytes)
  : GTot prop =
  client_hello_result st after resp input /\
  (st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello ==>
    awaiting_hello_result st input == (resp.response.status,SZ.v resp.consumed_len,after)) /\
  (match DW.buffered_message st.CS.cs_model.CS.model_record.CS.record_read input with
   | None -> True
   | Some (consumed, message) ->
     consumed <= B.length input /\
     (if consumed <= B.length input then
        CS.event_raw_delta_legal st.CS.cs_model
          (ST.received_message_event message) B.empty (Seq.slice input 0 consumed) /\
        ((resp.ST.response.ST.status == ST.StepOk \/ resp.ST.response.ST.status == ST.ConnectionFailed) ==>
          CS.legal_connection_delta st
            (ST.received_message_delta message (Seq.slice input 0 consumed)) after)
      else False)) /\
  (DW.buffered_message st.CS.cs_model.CS.model_record.CS.record_read input == None <==>
    (resp.ST.response.ST.status == ST.NeedMoreInput \/ resp.ST.response.ST.status == ST.DecodeError)) /\
  (st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsServerFinishedSent ==>
    (resp.ST.response.ST.status, SZ.v resp.ST.consumed_len) == awaiting_finished_result st input)

fn process_client_hello
  (s:server)
  (raw:array U8.t)
  (raw_len:SZ.t)
  (fragment:array U8.t)
  (fragment_len:SZ.t)
  (lch:IM.client_hello)
  (#ch:erased GCH.clientHello)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           pts_to raw 'raw_bytes **
           pts_to fragment 'fragment_bytes **
           IM.is_valid_client_hello lch ch **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'raw_bytes == SZ.v raw_len /\
                 B.length 'fragment_bytes == SZ.v fragment_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0 /\
                 'st0.CS.cs_model.CS.model_control ==
                  CS.ControlHandshaking CS.HsAwaitingClientHello /\
                 'st0.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint /\
                 Some? 'st0.CS.cs_model.CS.model_config.CS.config_server /\
                 SZ.v fragment_len <= Bounds.max_client_hello_len /\
                 Seq.equal
                  (Ghost.reveal 'fragment_bytes)
                  (TLS13.Wire.Spec.serialize_handshake (M.ClientHello ch)) /\
                 lch.IM.client_hello_has_server_name == CM.client_hello_has_sni ch /\
                 (lch.IM.client_hello_has_server_name ==>
                    CM.client_hello_server_name_len_for ch ==
                      lch.IM.client_hello_server_name_len) /\
                 CM.client_hello_cipher_suites_len_for ch ==
                  lch.IM.client_hello_cipher_suites_len /\
                 CM.client_hello_signature_schemes_len_for ch ==
                  lch.IM.client_hello_signature_schemes_len /\
                 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello == None /\
                 B.length 'st0.CS.cs_model.CS.model_handshake.CS.hs_transcript +
                  B.length (TLS13.Wire.Spec.serialize_handshake (M.ClientHello ch)) <=
                  Bounds.max_transcript_len /\
                 CS.legal_event
                  'st0.CS.cs_model
                  (CS.ConnNetworkEvent {
                    CL.message_direction = CL.Received;
                    CL.message_value = M.TlsHandshake (M.ClientHello ch);
                  }) /\
                 CS.event_raw_delta_legal
                  'st0.CS.cs_model
                  (CS.ConnNetworkEvent {
                    CL.message_direction = CL.Received;
                    CL.message_value = M.TlsHandshake (M.ClientHello ch);
                  })
                  B.empty
                  (Ghost.reveal 'raw_bytes))
  returns resp:ST.server_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          connection_exactly s st1 **
          pts_to raw 'raw_bytes **
          pts_to fragment 'fragment_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                st1 ==
                  CM.received_client_hello_state
                    'st0
                    (Ghost.reveal ch)
                    (Ghost.reveal 'raw_bytes) /\
                ST.server_network_event_end_to_end_correct
                  'st0
                  st1
                  resp
                  (M.TlsHandshake (M.ClientHello ch))
                  (Ghost.reveal 'raw_bytes)
                  network_out_bytes
                  app_out_bytes)

fn process_client_finished
  (s:server)
  (raw:array U8.t)
  (raw_len:SZ.t)
  (lfin:IM.finished)
  (#fin:erased GFin.finished)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           pts_to raw 'raw_bytes **
           IM.is_valid_finished lfin fin **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'raw_bytes == SZ.v raw_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0 /\
                 CM.can_receive_client_finished
                   'st0
                   (Ghost.reveal fin)
                   (Ghost.reveal 'raw_bytes) /\
                 TLS13.Spec.StateMachine.Canonical.received_event_nonempty_decode_projection
                   'st0.CS.cs_model
                   (ST.received_message_event
                     (M.TlsHandshake (M.Finished (Ghost.reveal fin))))
                   (Ghost.reveal 'raw_bytes))
  returns resp:ST.server_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          connection_exactly s st1 **
          pts_to raw 'raw_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                resp.ST.status == ST.StepOk /\
                st1 ==
                  CM.received_client_finished_state
                    'st0
                    (Ghost.reveal fin)
                    (Ghost.reveal 'raw_bytes) /\
                ST.server_network_event_end_to_end_correct
                  'st0
                  st1
                  resp
                  (M.TlsHandshake (M.Finished (Ghost.reveal fin)))
                  (Ghost.reveal 'raw_bytes)
                  network_out_bytes
                  app_out_bytes)

fn process_network_bytes
  (s:server)
  (raw:array U8.t)
  (raw_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires connection_exactly s 'st0 **
           pts_to raw 'raw_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'raw_bytes == SZ.v raw_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 ST.server_end_to_end_invariant 'st0)
  returns buffer_resp:ST.server_buffer_response
  ensures exists* st1 network_out_bytes app_out_bytes.
          connection_exactly s st1 **
          pts_to raw 'raw_bytes **
          pts_to network_out network_out_bytes **
          pts_to app_out app_out_bytes **
          pure (B.length network_out_bytes == SZ.v network_out_len /\
                B.length app_out_bytes == SZ.v app_out_len /\
                ST.server_network_bytes_end_to_end_correct
                  'st0
                  st1
                  buffer_resp
                  (Ghost.reveal 'raw_bytes)
                  network_out_bytes
                  app_out_bytes /\
                ST.server_network_consumed_input_projection
                   'st0
                   st1
                   buffer_resp
                   (Ghost.reveal 'raw_bytes)
                   network_out_bytes
                   app_out_bytes /\
                (buffer_resp.ST.response.ST.status == ST.NeedMoreInput <==>
                  W.record_prefix_incomplete (Ghost.reveal 'raw_bytes)) /\
                (DW.protected_input_rejected 'st0.CS.cs_model.CS.model_record.CS.record_read
                  (Ghost.reveal 'raw_bytes) ==> buffer_resp.ST.response.ST.status == ST.DecodeError) /\
                decoded_input_result 'st0 st1 buffer_resp (Ghost.reveal 'raw_bytes) /\
                (buffer_resp.ST.response.ST.status == ST.NeedMoreInput ==>
                  W.record_prefix_incomplete (Ghost.reveal 'raw_bytes) /\
                  W.parse_record_wire (Ghost.reveal 'raw_bytes) == None /\
                  Seq.equal network_out_bytes (Ghost.reveal 'old_network_out) /\
                  Seq.equal app_out_bytes (Ghost.reveal 'old_app_out)) /\
                (buffer_resp.ST.response.ST.status == ST.StepOk ==>
                  0 < SZ.v buffer_resp.ST.consumed_len))
