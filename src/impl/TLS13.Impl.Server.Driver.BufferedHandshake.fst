module TLS13.Impl.Server.Driver.BufferedHandshake

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CI = Common.ChannelImplementation
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CPI = Common.ProtocolImplementation
module CR = TLS13.Impl.ConnectionState.Repr
module CQ = TLS13.Impl.ConnectionState.Queries
module KEX = TLS13.KEX
module CS = TLS13.Spec.StateMachine
module CryptoSpec = TLS13.Crypto.Spec
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module LocalOutput = TLS13.Impl.Server.Driver.LocalOutput
module CPI = Common.ProtocolImplementation
module Mat = TLS13.Impl.Server.Material
module M = TLS13.Messages
module MR = Pulse.Lib.MonotonicGhostRef
module GR = Pulse.Lib.GhostReference
module RT = TLS13.Crypto.RandomTrace
module List = FStar.List.Tot
module ID = FStar.IndefiniteDescription
module SP = TLS13.Impl.Server.CanonicalProtocol
module S = TLS13.Impl.Server
module SSetup = TLS13.Impl.Server.Setup
module Seq = FStar.Seq
module SS = TLS13.Impl.Server.Send
module ST = TLS13.Impl.Server.Types
module Sig = TLS13.Impl.Server.SignaturePreservation
module SZ = FStar.SizeT
module T = TLS13.Types
module U8 = FStar.UInt8
module V = Pulse.Lib.Vec
module W = TLS13.Wire.Spec
module GSHbody = TLS13.Wire.Generated.ServerHello_body
module GNG = TLS13.Wire.Generated.NamedGroup
module KX = TLS13.Crypto.Kex.Spec
module SK = TLS13.Impl.Server.Keys
module SerH = TLS13.Impl.Serializer.Handshake
module H = TLS13.Handshake.Spec

ghost fn retain_state_consistency (d:DS.buffered_driver)
  requires DS.buffered_driver_indexed d 'st 'chain 'identity 'buffered 'buffered_len
    'model 'received 'committed 'sent
  ensures DS.buffered_driver_indexed d 'st 'chain 'identity 'buffered 'buffered_len
    'model 'received 'committed 'sent **
    pure (TLS13.Spec.StateMachine.Reachability.connection_state_consistent 'st)
{
  unfold (DS.buffered_driver_indexed d 'st 'chain 'identity 'buffered 'buffered_len
    'model 'received 'committed 'sent);
  rewrite (S.connection_exactly d.DS.buffered_driver_server 'st)
    as (CR.connection_exactly d.DS.buffered_driver_server 'st);
  unfold (CR.connection_exactly d.DS.buffered_driver_server 'st);
  fold (CR.connection_exactly d.DS.buffered_driver_server 'st);
  rewrite (CR.connection_exactly d.DS.buffered_driver_server 'st)
    as (S.connection_exactly d.DS.buffered_driver_server 'st);
  fold (DS.buffered_driver_indexed d 'st 'chain 'identity 'buffered 'buffered_len
    'model 'received 'committed 'sent);
}

ghost fn close_snapshot_flight
  (d:DS.buffered_driver) (#output:flight_output)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (result:server_flight_result)
  requires MR.snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history 'received
      (B.append before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix output.network output.written))) **
    pure (flight_output_correct before after result output)
  ensures flight_observation d before after result
{
  let sent = B.append before.CS.cs_wire_log.CL.raw_sent
    (CPI.output_prefix output.network output.written);
  FStar.Classical.exists_intro
    (fun (observed:flight_output) ->
      flight_output_correct before after result observed /\
      sent == B.append before.CS.cs_wire_log.CL.raw_sent
        (CPI.output_prefix observed.network observed.written))
    output;
  fold (flight_observation d before after result);
}

ghost fn observe_flight (d:DS.buffered_driver) (result:server_flight_result)
  requires current_flight d 'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result
  ensures flight_observation d 'before 'after result **
    Interrupted.after_write (result <> ServerFlightTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len
{
  unfold (current_flight d 'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result);
  with output. _;
  Interrupted.observe_sent d (result <> ServerFlightTransportFailed);
  close_snapshot_flight d #output #'before #'after result;
}

ghost fn forget_flight_input_indices (d:DS.buffered_driver) (result:server_flight_result)
  requires current_flight_indexed d 'model 'received 'committed
    'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result
  ensures current_flight d 'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result
{
  unfold (current_flight_indexed d 'model 'received 'committed
    'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result);
  with output. _;
  Interrupted.package_write_sent d (result <> ServerFlightTransportFailed);
  fold (current_flight d 'before 'after 'certificate_chain 'identity 'buffered 'buffered_len result)
}

ghost fn close_flight_output_indexed
  (d:DS.buffered_driver) (#output:flight_output)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (result:server_flight_result)
  requires Interrupted.settled_indexed (result <> ServerFlightTransportFailed)
    d after 'certificate_chain 'identity 'buffered 'buffered_len
    'model 'received 'committed
    (B.append before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix output.network output.written)) **
    pure (flight_output_correct before after result output)
  ensures current_flight_indexed d 'model 'received 'committed
    before after 'certificate_chain 'identity 'buffered 'buffered_len result
{
  introduce exists* (observed:flight_output).
    Interrupted.settled_indexed (result <> ServerFlightTransportFailed)
      d after 'certificate_chain 'identity 'buffered 'buffered_len
      'model 'received 'committed
      (B.append before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix observed.network observed.written)) **
    pure (flight_output_correct before after result observed)
    with output;
  fold (current_flight_indexed d 'model 'received 'committed
    before after 'certificate_chain 'identity 'buffered 'buffered_len result);
}

ghost fn record_flight_output_indexed
  (d:DS.buffered_driver)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#network:B.bytes) (#application:B.bytes) (#payload:B.bytes)
  (result:BN.local_write_result) (status:server_flight_result)
  requires Interrupted.settled_indexed
    (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
    d after 'certificate_chain 'identity 'buffered 'buffered_len
    'model 'received 'committed
    (B.append middle.CS.cs_wire_log.CL.raw_sent
      (CPI.output_prefix network result.BN.local_write_written)) **
    pure (status == (if SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len
                    then ServerFlightOk else ServerFlightTransportFailed) /\
      before.CS.cs_wire_log.CL.raw_sent == middle.CS.cs_wire_log.CL.raw_sent /\
      SZ.v result.BN.local_write_written <= SZ.v result.BN.local_write_resp.ST.network_out_len /\
      SZ.v result.BN.local_write_resp.ST.network_out_len <= B.length network /\
      ST.server_local_event_end_to_end_correct middle after result.BN.local_write_resp
        ST.LocalSendServerHello payload network application)
  ensures current_flight_indexed d 'model 'received 'committed
    before after 'certificate_chain 'identity 'buffered 'buffered_len status
{
  DS.lemma_local_event_wire_lengths middle after result.BN.local_write_resp
    ST.LocalSendServerHello payload network application;
  let output = { network = network; requested = result.BN.local_write_resp.ST.network_out_len;
    written = result.BN.local_write_written };
  rewrite (Interrupted.settled_indexed
    (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
    d after 'certificate_chain 'identity 'buffered 'buffered_len
    'model 'received 'committed
    (B.append middle.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network result.BN.local_write_written)))
    as (Interrupted.settled_indexed (status <> ServerFlightTransportFailed)
      d after 'certificate_chain 'identity 'buffered 'buffered_len
      'model 'received 'committed
      (B.append before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix output.network output.written)));
  close_flight_output_indexed d #output #before #after status;
}

ghost fn empty_flight_output_indexed
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (result:server_flight_result)
  requires DS.buffered_driver_indexed d after 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (after.CS.cs_wire_log.CL.raw_sent == before.CS.cs_wire_log.CL.raw_sent /\
      result <> ServerFlightOk /\ result <> ServerFlightTransportFailed)
  ensures current_flight_indexed d 'model 'received 'committed
    before after 'certificate_chain 'credential_identity 'buffered 'buffered_len result
{
  unfold (DS.buffered_driver_indexed d after 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim 'sent after.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed d after 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  fold (Interrupted.settled_indexed true d after 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  Seq.append_empty_r before.CS.cs_wire_log.CL.raw_sent;
  let output = { network = B.empty; requested = 0sz; written = 0sz };
  rewrite (Interrupted.settled_indexed true d after 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent)
    as (Interrupted.settled_indexed (result <> ServerFlightTransportFailed)
      d after 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed
      (B.append before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix output.network output.written)));
  close_flight_output_indexed d #output #before #after result;
}

ghost fn tcp_history_note_write
  (hist:MR.mref CI.io_history_preorder)
  (received:Ghost.erased B.bytes)
  (sent:Ghost.erased B.bytes)
  (chunk:Ghost.erased B.bytes)
  requires
    MR.pts_to hist #1.0R
      (DS.server_driver_history
        (Ghost.reveal received)
        (Ghost.reveal sent))
  ensures
    MR.pts_to hist #1.0R
      (DS.server_driver_history
        (Ghost.reveal received)
        (Seq.append (Ghost.reveal sent) (Ghost.reveal chunk)))
{
  CPI.lemma_bytes_extends_refl (Ghost.reveal received);
  CPI.lemma_bytes_extends_append
    (Ghost.reveal sent)
    (Ghost.reveal chunk);
  CI.lemma_io_history_preorder_of_extends
    (DS.server_driver_history
      (Ghost.reveal received)
      (Ghost.reveal sent))
    (DS.server_driver_history
      (Ghost.reveal received)
      (Seq.append (Ghost.reveal sent) (Ghost.reveal chunk)));
  MR.update hist
    (DS.server_driver_history
      (Ghost.reveal received)
      (Seq.append (Ghost.reveal sent) (Ghost.reveal chunk)))
}

let lemma_select_server_parameters_ready_can_select
  (st:CS.connection_state)
  (payload:B.bytes)
  : Lemma
      (requires
        ST.server_local_event_input_ready
          st
          ST.LocalSelectServerParameters
          payload)
      (ensures
        CM.can_select_server_parameters
          st
          {
            CS.server_selected_client_hello =
              Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_client_hello;
            CS.server_selected_cipher_suite =
              (CM.server_selected_suite st);
            CS.server_selected_group = CM.named_group_of_kex_group (CM.client_hello_kex_group_for (Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_client_hello));
            CS.server_selected_signature_scheme =
              CryptoSpec.credential_signature_scheme
                ((Some?.v st.CS.cs_model.CS.model_config.CS.config_server). CS.server_credential_identity);
            CS.server_random = CL.raw_slice payload 0 32;
            CS.server_key_share_private =
              Some (CL.raw_slice payload 32 64);
            CS.server_key_share_public =
              CryptoSpec.x25519_public_from_private
                (CL.raw_slice payload 32 64);
            CS.server_p256_private = Some (CL.raw_slice payload 32 64);
            CS.server_p256_public =
              CryptoSpec.p256_public_from_private (CL.raw_slice payload 32 64);
            CS.server_hybrid_private = None;
            CS.server_hybrid_share = CS.server_hybrid_absent;
            CS.server_selected_credential =
              (Some?.v st.CS.cs_model.CS.model_config.CS.config_server). CS.server_credential_identity;
          })
=
  ()

let lemma_select_server_parameters_input_ready_intro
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
=
  match st.CS.cs_model.CS.model_handshake.CS.hs_client_hello,
        st.CS.cs_model.CS.model_config.CS.config_server with
  | Some _, Some _ -> ()
  | _ -> assert False

let lemma_select_server_parameters_call_ready
  (st:CS.connection_state)
  (payload network_out app_out:B.bytes)
  : Lemma
      (requires
        ST.server_local_event_input_ready
          st
          ST.LocalSelectServerParameters
          payload /\
        ST.server_end_to_end_invariant st /\
        B.length network_out == SZ.v DS.driver_network_out_capacity /\
        B.length app_out == SZ.v DS.driver_app_out_capacity)
      (ensures
        B.length (CL.raw_slice payload 0 32) == 32 /\
        B.length (CL.raw_slice payload 32 64) == 32 /\
        CR.server_selection_absent st.CS.cs_model.CS.model_handshake /\
        Some? st.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
        Some? st.CS.cs_model.CS.model_config.CS.config_server /\
        CM.can_select_server_parameters
          st
          {
            CS.server_selected_client_hello =
              Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_client_hello;
            CS.server_selected_cipher_suite =
              (CM.server_selected_suite st);
            CS.server_selected_group = CM.named_group_of_kex_group (CM.client_hello_kex_group_for (Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_client_hello));
            CS.server_selected_signature_scheme =
              CryptoSpec.credential_signature_scheme
                ((Some?.v st.CS.cs_model.CS.model_config.CS.config_server). CS.server_credential_identity);
            CS.server_random = CL.raw_slice payload 0 32;
            CS.server_key_share_private =
              Some (CL.raw_slice payload 32 64);
            CS.server_key_share_public =
              CryptoSpec.x25519_public_from_private
                (CL.raw_slice payload 32 64);
            CS.server_p256_private = Some (CL.raw_slice payload 32 64);
            CS.server_p256_public =
              CryptoSpec.p256_public_from_private (CL.raw_slice payload 32 64);
            CS.server_hybrid_private = None;
            CS.server_hybrid_share = CS.server_hybrid_absent;
            CS.server_selected_credential =
              (Some?.v st.CS.cs_model.CS.model_config.CS.config_server). CS.server_credential_identity;
          })
=
  lemma_select_server_parameters_ready_can_select st payload;
  Seq.lemma_len_slice payload 0 32;
  Seq.lemma_len_slice payload 32 64

let lemma_started_server_not_failed
  (st:CS.connection_state)
  : Lemma
      (requires CM.can_start_server st)
      (ensures
        ST.server_connection_control_not_failed
          (CM.started_server_state st))
=
  match st.CS.cs_model.CS.model_control with
  | CS.ControlNew -> ()
  | _ -> assert False

let lemma_supported_profile_selection_started
  (st:CS.connection_state)
  (credential_identity:CS.server_credential_identity)
  : Lemma
      (requires
        CM.can_start_server st /\
        DS.server_driver_supported_profile_selection st credential_identity)
      (ensures
        DS.server_driver_supported_profile_selection
          (CM.started_server_state st)
          credential_identity)
=
  match st.CS.cs_model.CS.model_control with
  | CS.ControlNew ->
    match st.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
    | Some selection -> ()
    | None -> ()
  | _ -> assert False

let lemma_started_server_wire_logs (st:CS.connection_state)
  : Lemma (
      Seq.equal (CM.started_server_state st).CS.cs_wire_log.CL.raw_received
        st.CS.cs_wire_log.CL.raw_received /\
      Seq.equal (CM.started_server_state st).CS.cs_wire_log.CL.raw_sent
        st.CS.cs_wire_log.CL.raw_sent)
  =
  Seq.append_empty_r st.CS.cs_wire_log.CL.raw_received;
  Seq.append_empty_r st.CS.cs_wire_log.CL.raw_sent

#push-options "--z3rlimit 10"
fn start_server_once_indexed
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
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
        d
        (CM.started_server_state 'st0)
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len 'model 'received 'committed 'sent **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  assert (pure (ST.server_end_to_end_invariant 'st0));
  rewrite
    (S.connection_exactly d.buffered_driver_server 'st0)
    as
    (SSetup.connection_exactly d.buffered_driver_server 'st0);
  let resp =
    SSetup.process_start_server_local_event
      d.buffered_driver_server
      ST.LocalStartServer
      empty_payload
      0sz
      network_out
      network_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      SSetup.connection_exactly d.buffered_driver_server st1 **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  rewrite
    (SSetup.connection_exactly d.buffered_driver_server st1)
    as
    (S.connection_exactly d.buffered_driver_server st1);
  assert (pure (st1 == CM.started_server_state 'st0));
  rewrite
    (S.connection_exactly d.buffered_driver_server st1)
    as
    (S.connection_exactly
      d.buffered_driver_server
      (CM.started_server_state 'st0));
  assert (pure (ST.server_local_event_end_to_end_correct
    'st0
    (CM.started_server_state 'st0)
    resp
    ST.LocalStartServer
    (Ghost.reveal 'empty_payload_bytes)
    network_out_bytes
    app_out_bytes));
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  SP.lemma_server_local_event_progress
    'st0
    (CM.started_server_state 'st0)
    resp
    ST.LocalStartServer
    (Ghost.reveal 'empty_payload_bytes)
    network_out_bytes
    app_out_bytes;
  MR.update
    d.buffered_driver_progress
    (CM.started_server_state 'st0);
  fold (DS.buffered_driver_canonical_progress
    d
    (CM.started_server_state 'st0));
  lemma_started_server_not_failed 'st0;
  lemma_supported_profile_selection_started
    'st0
    (Ghost.reveal 'credential_identity);
  assert (pure ((CM.started_server_state 'st0).CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (DS.server_driver_config_matches_credentials
    (CM.started_server_state 'st0)
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  lemma_started_server_wire_logs 'st0;
  assert (pure (DS.server_driver_wire_logs_match_witness
    (CM.started_server_state 'st0)
    'received
    'sent
    'committed
    (BT.pending 'model)
    'buffered_len));
  fold (DS.buffered_driver_indexed
    d
    (CM.started_server_state 'st0)
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)
    (BT.pending 'model)
    'buffered_len
    'model
    'received
    'committed
    'sent);
  rewrite
    (DS.buffered_driver_indexed
      d
      (CM.started_server_state 'st0)
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (BT.pending 'model)
      'buffered_len
      'model
      'received
      'committed
      'sent)
    as
    (DS.buffered_driver_indexed
      d
      (CM.started_server_state 'st0)
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (Ghost.reveal 'buffered)
      'buffered_len
      'model
      'received
      'committed
      'sent);
  resp
}

fn start_server_once
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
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
        d (CM.started_server_state 'st0) 'certificate_chain 'credential_identity
        'buffered 'buffered_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)
{
  unfold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent. _;
  let resp = start_server_once_indexed
    d empty_payload network_out network_out_len app_out app_out_len;
  with network_out_bytes app_out_bytes. _;
  fold (DS.buffered_driver_exactly
    d (CM.started_server_state 'st0) 'certificate_chain 'credential_identity
    'buffered 'buffered_len);
  resp
}

#pop-options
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
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  lemma_select_server_parameters_call_ready
    'st0
    (Ghost.reveal 'payload_bytes)
    (Ghost.reveal 'old_network_out)
    (Ghost.reveal 'old_app_out);
  let mut server_random = [| 0uy; 32sz |];
  let mut server_private_key = [| 0uy; 32sz |];
  Mat.copy_server_random_and_private_from_payload
    payload
    server_random
    server_private_key;
  with server_random_bytes.
    assert (pts_to server_random server_random_bytes);
  with server_private_key_bytes.
    assert (pts_to server_private_key server_private_key_bytes);
  assert (pure (Seq.equal
    server_random_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32)));
  assert (pure (Seq.equal
    server_private_key_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64)));
  Seq.lemma_eq_elim
    server_random_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32);
  Seq.lemma_eq_elim
    server_private_key_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64);
  let resp =
    S.process_select_default_server_parameters_with_derived_public_from_private_array
      d.buffered_driver_server
      server_random
      server_private_key
      network_out
      network_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      S.connection_exactly d.buffered_driver_server st1 **
      pts_to server_random server_random_bytes **
      pts_to server_private_key server_private_key_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  assert (pure (selection_from_payload_correct
    'st0 st1 (Ghost.reveal 'payload_bytes)));
  assert (pure (ST.server_local_event_end_to_end_correct
    'st0
    st1
    resp
    ST.LocalSelectServerParameters
    B.empty
    network_out_bytes
    app_out_bytes));
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  SP.lemma_server_local_event_progress
    'st0
    st1
    resp
    ST.LocalSelectServerParameters
    B.empty
    network_out_bytes
    app_out_bytes;
  MR.update d.buffered_driver_progress st1;
  fold (DS.buffered_driver_canonical_progress d st1);
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (DS.server_driver_config_matches_credentials
    st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  assert (pure (Some?
    st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection));
  assert (pure (
    (Some?.v st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection).
      CS.server_selected_signature_scheme ==
      CryptoSpec.credential_signature_scheme
        (Ghost.reveal 'credential_identity)));
  assert (pure (
    (Some?.v st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection).
      CS.server_selected_credential ==
      (Ghost.reveal 'credential_identity)));
  assert (pure (DS.server_driver_supported_profile_selection
    st1
    (Ghost.reveal 'credential_identity)));
  assert (pure (ST.server_end_to_end_invariant st1));
  assert (pure (ST.server_connection_control_not_failed st1));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_sent
    'st0.CS.cs_wire_log.CL.raw_sent));
  assert (pure (DS.server_driver_wire_logs_match_witness
    st1
    (Ghost.reveal 'received)
    (Ghost.reveal 'sent)
    (Ghost.reveal 'committed)
    (BT.pending (Ghost.reveal 'model))
    'buffered_len));
  fold (DS.buffered_driver_indexed
    d
    st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)
    (BT.pending (Ghost.reveal 'model))
    'buffered_len
    (Ghost.reveal 'model)
    (Ghost.reveal 'received)
    (Ghost.reveal 'committed)
    (Ghost.reveal 'sent));
  rewrite
    (DS.buffered_driver_indexed
      d st1
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (BT.pending (Ghost.reveal 'model))
      'buffered_len
      (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent))
    as
    (DS.buffered_driver_indexed
      d st1
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (Ghost.reveal 'buffered)
      'buffered_len
      (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  resp
}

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
         TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst) /\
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
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  let mut server_random = [| 0uy; 32sz |];
  let mut server_private_key = [| 0uy; 32sz |];
  Mat.copy_server_random_and_private_from_payload
    payload
    server_random
    server_private_key;
  with server_random_bytes.
    assert (pts_to server_random server_random_bytes);
  with server_private_key_bytes.
    assert (pts_to server_private_key server_private_key_bytes);
  let mut driver_session_id = [| 0uy; 32sz |];
  unfold (S.connection_exactly d.buffered_driver_server 'st0);
  let driver_sid_len = CQ.read_client_hello_session_id
    d.buffered_driver_server driver_session_id;
  let driver_kex_group = CQ.read_client_hello_kex_group d.buffered_driver_server;
  fold (S.connection_exactly d.buffered_driver_server 'st0);
  // The ServerHello record is 63 + |share| + |legacy_session_id| bytes (gap G4):
  // the echo is verbatim and (G2) the share width follows the accepted group, so
  // the output buffer must be sized at run time.
  let driver_share_len = KEX.kex_public_len_sz driver_kex_group;
  assert (pure (SZ.fits (63 + SZ.v driver_share_len + SZ.v driver_sid_len)));
  let server_hello_out_len =
    63sz `SZ.add` driver_share_len `SZ.add` driver_sid_len;
  let server_hello_vec = V.alloc 0uy server_hello_out_len;
  V.to_array_pts_to server_hello_vec;
  with old_server_hello_out.
    assert (pts_to (V.vec_to_array server_hello_vec) old_server_hello_out);
  assert (pure (Seq.equal
    server_random_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32)));
  assert (pure (Seq.equal
    server_private_key_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64)));
  Seq.lemma_eq_elim
    server_random_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32);
  Seq.lemma_eq_elim
    server_private_key_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64);
  let resp =
    S.process_send_server_hello_with_derived_public_from_private_array
      d.buffered_driver_server
      server_random
      server_private_key
      (V.vec_to_array server_hello_vec)
      server_hello_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      S.connection_exactly d.buffered_driver_server st1 **
      pts_to server_random server_random_bytes **
      pts_to server_private_key server_private_key_bytes **
      pts_to (V.vec_to_array server_hello_vec) network_out_bytes **
      pts_to app_out app_out_bytes);
  let sh =
    Ghost.hide
      (SS.mk_server_hello_witness (CM.stored_client_hello_named_group 'st0)
        server_random_bytes
        (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group 'st0) server_private_key_bytes)
        (CM.stored_client_hello_session_id 'st0)
        (CM.server_selected_suite 'st0));
  let serialized =
    Ghost.hide
      (CS.serialized_cleartext_tls_message
        (M.TlsHandshake (M.ServerHello (Ghost.reveal sh))));
  assert (pure (Seq.equal network_out_bytes (Ghost.reveal serialized)));
  Seq.lemma_eq_elim network_out_bytes (Ghost.reveal serialized);
  assert (pure (st1 ==
    CM.sent_server_hello_state
      'st0
      (Ghost.reveal sh)
      (Ghost.reveal serialized)));
  assert (pure (server_hello_from_payload_correct
    'st0 st1 (Ghost.reveal 'payload_bytes)));
  assert (pure (ST.server_local_event_end_to_end_correct
    'st0 st1 resp ST.LocalSendServerHello B.empty
    network_out_bytes app_out_bytes));
  ST.lemma_local_send_server_hello_payload_irrelevant
    'st0
    st1
    resp
    B.empty
    (Ghost.reveal 'payload_bytes)
    network_out_bytes
    app_out_bytes;
  assert (pure (ST.server_local_event_end_to_end_correct
    'st0 st1 resp ST.LocalSendServerHello
    (Ghost.reveal 'payload_bytes)
    network_out_bytes app_out_bytes));
  DS.lemma_local_event_wire_lengths
    'st0
    st1
    resp
    ST.LocalSendServerHello
    (Ghost.reveal 'payload_bytes)
    network_out_bytes
    app_out_bytes;
  let written =
    BT.write
      d.buffered_driver_channel
      (V.vec_to_array server_hello_vec)
      resp.ST.network_out_len;
  assert (pure (SZ.v written <= B.length network_out_bytes));
  let sent_delta =
    Ghost.hide (CPI.output_prefix network_out_bytes written);
  assert (pure (Seq.equal
    (if SZ.v written <= B.length network_out_bytes
     then Seq.slice network_out_bytes 0 (SZ.v written)
     else B.empty)
    (Ghost.reveal sent_delta)));
  Seq.lemma_eq_elim
    (if SZ.v written <= B.length network_out_bytes
     then Seq.slice network_out_bytes 0 (SZ.v written)
     else B.empty)
    (Ghost.reveal sent_delta);
  rewrite
    (BT.is_buffered
      d.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (B.append (Ghost.reveal 'sent)
        (if SZ.v written <= B.length network_out_bytes
         then Seq.slice network_out_bytes 0 (SZ.v written)
         else B.empty)))
    as
    (BT.is_buffered
      d.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta)));
  tcp_history_note_write
    d.buffered_driver_tcp_history
    (Ghost.hide (Ghost.reveal 'received))
    (Ghost.hide (Ghost.reveal 'sent))
    sent_delta;
  let sent' = Ghost.hide (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta));
  rewrite
    (BT.is_buffered
      d.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta)))
    as
    (BT.is_buffered
      d.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (Ghost.reveal sent'));
  rewrite
    (MR.pts_to
      d.buffered_driver_tcp_history
      #1.0R
      (DS.server_driver_history
        (Ghost.reveal 'received)
        (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta))))
    as
    (MR.pts_to
      d.buffered_driver_tcp_history
      #1.0R
      (DS.server_driver_history (Ghost.reveal 'received) (Ghost.reveal sent')));
  assert (pure (Seq.equal (Ghost.reveal 'sent) 'st0.CS.cs_wire_log.CL.raw_sent));
  Seq.lemma_eq_elim (Ghost.reveal 'sent) 'st0.CS.cs_wire_log.CL.raw_sent;
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_sent
    (B.append 'st0.CS.cs_wire_log.CL.raw_sent
      (ST.response_network_out resp network_out_bytes))));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received));
  Seq.lemma_eq_elim
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received;
  DS.lemma_server_local_event_received_exact_when_nonfailed
    'st0
    st1
    resp
    ST.LocalSendServerHello
    (Ghost.reveal 'payload_bytes)
    network_out_bytes
    app_out_bytes
    (Ghost.reveal 'received)
    (Ghost.reveal 'sent)
    (Ghost.reveal 'committed)
    (BT.pending (Ghost.reveal 'model))
    'buffered_len;
  assert (pure (DS.server_driver_wire_logs_match_witness
    st1 (Ghost.reveal 'received) st1.CS.cs_wire_log.CL.raw_sent (Ghost.reveal 'committed)
    (BT.pending (Ghost.reveal 'model)) 'buffered_len));
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  SP.lemma_server_local_event_progress
    'st0
    st1
    resp
    ST.LocalSendServerHello
    (Ghost.reveal 'payload_bytes)
    network_out_bytes
    app_out_bytes;
  MR.update d.buffered_driver_progress st1;
  fold (DS.buffered_driver_canonical_progress d st1);
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (DS.server_driver_config_matches_credentials
    st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  assert (pure (
    st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection));
  assert (pure (DS.server_driver_supported_profile_selection
    st1
    (Ghost.reveal 'credential_identity)));
  rewrite (BT.is_buffered d.buffered_driver_channel
    (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal sent'))
    as (BT.is_buffered d.buffered_driver_channel (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed)
      (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written)));
  rewrite (MR.pts_to d.buffered_driver_tcp_history #1.0R
    (DS.server_driver_history (Ghost.reveal 'received) (Ghost.reveal sent')))
    as (MR.pts_to d.buffered_driver_tcp_history #1.0R
      (DS.server_driver_history (Ghost.reveal 'received)
        (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written))));
  MR.take_snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history (Ghost.reveal 'received)
      (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written)));
  rewrite (MR.snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history (Ghost.reveal 'received)
      (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written))))
    as (MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history (Ghost.reveal 'received)
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network_out_bytes written))));
  Interrupted.finish_write d written resp.ST.network_out_len 'buffered 'buffered_len;
  rewrite (Interrupted.settled_indexed (SZ.eq written resp.ST.network_out_len)
    d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
    'model 'received 'committed
    (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written)))
    as (Interrupted.settled_indexed (SZ.eq written resp.ST.network_out_len)
      d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed
      (B.append 'st0.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network_out_bytes written)));
  V.to_vec_pts_to server_hello_vec;
  V.free server_hello_vec;
  ({ BN.local_write_resp = resp; BN.local_write_written = written })
}

let lemma_derive_shared_secret_ready_with_credentials
  (st:CS.connection_state)
  (payload certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  : Lemma
      (requires
        ST.server_local_event_input_ready
          st
          ST.LocalDeriveSharedSecret
          payload)
      (ensures
        ST.server_local_event_input_ready_with_credentials
          st
          ST.LocalDeriveSharedSecret
          payload
          certificate_chain
          credential_identity)
=
  ()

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
{
  let mut server_random = [| 0uy; 32sz |];
  let mut server_private_key = [| 0uy; 32sz |];
  Mat.copy_server_random_and_private_from_payload
    payload
    server_random
    server_private_key;
  with server_private_key_bytes.
    assert (pts_to server_private_key server_private_key_bytes);
  assert (pure (Seq.equal
    server_private_key_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64)));
  Seq.lemma_eq_elim
    server_private_key_bytes
    (CL.raw_slice (Ghost.reveal 'payload_bytes) 32 64);
  lemma_derive_shared_secret_ready_with_credentials
    'st0
    server_private_key_bytes
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity);
  assert (pure (BN.local_event_ready
    'st0
    ST.LocalDeriveSharedSecret
    server_private_key_bytes
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  unfold (DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim 'sent 'st0.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  let log = GR.alloc #RT.trace [];
  let result =
    BN.process_local_event_indexed #log #'model #'received #'committed #'sent
      d
      ST.LocalDeriveSharedSecret
      server_private_key
      32sz
      network_out
      network_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
        Interrupted.settled_indexed
          (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
          'model 'received 'committed
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.BN.local_write_written)) **
      pts_to server_private_key server_private_key_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  S.forget_local_transition #log ST.LocalDeriveSharedSecret result.BN.local_write_resp;
  unfold (S.traced_local_event log [] ST.LocalDeriveSharedSecret result.BN.local_write_resp);
  with draws. assert (GR.pts_to log (List.append [] draws));
  GR.free log;
  LocalOutput.lemma_empty 'st0 st1 result.BN.local_write_resp
    ST.LocalDeriveSharedSecret server_private_key_bytes network_out_bytes app_out_bytes;
  DS.lemma_local_event_wire_lengths 'st0 st1 result.BN.local_write_resp
    ST.LocalDeriveSharedSecret server_private_key_bytes network_out_bytes app_out_bytes;
  Seq.append_empty_r 'st0.CS.cs_wire_log.CL.raw_sent;
  Seq.lemma_eq_elim st1.CS.cs_wire_log.CL.raw_sent 'st0.CS.cs_wire_log.CL.raw_sent;
  LocalOutput.lemma_zero_write_complete result.BN.local_write_resp result.BN.local_write_written;
  rewrite (Interrupted.settled_indexed
    (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
    d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
    'model 'received 'committed
    (B.append 'st0.CS.cs_wire_log.CL.raw_sent
      (CPI.output_prefix network_out_bytes result.BN.local_write_written)))
    as (Interrupted.settled_indexed true
      d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent);
  unfold (Interrupted.settled_indexed true
    d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
    'model 'received 'committed 'sent);
  assert (pure (ST.server_local_event_end_to_end_correct
    'st0
    st1
    result.BN.local_write_resp
    ST.LocalDeriveSharedSecret
    server_private_key_bytes
    network_out_bytes
    app_out_bytes));
  assert (pure (BN.local_event_success_correct
    'st0
    st1
    result.BN.local_write_resp
    ST.LocalDeriveSharedSecret
    server_private_key_bytes));
  assert (pure (derive_shared_secret_from_payload_correct
    'st0
    st1
    result.BN.local_write_resp
    (Ghost.reveal 'payload_bytes)));
  result.BN.local_write_resp
}

let lemma_derive_ready_after_selection
  (st0 st1:CS.connection_state)
  (payload:B.bytes)
  : Lemma
      (requires
        ST.server_local_event_input_ready
          st0
          ST.LocalSelectServerParameters
          payload /\
        selection_from_payload_correct st0 st1 payload)
      (ensures
        ST.server_local_event_input_ready
          st1
          ST.LocalDeriveSharedSecret
          (CL.raw_slice payload 32 64))
=
  Seq.lemma_len_slice payload 0 32;
  Seq.lemma_len_slice payload 32 64;
  assert (B.length (CL.raw_slice payload 32 64) == 32);
  assert (st1.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint);
  assert (st1.CS.cs_model.CS.model_control ==
    CS.ControlHandshaking CS.HsClientHelloReceived);
  assert (st1.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret ==
    None);
  assert (Some? st1.CS.cs_model.CS.model_handshake.CS.hs_client_hello);
  assert (match st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection with
    | Some selection ->
      CS.server_selection_key_share_consistent selection /\
      st1.CS.cs_model.CS.model_handshake.CS.hs_client_hello ==
        Some selection.CS.server_selected_client_hello /\
      Some? selection.CS.server_key_share_private /\
      Some?.v selection.CS.server_key_share_private ==
        CL.raw_slice payload 32 64
    | None -> False);
  assert (ST.server_local_event_input_ready
    st1
    ST.LocalDeriveSharedSecret
    (CL.raw_slice payload 32 64))

#push-options "--fuel 2 --ifuel 1 --z3rlimit 10"
let lemma_classical_flight_complete
  (before selected derived:CS.connection_state) (resp:ST.server_response) (payload:B.bytes)
  : Lemma
      (requires
        ST.server_local_event_input_ready before ST.LocalSelectServerParameters payload /\
        selection_from_payload_correct before selected payload /\
        derive_shared_secret_from_payload_correct selected derived resp payload)
      (ensures classical_send_possible before payload ==>
        resp.ST.status == ST.StepOk /\ CQ.server_hello_send_ready derived)
  =
  FStar.Classical.impl_intro #(classical_send_possible before payload)
    #(resp.ST.status == ST.StepOk /\ CQ.server_hello_send_ready derived) (fun _ ->
    lemma_derive_ready_after_selection before selected payload;
    assert (CLH.server_dh_derivable selected (CL.raw_slice payload 32 64));
    assert (resp.ST.status == ST.StepOk);
    let shared = ID.indefinite_description_ghost CryptoSpec.x25519_shared_secret
      (fun shared -> derived == CM.derived_shared_secret_state selected shared) in
    assert (derived == CM.derived_shared_secret_state selected shared)
  )
#pop-options

private let derive_stopped (before selected after:CS.connection_state) (payload:B.bytes)
  (resp:ST.server_response) (net app:B.bytes)
  : Lemma (requires selection_from_payload_correct before selected payload /\
      derive_shared_secret_from_payload_correct selected after resp payload /\ resp.ST.status <> ST.StepOk /\
      ST.server_local_event_end_to_end_correct selected after resp ST.LocalDeriveSharedSecret
        (CL.raw_slice payload 32 64) net app)
    (ensures classical_flight_stopped before after payload ServerFlightDeriveFailed) =
  assert (ST.unexpected_message_response selected after resp net app);
  CM.lemma_local_fail_state_evolves selected CM.tls_unexpected_message_error;
  introduce exists st. selection_from_payload_correct before st payload /\
    ~(CLH.server_dh_derivable st (CL.raw_slice payload 32 64)) /\
    after == CM.local_fail_state st CM.tls_unexpected_message_error with selected and ()

private let send_stopped (before selected after:CS.connection_state) (payload:B.bytes) (resp:ST.server_response)
  : Lemma (requires selection_from_payload_correct before selected payload /\ resp.ST.status == ST.StepOk /\
      derive_shared_secret_from_payload_correct selected after resp payload /\ ~(CQ.server_hello_send_ready after))
    (ensures classical_flight_stopped before after payload ServerFlightSendNotReady) =
  introduce exists st r. selection_from_payload_correct before st payload /\ r.ST.status == ST.StepOk /\
    derive_shared_secret_from_payload_correct st after r payload /\ ~(CQ.server_hello_send_ready after)
    with selected resp and ()

#push-options "--fuel 4 --ifuel 2 --z3rlimit 60"
let lemma_select_derive_success_server_hello_ready
  (st0 st2:CS.connection_state)
  (resp:ST.server_response)
  (payload:B.bytes)
  : Lemma
      (requires
        B.length payload == 128 /\
        resp.ST.status == ST.StepOk /\
        select_derive_from_payload_success_correct st0 st2 resp payload /\
        st2.CS.cs_model.CS.model_control ==
          CS.ControlHandshaking CS.HsClientHelloReceived /\
        st2.CS.cs_model.CS.model_config.CS.config_role ==
          CS.ServerEndpoint /\
        Some? st2.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret /\
        st2.CS.cs_model.CS.model_handshake.CS.hs_server_hello == None /\
        Some? st2.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
        B.length st2.CS.cs_model.CS.model_handshake.CS.hs_transcript + 155 <=
          Bounds.max_transcript_len /\
        (Seq.length (CL.raw_slice payload 0 32) == 32 ==>
         (CL.raw_slice payload 0 32 <: Seq.lseq U8.t 32) <>
           GSHbody.serverHello_body_cst))
      (ensures
        ST.server_local_event_input_ready
          st2
          ST.LocalSendServerHello
          payload)
=
  assert (CL.raw_slice payload 0 32 == Seq.slice payload 0 32);
  assert (CL.raw_slice payload 32 64 == Seq.slice payload 32 64);
  Seq.lemma_len_slice payload 0 32;
  Seq.lemma_len_slice payload 32 64;
  assert (B.length (CL.raw_slice payload 0 32) == 32);
  assert (B.length (CL.raw_slice payload 32 64) == 32);
  let server_random = CL.raw_slice payload 0 32 in
  let server_private_key = CL.raw_slice payload 32 64 in
  assert (exists st1.
    selection_from_payload_correct st0 st1 payload /\
    derive_shared_secret_from_payload_correct st1 st2 resp payload);
  let st1 =
    ID.indefinite_description_ghost
      CS.connection_state
      (fun st1 ->
        selection_from_payload_correct st0 st1 payload /\
        derive_shared_secret_from_payload_correct st1 st2 resp payload) in
  assert (selection_from_payload_correct st0 st1 payload);
  assert (derive_shared_secret_from_payload_correct st1 st2 resp payload);
  assert (exists (shared:TLS13.Crypto.Spec.x25519_shared_secret).
    st2 == CM.derived_shared_secret_state st1 shared /\
    (match st1.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
     | Some ch ->
       (let g = CM.client_hello_kex_group_for ch in
        match CS.client_hello_kex ch g with
        | Some k ->
          CryptoSpec.kex_shared g server_private_key k == Some shared
        | None -> False)
     | None -> False));
  let shared =
    ID.indefinite_description_ghost
      CryptoSpec.x25519_shared_secret
      (fun shared ->
        st2 == CM.derived_shared_secret_state st1 shared /\
        (match st1.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
         | Some ch ->
           (let g = CM.client_hello_kex_group_for ch in
            match CS.client_hello_kex ch g with
            | Some k ->
              CryptoSpec.kex_shared g server_private_key k == Some shared
            | None -> False)
         | None -> False)) in
  assert (st2 == CM.derived_shared_secret_state st1 shared);
  assert (match st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello,
                st0.CS.cs_model.CS.model_config.CS.config_server with
    | Some ch, Some cfg ->
      let selection = {
        CS.server_selected_client_hello = ch;
        CS.server_selected_cipher_suite = (CM.server_selected_suite st0);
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
      } in
      st1 == CM.selected_server_parameters_state st0 selection
    | _ -> False);
  assert (Some? st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello);
  assert (Some? st0.CS.cs_model.CS.model_config.CS.config_server);
  let selected_ch =
    Some?.v st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello in
  let server_cfg =
    Some?.v st0.CS.cs_model.CS.model_config.CS.config_server in
  let selection = {
    CS.server_selected_client_hello = selected_ch;
    CS.server_selected_cipher_suite = (CM.server_selected_suite st0);
    CS.server_selected_group = CM.named_group_of_kex_group (CM.client_hello_kex_group_for (selected_ch));
    CS.server_selected_signature_scheme =
      CryptoSpec.credential_signature_scheme
        (server_cfg.CS.server_credential_identity);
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
      server_cfg.CS.server_credential_identity;
  } in
  assert (st1 == CM.selected_server_parameters_state st0 selection);
  assert (st2.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    Some selection);
  assert (Some?.v st2.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    selection);
  assert (Seq.equal selection.CS.server_random server_random);
  assert (Some? selection.CS.server_key_share_private);
  assert (Seq.equal
    (Some?.v selection.CS.server_key_share_private)
    server_private_key);
  assert (CS.server_selection_key_share_consistent selection);
  assert (selection.CS.server_random == server_random);
  assert ((selection.CS.server_random <: Seq.lseq U8.t 32) <>
    GSHbody.serverHello_body_cst);
  assert (selection.CS.server_selected_cipher_suite ==
    (CM.server_selected_suite st0));
  assert (CM.valid_selection selection);
  let sh_sel = CM.server_hello_of_selection selection in
  CM.lemma_server_hello_of_selection_matches selection;
  CM.lemma_server_hello_of_selection_bytesize selection;
  assert (CS.server_hello_matches_selection selection sh_sel);
  assert (st2.CS.cs_model.CS.model_handshake.CS.hs_client_hello ==
    Some selection.CS.server_selected_client_hello);
  assert (B.length (W.serialize_handshake (M.ServerHello sh_sel)) ==
    58 + CryptoSpec.kex_public_len (CS.server_selected_kex_group selection) + Seq.length (CM.sho_session_id selection));
  assert (CS.legal_event
    st2.CS.cs_model
    (CS.ConnNetworkEvent {
      CL.message_direction = CL.Sent;
      CL.message_value = M.TlsHandshake (M.ServerHello sh_sel);
    }));
  assert (CS.event_raw_delta_legal
    st2.CS.cs_model
    (CS.ConnNetworkEvent {
      CL.message_direction = CL.Sent;
      CL.message_value = M.TlsHandshake (M.ServerHello sh_sel);
    })
    (CS.serialized_cleartext_tls_message
      (M.TlsHandshake (M.ServerHello sh_sel)))
    B.empty);
  assert (CM.can_send_server_hello st2 sh_sel
    (CS.serialized_cleartext_tls_message
      (M.TlsHandshake (M.ServerHello sh_sel))));
  assert (ST.server_local_event_input_ready
    st2
    ST.LocalSendServerHello
    payload)
#pop-options

let lemma_assemble_can_send_server_hello
  (st:CS.connection_state)
  (payload:B.bytes)
  : Lemma
      (requires
        B.length payload == 128 /\
        st.CS.cs_model.CS.model_control ==
          CS.ControlHandshaking CS.HsClientHelloReceived /\
        st.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint /\
        Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret /\
        st.CS.cs_model.CS.model_handshake.CS.hs_server_hello == None /\
        Some? st.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
        (Some?.v
          st.CS.cs_model.CS.model_handshake.CS.hs_server_selection).
            CS.server_selected_cipher_suite ==
          (CM.server_selected_suite st) /\
        B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript + 155 <=
          Bounds.max_transcript_len /\
        ST.server_local_event_input_ready
          st
          ST.LocalSendServerHello
          payload /\
        (Seq.length (CL.raw_slice payload 0 32) == 32 ==>
         (CL.raw_slice payload 0 32 <: Seq.lseq U8.t 32) <>
           GSHbody.serverHello_body_cst) /\
        (let sh =
           SS.mk_server_hello_witness (CM.stored_client_hello_named_group st)
             (CL.raw_slice payload 0 32)
             (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group st)
               (CL.raw_slice payload 32 64))
             (CM.stored_client_hello_session_id st)
             (CM.server_selected_suite st) in
         B.length (W.serialize_handshake (M.ServerHello sh)) ==
           58 + CryptoSpec.kex_public_len (CM.stored_client_hello_kex_group st) + Seq.length (CM.stored_client_hello_session_id st)))
      (ensures
        (let sh =
           SS.mk_server_hello_witness (CM.stored_client_hello_named_group st)
             (CL.raw_slice payload 0 32)
             (CryptoSpec.kex_public_from_private (CM.stored_client_hello_kex_group st)
               (CL.raw_slice payload 32 64))
             (CM.stored_client_hello_session_id st)
             (CM.server_selected_suite st) in
         CM.can_send_server_hello st sh
           (CS.serialized_cleartext_tls_message
             (M.TlsHandshake (M.ServerHello sh)))))
=
  let server_random = CL.raw_slice payload 0 32 in
  let server_private_key = CL.raw_slice payload 32 64 in
  Seq.lemma_len_slice payload 0 32;
  Seq.lemma_len_slice payload 32 64;
  let selection =
    Some?.v st.CS.cs_model.CS.model_handshake.CS.hs_server_selection in
  assert (Seq.equal selection.CS.server_random server_random);
  assert (Some? selection.CS.server_key_share_private);
  assert (Seq.equal
    (Some?.v selection.CS.server_key_share_private)
    server_private_key);
  assert (CS.server_selection_key_share_consistent selection);
  (* G2 stage S6.8d: the witness is no longer an X25519 record whose
     [server_hello_matches_selection] arm can be read off
     [mk_server_hello_witness]'s refinement.  Go through the Send bridge
     instead: it shows the witness *is* [CM.server_hello_of_selection selection]
     (both builders reduce to the same generated record at the selection's own
     group) and transfers the send obligation input_ready already carries. *)
  SS.lemma_can_send_server_hello_witness_of_selection
    st
    selection
    server_random
    server_private_key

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
       B.length (W.serialize_handshake (M.ServerHello sh)) ==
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
{
  reveal_opaque (`%server_hello_produced) server_hello_produced;
  retain_state_consistency d;
  let _ =
    select_default_server_parameters_from_payload_once
      d
      payload
      payload_len
      network_out
      network_out_len
      app_out
      app_out_len;
  with st_selected network_after_select app_after_select.
    assert (
      DS.buffered_driver_indexed
        d
        st_selected
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len 'model 'received 'committed 'sent **
      pts_to payload 'payload_bytes **
      pts_to network_out network_after_select **
      pts_to app_out app_after_select);
  assert (pure (selected_material_from_payload
    st_selected (Ghost.reveal 'payload_bytes)));
  lemma_derive_ready_after_selection
    'st0
    st_selected
    (Ghost.reveal 'payload_bytes);
  let derive_resp =
    derive_shared_secret_from_payload_once
      d
      payload
      payload_len
      network_out
      network_out_len
      app_out
      app_out_len;
  with st_derived network_after_derive app_after_derive.
    assert (
      DS.buffered_driver_indexed
        d
        st_derived
        'certificate_chain
        'credential_identity
        'buffered
        'buffered_len 'model 'received 'committed 'sent **
      pts_to payload 'payload_bytes **
      pts_to network_out network_after_derive **
      pts_to app_out app_after_derive);
  assert (pure (selected_material_from_payload
    st_derived (Ghost.reveal 'payload_bytes)));
  Sig.local st_selected st_derived derive_resp ST.LocalDeriveSharedSecret
    (CL.raw_slice 'payload_bytes 32 64) network_after_derive app_after_derive;
  lemma_classical_flight_complete 'st0 st_selected st_derived derive_resp (Ghost.reveal 'payload_bytes);
  if (derive_resp.ST.status = ST.StepOk) {
    assert (pure (select_derive_from_payload_success_correct
      'st0
      st_derived
      derive_resp
      (Ghost.reveal 'payload_bytes)));
    unfold (DS.buffered_driver_indexed
      d
      st_derived
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len
      'model
      'received
      'committed
      'sent);
    rewrite
      (S.connection_exactly d.DS.buffered_driver_server st_derived)
      as
      (CR.connection_exactly d.DS.buffered_driver_server st_derived);
    let ready =
      CQ.can_send_server_hello_runtime d.DS.buffered_driver_server;
    rewrite
      (CR.connection_exactly d.DS.buffered_driver_server st_derived)
      as
      (S.connection_exactly d.DS.buffered_driver_server st_derived);
    fold (DS.buffered_driver_indexed
      d
      st_derived
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len
      'model
      'received
      'committed
      'sent);
    if ready {
      lemma_select_derive_success_server_hello_ready
        'st0
        st_derived
        derive_resp
        (Ghost.reveal 'payload_bytes);
      lemma_assemble_can_send_server_hello
        st_derived
        (Ghost.reveal 'payload_bytes);
      let write_result =
        send_server_hello_from_payload_once
          d
          payload
          payload_len
          app_out
          app_out_len;
      let complete =
        SZ.eq write_result.BN.local_write_written write_result.BN.local_write_resp.ST.network_out_len;
      with st_sent sent_network sent_application.
        assert (Interrupted.settled_indexed
          (SZ.eq write_result.BN.local_write_written write_result.BN.local_write_resp.ST.network_out_len) d st_sent
          'certificate_chain 'credential_identity 'buffered 'buffered_len
          'model 'received 'committed
          (B.append st_derived.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix sent_network write_result.BN.local_write_written)) **
          pts_to app_out sent_application **
          MR.snapshot d.DS.buffered_driver_tcp_history
            (DS.server_driver_history 'received
              (B.append st_derived.CS.cs_wire_log.CL.raw_sent
                (CPI.output_prefix sent_network write_result.BN.local_write_written))));
      assert (pure (classical_server_hello_produced
        'st0 st_sent (Ghost.reveal 'payload_bytes)));
      if complete {
        record_flight_output_indexed d #'st0 #st_derived #st_sent #sent_network #sent_application #'payload_bytes
          write_result ServerFlightOk;
        ServerFlightOk
      } else {
        record_flight_output_indexed d #'st0 #st_derived #st_sent #sent_network #sent_application #'payload_bytes
          write_result ServerFlightTransportFailed;
        ServerFlightTransportFailed
      }
    } else {
      send_stopped 'st0 st_selected st_derived (Ghost.reveal 'payload_bytes) derive_resp;
      empty_flight_output_indexed d #'st0 #st_derived ServerFlightSendNotReady;
      ServerFlightSendNotReady
    }
  } else {
    derive_stopped 'st0 st_selected st_derived (Ghost.reveal 'payload_bytes) derive_resp network_after_derive app_after_derive;
    empty_flight_output_indexed d #'st0 #st_derived ServerFlightDeriveFailed;
    ServerFlightDeriveFailed
  }
}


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
{
  unfold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent. _;
  let result = select_derive_send_server_hello_from_payload_once_indexed
    d payload payload_len network_out network_out_len app_out app_out_len;
  with st1 network_out_bytes app_out_bytes. _;
  forget_flight_input_indices d result;
  result
}

(* ---------------------------------------------------------------------- *)
(* RFC 10024: the X25519MLKEM768 ServerHello flight.                       *)

fn hybrid_server_hello_eligible_indexed
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent
  returns ok:bool
  ensures
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (ok <==>
      CR.client_hello_offers_hybrid
        'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      CM.stored_client_hello_kex_group 'st0 == CryptoSpec.KexX25519)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  rewrite (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as (CR.connection_exactly d.DS.buffered_driver_server 'st0);
  let offered = CQ.read_client_hello_hybrid_offered d.DS.buffered_driver_server;
  let g = CQ.read_client_hello_kex_group d.DS.buffered_driver_server;
  rewrite (CR.connection_exactly d.DS.buffered_driver_server 'st0)
    as (S.connection_exactly d.DS.buffered_driver_server 'st0);
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  (offered && (g = CryptoSpec.KexX25519))
}

fn hybrid_server_hello_eligible
  (d:DS.buffered_driver)
  requires DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len
  returns ok:bool
  ensures DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pure (ok <==>
      CR.client_hello_offers_hybrid
        'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      CM.stored_client_hello_kex_group 'st0 == CryptoSpec.KexX25519)
{
  unfold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent. _;
  let ok = hybrid_server_hello_eligible_indexed d;
  fold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  ok
}

ghost
fn hybrid_group_supported
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent
  ensures
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (match 'st0.CS.cs_model.CS.model_config.CS.config_server with
          | Some cfg ->
            CS.named_group_offered cfg.CS.server_supported_groups T.X25519mlkem768
          | None -> False)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  (Ghost.reveal
    (DS.buffered_driver_canonical d).SP.canonical_server_supported_profile)
    'st0.CS.cs_wire_log.TLS13.ConnectionLog.raw_received
    'st0.CS.cs_wire_log.TLS13.ConnectionLog.raw_sent
    'st0
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity);
  fold (DS.buffered_driver_canonical_progress d 'st0);
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
}

fn read_hybrid_client_share
  (d:DS.buffered_driver)
  (out:array U8.t)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to out 'old_out **
    pure (B.length 'old_out == 1216)
  ensures exists* o.
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to out o **
    pure (B.length o == 1216 /\
          (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
           | Some ch ->
             (match CS.client_hello_hybrid_key_share ch with
              | Some k -> Seq.equal o k
              | None -> True)
           | None -> True))
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  rewrite (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as (CR.connection_exactly d.DS.buffered_driver_server 'st0);
  CQ.read_client_hello_hybrid_key_share d.DS.buffered_driver_server out;
  rewrite (CR.connection_exactly d.DS.buffered_driver_server 'st0)
    as (S.connection_exactly d.DS.buffered_driver_server 'st0);
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
}

fn hybrid_server_hello_ready
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent
  returns ok:bool
  ensures
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (ok <==> CQ.hybrid_server_hello_send_ready 'st0)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  rewrite (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as (CR.connection_exactly d.DS.buffered_driver_server 'st0);
  let ok = CQ.can_send_hybrid_server_hello_runtime d.DS.buffered_driver_server;
  rewrite (CR.connection_exactly d.DS.buffered_driver_server 'st0)
    as (S.connection_exactly d.DS.buffered_driver_server 'st0);
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  ok
}

let lemma_hybrid_can_select
  (st0:CS.connection_state)
  (payload:B.bytes)
  (rnd:B.bytes_of_len 32)
  (hsk:B.bytes_of_len 64)
  (k:B.bytes_of_len 1216)
  (share:B.bytes_of_len 1120)
  : Lemma
      (requires
        ST.server_local_event_input_ready st0 ST.LocalSelectServerParameters payload /\
        CR.client_hello_offers_hybrid st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
        (match st0.CS.cs_model.CS.model_config.CS.config_server with
         | Some cfg ->
           CS.named_group_offered cfg.CS.server_supported_groups T.X25519mlkem768
         | None -> False) /\
        (match st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
         | Some ch ->
           (match CS.client_hello_hybrid_key_share ch with
            | Some kk -> Seq.equal k kk
            | None -> True)
         | None -> True) /\
        Some? (KX.kex_server_share CryptoSpec.KexX25519MLKEM768 hsk k) /\
        (Some?.v (KX.kex_server_share CryptoSpec.KexX25519MLKEM768 hsk k) <: B.bytes)
          == share)
      (ensures
        Some? st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
        Some? st0.CS.cs_model.CS.model_config.CS.config_server /\
        (let sel = hybrid_selection_of st0 rnd hsk share in
         CM.can_select_server_parameters st0 sel /\
         CS.server_selected_kex_group sel == CryptoSpec.KexX25519 /\
         CR.server_selection_private_absent sel /\
         sel.CS.server_selected_signature_scheme ==
           CryptoSpec.credential_signature_scheme sel.CS.server_selected_credential /\
         CS.client_hello_hybrid_key_share sel.CS.server_selected_client_hello == Some k))
=
  lemma_select_server_parameters_ready_can_select st0 payload;
  let ch = Some?.v st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello in
  Seq.lemma_eq_elim k (Some?.v (CS.client_hello_hybrid_key_share ch))

let lemma_hybrid_derive_legal
  (st0:CS.connection_state)
  (sel:CS.server_handshake_selection)
  (hsk:B.bytes_of_len 64)
  (k:B.bytes_of_len 1216)
  (ss:CryptoSpec.kex_shared_secret_any)
  : Lemma
      (requires
        CM.can_select_server_parameters st0 sel /\
        sel.CS.server_key_share_private == None /\
        CS.server_selects_hybrid sel /\
        sel.CS.server_hybrid_private == Some hsk /\
        CS.client_hello_hybrid_key_share sel.CS.server_selected_client_hello == Some k /\
        KX.kex_server_shared CryptoSpec.KexX25519MLKEM768 hsk k == Some ss)
      (ensures
        CS.legal_event
          (CM.selected_server_parameters_state st0 sel).CS.cs_model
          (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret ss)))
=
  ()

#push-options "--fuel 4 --ifuel 2 --z3rlimit 60"
let lemma_hybrid_can_send
  (st:CS.connection_state)
  (sel:CS.server_handshake_selection)
  (rnd:B.bytes{Seq.length rnd == 32 /\ (rnd <: Seq.lseq U8.t 32) <> GSHbody.serverHello_body_cst})
  (share:B.bytes{Seq.length share == 1120})
  : Lemma
      (requires
        st.CS.cs_model.CS.model_control ==
          CS.ControlHandshaking CS.HsClientHelloReceived /\
        st.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint /\
        Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret /\
        st.CS.cs_model.CS.model_handshake.CS.hs_server_hello == None /\
        st.CS.cs_model.CS.model_handshake.CS.hs_server_selection == Some sel /\
        B.length st.CS.cs_model.CS.model_handshake.CS.hs_transcript + 1210 <=
          Bounds.max_transcript_len /\
        Seq.equal sel.CS.server_random rnd /\
        CS.server_selects_hybrid sel /\
        Some? sel.CS.server_hybrid_private /\
        (sel.CS.server_hybrid_share <: B.bytes) == share /\
        sel.CS.server_selected_cipher_suite == CM.server_selected_suite st)
      (ensures
        (let sh = SS.hybrid_server_hello_witness st rnd share in
         CM.can_send_server_hello st sh
           (CS.serialized_cleartext_tls_message
             (M.TlsHandshake (M.ServerHello sh)))))
=
  CM.lemma_server_selected_suite_supported st;
  SerH.lemma_poc_canonical_sh_hybrid rnd share
    (CM.stored_client_hello_session_id st) (CM.server_selected_suite st)
#pop-options

fn hybrid_select_once
  (d:DS.buffered_driver)
  (#sel:erased CS.server_handshake_selection)
  (#payload:erased B.bytes)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      network_out_len == DS.driver_network_out_capacity /\
      app_out_len == DS.driver_app_out_capacity /\
      ST.server_local_event_input_ready 'st0 ST.LocalSelectServerParameters payload /\
      CM.can_select_server_parameters 'st0 sel /\
      CS.server_selected_kex_group sel == CM.stored_client_hello_kex_group 'st0 /\
      CR.server_selection_private_absent sel /\
      sel.CS.server_selected_signature_scheme ==
        CryptoSpec.credential_signature_scheme sel.CS.server_selected_credential)
  ensures exists* st1 network_out_bytes app_out_bytes.
    DS.buffered_driver_indexed
      d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to network_out network_out_bytes **
    pts_to app_out app_out_bytes **
    pure (
      B.length network_out_bytes == SZ.v network_out_len /\
      B.length app_out_bytes == SZ.v app_out_len /\
      st1.CS.cs_wire_log.CL.raw_sent == 'st0.CS.cs_wire_log.CL.raw_sent /\
      st1 == CM.selected_server_parameters_state 'st0 sel)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  lemma_select_server_parameters_call_ready
    'st0 payload (Ghost.reveal 'old_network_out) (Ghost.reveal 'old_app_out);
  let resp =
    S.process_select_server_parameters
      d.DS.buffered_driver_server
      #sel
      network_out
      network_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      S.connection_exactly d.DS.buffered_driver_server st1 **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  SP.lemma_server_local_event_progress
    'st0 st1 resp ST.LocalSelectServerParameters B.empty network_out_bytes app_out_bytes;
  MR.update d.DS.buffered_driver_progress st1;
  fold (DS.buffered_driver_canonical_progress d st1);
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (DS.server_driver_config_matches_credentials
    st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  assert (pure (Some?
    st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection));
  assert (pure (DS.server_driver_supported_profile_selection
    st1
    (Ghost.reveal 'credential_identity)));
  assert (pure (ST.server_end_to_end_invariant st1));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_sent
    'st0.CS.cs_wire_log.CL.raw_sent));
  assert (pure (DS.server_driver_wire_logs_match_witness
    st1 (Ghost.reveal 'received) (Ghost.reveal 'sent) (Ghost.reveal 'committed) (BT.pending (Ghost.reveal 'model)) 'buffered_len));
  fold (DS.buffered_driver_indexed
    d st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)
    (BT.pending (Ghost.reveal 'model))
    'buffered_len
    (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  rewrite
    (DS.buffered_driver_indexed
      d st1
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (BT.pending (Ghost.reveal 'model))
      'buffered_len
      (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent))
    as
    (DS.buffered_driver_indexed
      d st1
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (Ghost.reveal 'buffered)
      'buffered_len
      (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
}

fn hybrid_derive_once
  (d:DS.buffered_driver)
  (shared_src:array U8.t)
  (#shared:erased CryptoSpec.kex_shared_secret_any)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to shared_src shared **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length (Ghost.reveal shared) == 64 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      CS.legal_event
        'st0.CS.cs_model
        (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret (Ghost.reveal shared))))
  ensures exists* st1 network_out_bytes app_out_bytes.
    DS.buffered_driver_indexed
      d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to shared_src shared **
    pts_to network_out network_out_bytes **
    pts_to app_out app_out_bytes **
    pure (
      B.length network_out_bytes == SZ.v network_out_len /\
      B.length app_out_bytes == SZ.v app_out_len /\
      st1.CS.cs_wire_log.CL.raw_sent == 'st0.CS.cs_wire_log.CL.raw_sent /\
      st1 == CM.derived_shared_secret_state 'st0 (Ghost.reveal shared))
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  rewrite (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as (SK.connection_exactly d.DS.buffered_driver_server 'st0);
  let resp =
    SK.process_derive_shared_secret_64
      d.DS.buffered_driver_server
      shared_src
      #shared
      network_out
      network_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      SK.connection_exactly d.DS.buffered_driver_server st1 **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  rewrite (SK.connection_exactly d.DS.buffered_driver_server st1)
    as (S.connection_exactly d.DS.buffered_driver_server st1);
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  SP.lemma_server_local_event_progress
    'st0 st1 resp ST.LocalDeriveSharedSecret (Ghost.reveal shared) network_out_bytes app_out_bytes;
  MR.update d.DS.buffered_driver_progress st1;
  fold (DS.buffered_driver_canonical_progress d st1);
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (DS.server_driver_config_matches_credentials
    st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  assert (pure (
    st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection));
  assert (pure (DS.server_driver_supported_profile_selection
    st1
    (Ghost.reveal 'credential_identity)));
  assert (pure (ST.server_end_to_end_invariant st1));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_sent
    'st0.CS.cs_wire_log.CL.raw_sent));
  assert (pure (DS.server_driver_wire_logs_match_witness
    st1 (Ghost.reveal 'received) (Ghost.reveal 'sent) (Ghost.reveal 'committed) (BT.pending (Ghost.reveal 'model)) 'buffered_len));
  fold (DS.buffered_driver_indexed
    d st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)
    (BT.pending (Ghost.reveal 'model))
    'buffered_len
    (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  rewrite
    (DS.buffered_driver_indexed
      d st1
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (BT.pending (Ghost.reveal 'model))
      'buffered_len
      (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent))
    as
    (DS.buffered_driver_indexed
      d st1
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity)
      (Ghost.reveal 'buffered)
      'buffered_len
      (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
}

fn hybrid_send_server_hello_once
  (d:DS.buffered_driver)
  (server_random:array U8.t)
  (hybrid_share:array U8.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pts_to server_random 'rnd **
    pts_to hybrid_share 'share **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'rnd == 32 /\
      B.length 'share == 1120 /\
      B.length 'old_app_out == SZ.v app_out_len /\
      Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello /\
      (Ghost.reveal 'rnd <: Seq.lseq U8.t 32) <> GSHbody.serverHello_body_cst /\
      (let sh = SS.hybrid_server_hello_witness 'st0 'rnd 'share in
       CM.can_send_server_hello
         'st0
         sh
         (CS.serialized_cleartext_tls_message
           (M.TlsHandshake (M.ServerHello sh)))))
  returns result:BN.local_write_result
  ensures exists* st1 app_out_bytes network_out_bytes.
    MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history (Ghost.reveal 'received)
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.BN.local_write_written))) **
    Interrupted.settled_indexed
      (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
      d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed
      (B.append 'st0.CS.cs_wire_log.CL.raw_sent
        (CPI.output_prefix network_out_bytes result.BN.local_write_written)) **
    pts_to server_random 'rnd **
    pts_to hybrid_share 'share **
    pts_to app_out app_out_bytes **
    pure (
      B.length app_out_bytes == SZ.v app_out_len /\
      SZ.v result.BN.local_write_written <= SZ.v result.BN.local_write_resp.ST.network_out_len /\
      SZ.v result.BN.local_write_resp.ST.network_out_len <= B.length network_out_bytes /\
      ST.server_local_event_end_to_end_correct 'st0 st1 result.BN.local_write_resp
        ST.LocalSendServerHello B.empty network_out_bytes app_out_bytes /\
      st1.CS.cs_model.CS.model_control ==
        CS.ControlHandshaking CS.HsServerHelloSent /\
      st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
        'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
      B.length 'rnd == 32 /\ B.length 'share == 1120 /\
      (Ghost.reveal 'rnd <: Seq.lseq U8.t 32) <> GSHbody.serverHello_body_cst /\
      (let sh = SS.hybrid_server_hello_witness 'st0 'rnd 'share in
       st1 == CM.sent_server_hello_state 'st0 sh
         (CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello sh)))) /\
      Sig.same 'st0 st1)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal 'sent));
  let mut driver_session_id = [| 0uy; 32sz |];
  rewrite (S.connection_exactly d.DS.buffered_driver_server 'st0)
    as (CR.connection_exactly d.DS.buffered_driver_server 'st0);
  let driver_sid_len = CQ.read_client_hello_session_id
    d.DS.buffered_driver_server driver_session_id;
  rewrite (CR.connection_exactly d.DS.buffered_driver_server 'st0)
    as (SS.connection_exactly d.DS.buffered_driver_server 'st0);
  // The X25519MLKEM768 ServerHello record is 63 + 1120 + |legacy_session_id|.
  let server_hello_out_len = 1183sz `SZ.add` driver_sid_len;
  let server_hello_vec = V.alloc 0uy server_hello_out_len;
  V.to_array_pts_to server_hello_vec;
  let resp =
    SS.process_send_hybrid_server_hello_from_arrays
      d.DS.buffered_driver_server
      server_random
      hybrid_share
      (V.vec_to_array server_hello_vec)
      server_hello_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      SS.connection_exactly d.DS.buffered_driver_server st1 **
      pts_to (V.vec_to_array server_hello_vec) network_out_bytes **
      pts_to app_out app_out_bytes);
  let sh = Ghost.hide (SS.hybrid_server_hello_witness 'st0 'rnd 'share);
  Seq.lemma_eq_elim network_out_bytes (CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello (Ghost.reveal sh))));
  rewrite (SS.connection_exactly d.DS.buffered_driver_server st1)
    as (S.connection_exactly d.DS.buffered_driver_server st1);
  Sig.local 'st0 st1 resp ST.LocalSendServerHello B.empty network_out_bytes app_out_bytes;
  assert (pure (st1.CS.cs_model.CS.model_control ==
    CS.ControlHandshaking CS.HsServerHelloSent));
  DS.lemma_local_event_wire_lengths
    'st0
    st1
    resp
    ST.LocalSendServerHello
    B.empty
    network_out_bytes
    app_out_bytes;
  let written =
    BT.write
      d.DS.buffered_driver_channel
      (V.vec_to_array server_hello_vec)
      resp.ST.network_out_len;
  assert (pure (SZ.v written <= B.length network_out_bytes));
  let sent_delta =
    Ghost.hide (CPI.output_prefix network_out_bytes written);
  assert (pure (Seq.equal
    (if SZ.v written <= B.length network_out_bytes
     then Seq.slice network_out_bytes 0 (SZ.v written)
     else B.empty)
    (Ghost.reveal sent_delta)));
  Seq.lemma_eq_elim
    (if SZ.v written <= B.length network_out_bytes
     then Seq.slice network_out_bytes 0 (SZ.v written)
     else B.empty)
    (Ghost.reveal sent_delta);
  rewrite
    (BT.is_buffered
      d.DS.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (B.append (Ghost.reveal 'sent)
        (if SZ.v written <= B.length network_out_bytes
         then Seq.slice network_out_bytes 0 (SZ.v written)
         else B.empty)))
    as
    (BT.is_buffered
      d.DS.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta)));
  tcp_history_note_write
    d.DS.buffered_driver_tcp_history
    (Ghost.hide (Ghost.reveal 'received))
    (Ghost.hide (Ghost.reveal 'sent))
    sent_delta;
  let sent' = Ghost.hide (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta));
  rewrite
    (BT.is_buffered
      d.DS.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta)))
    as
    (BT.is_buffered
      d.DS.buffered_driver_channel
      (Ghost.reveal 'model)
      (Ghost.reveal 'received)
      (Ghost.reveal 'committed)
      (Ghost.reveal sent'));
  rewrite
    (MR.pts_to
      d.DS.buffered_driver_tcp_history
      #1.0R
      (DS.server_driver_history
        (Ghost.reveal 'received)
        (B.append (Ghost.reveal 'sent) (Ghost.reveal sent_delta))))
    as
    (MR.pts_to
      d.DS.buffered_driver_tcp_history
      #1.0R
      (DS.server_driver_history (Ghost.reveal 'received) (Ghost.reveal sent')));
  assert (pure (Seq.equal (Ghost.reveal 'sent) 'st0.CS.cs_wire_log.CL.raw_sent));
  Seq.lemma_eq_elim (Ghost.reveal 'sent) 'st0.CS.cs_wire_log.CL.raw_sent;
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_sent
    (B.append 'st0.CS.cs_wire_log.CL.raw_sent
      (ST.response_network_out resp network_out_bytes))));
  assert (pure (Seq.equal
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received));
  Seq.lemma_eq_elim
    st1.CS.cs_wire_log.CL.raw_received
    'st0.CS.cs_wire_log.CL.raw_received;
  DS.lemma_server_local_event_received_exact_when_nonfailed
    'st0
    st1
    resp
    ST.LocalSendServerHello
    B.empty
    network_out_bytes
    app_out_bytes
    (Ghost.reveal 'received)
    (Ghost.reveal 'sent)
    (Ghost.reveal 'committed)
    (BT.pending (Ghost.reveal 'model))
    'buffered_len;
  assert (pure (DS.server_driver_wire_logs_match_witness
    st1 (Ghost.reveal 'received) st1.CS.cs_wire_log.CL.raw_sent (Ghost.reveal 'committed)
    (BT.pending (Ghost.reveal 'model)) 'buffered_len));
  unfold (DS.buffered_driver_canonical_progress d 'st0);
  SP.lemma_server_local_event_progress
    'st0
    st1
    resp
    ST.LocalSendServerHello
    B.empty
    network_out_bytes
    app_out_bytes;
  MR.update d.DS.buffered_driver_progress st1;
  fold (DS.buffered_driver_canonical_progress d st1);
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (DS.server_driver_config_matches_credentials
    st1
    (Ghost.reveal 'certificate_chain)
    (Ghost.reveal 'credential_identity)));
  assert (pure (
    st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection));
  assert (pure (DS.server_driver_supported_profile_selection
    st1
    (Ghost.reveal 'credential_identity)));
  rewrite (BT.is_buffered d.buffered_driver_channel
    (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed) (Ghost.reveal sent'))
    as (BT.is_buffered d.buffered_driver_channel (Ghost.reveal 'model) (Ghost.reveal 'received) (Ghost.reveal 'committed)
      (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written)));
  rewrite (MR.pts_to d.buffered_driver_tcp_history #1.0R
    (DS.server_driver_history (Ghost.reveal 'received) (Ghost.reveal sent')))
    as (MR.pts_to d.buffered_driver_tcp_history #1.0R
      (DS.server_driver_history (Ghost.reveal 'received)
        (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written))));
  MR.take_snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history (Ghost.reveal 'received)
      (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written)));
  rewrite (MR.snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history (Ghost.reveal 'received)
      (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written))))
    as (MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history (Ghost.reveal 'received)
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network_out_bytes written))));
  Interrupted.finish_write d written resp.ST.network_out_len 'buffered 'buffered_len;
  rewrite (Interrupted.settled_indexed (SZ.eq written resp.ST.network_out_len)
    d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed
    (Seq.append (Ghost.reveal 'sent) (CPI.output_prefix network_out_bytes written)))
    as (Interrupted.settled_indexed (SZ.eq written resp.ST.network_out_len)
      d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len 'model 'received 'committed
      (B.append 'st0.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network_out_bytes written)));
  V.to_vec_pts_to server_hello_vec;
  V.free server_hello_vec;
  ({ BN.local_write_resp = resp; BN.local_write_written = written })
}

private let hybrid_after_derive (before:CS.connection_state) (payload:B.bytes_of_len 128)
  (peer:B.bytes_of_len 1216) (share:B.bytes_of_len 1120) (ss:CryptoSpec.kex_shared_secret_any)
  (derived:CS.connection_state)
  : Lemma (requires Some? before.cs_model.model_config.config_server /\
      (match before.cs_model.model_handshake.hs_client_hello with
       | Some ch -> CS.client_hello_hybrid_key_share ch == Some peer | _ -> False) /\
      (let rnd = CL.raw_slice payload 0 32 in let seed = CL.raw_slice payload 64 128 in
       rnd <> GSHbody.serverHello_body_cst /\ KX.kex_server_share CryptoSpec.KexX25519MLKEM768 seed peer == Some share /\
       KX.kex_server_shared CryptoSpec.KexX25519MLKEM768 seed peer == Some ss /\
       derived == CM.derived_shared_secret_state
         (CM.selected_server_parameters_state before (hybrid_selection_of before rnd seed share)) ss))
    (ensures (let rnd = CL.raw_slice payload 0 32 in rnd <> GSHbody.serverHello_body_cst /\
      (~(CQ.hybrid_server_hello_send_ready derived) ==> hybrid_flight_correct before derived payload ServerFlightSendNotReady) /\
      (CQ.hybrid_server_hello_send_ready derived ==>
        (let sh = SS.hybrid_server_hello_witness derived rnd share in
         let sent = CM.sent_server_hello_state derived sh (CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello sh))) in
         hybrid_flight_correct before sent payload ServerFlightOk /\ hybrid_flight_correct before sent payload ServerFlightTransportFailed)))) =
  let Some ch = before.cs_model.model_handshake.hs_client_hello in ()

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
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent **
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
{
  reveal_opaque (`%server_hello_produced) server_hello_produced;
  retain_state_consistency d;
  let mut server_random = [| 0uy; 32sz |];
  let mut hybrid_private = [| 0uy; 64sz |];
  Mat.copy_server_random_and_hybrid_private_from_payload
    payload server_random hybrid_private;
  let rnd : erased (B.bytes_of_len 32) =
    Ghost.hide (CL.raw_slice (Ghost.reveal 'payload_bytes) 0 32);
  let hsk : erased (B.bytes_of_len 64) =
    Ghost.hide (CL.raw_slice (Ghost.reveal 'payload_bytes) 64 128);
  let mut client_share = [| 0uy; 1216sz |];
  read_hybrid_client_share d client_share;
  with k. assert (pts_to client_share k);
  Seq.lemma_eq_elim k (Some?.v (CS.client_hello_hybrid_key_share (Some?.v 'st0.CS.cs_model.CS.model_handshake.CS.hs_client_hello)));
  let mut hybrid_share = [| 0uy; 1120sz |];
  let mut shared = [| 0uy; 64sz |];
  let ok =
    KEX.kex_hybrid_server_encaps_runtime
      hybrid_private client_share hybrid_share shared;
  with share_b ss_b.
    assert (pts_to hybrid_share share_b ** pts_to shared ss_b);
  if ok {
    hybrid_group_supported d;
    let share : erased (B.bytes_of_len 1120) = Ghost.hide share_b;
    lemma_hybrid_can_select
      'st0 (Ghost.reveal 'payload_bytes) rnd hsk k share;
    let sel : erased CS.server_handshake_selection =
      Ghost.hide (hybrid_selection_of 'st0 rnd hsk share);
    let ss : erased CryptoSpec.kex_shared_secret_any = Ghost.hide ss_b;
    lemma_hybrid_derive_legal 'st0 sel hsk k ss;
    hybrid_select_once
      d
      #sel
      #(Ghost.reveal 'payload_bytes)
      network_out
      network_out_len
      app_out
      app_out_len;
    with st_selected. assert (DS.buffered_driver_indexed
      d st_selected 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent);
    assert (pure (selected_material_from_payload
      st_selected (Ghost.reveal 'payload_bytes)));
    assert (pure (
      Some? st_selected.CS.cs_model.CS.model_handshake.CS.hs_server_selection /\
      (Some?.v st_selected.CS.cs_model.CS.model_handshake.CS.hs_server_selection).
        CS.server_selected_group == T.X25519mlkem768));
    rewrite (pts_to shared ss_b) as (pts_to shared (Ghost.reveal ss));
    hybrid_derive_once
      d
      shared
      #ss
      network_out
      network_out_len
      app_out
      app_out_len;
    with st_derived. assert (DS.buffered_driver_indexed
      d st_derived 'certificate_chain 'credential_identity 'buffered 'buffered_len
      'model 'received 'committed 'sent);
    assert (pure (selected_material_from_payload
      st_derived (Ghost.reveal 'payload_bytes)));
    hybrid_after_derive 'st0 (Ghost.reveal 'payload_bytes) k (Ghost.reveal share) (Ghost.reveal ss) st_derived;
    let ready = hybrid_server_hello_ready d;
    if ready {
      lemma_hybrid_can_send st_derived sel rnd share;
      let write_result = hybrid_send_server_hello_once
        d server_random hybrid_share app_out app_out_len;
      let complete =
        SZ.eq write_result.BN.local_write_written write_result.BN.local_write_resp.ST.network_out_len;
      with st_sent sent_network sent_application.
        assert (Interrupted.settled_indexed
          (SZ.eq write_result.BN.local_write_written write_result.BN.local_write_resp.ST.network_out_len) d st_sent
          'certificate_chain 'credential_identity 'buffered 'buffered_len
          'model 'received 'committed
          (B.append st_derived.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix sent_network write_result.BN.local_write_written)) **
          pts_to app_out sent_application **
          MR.snapshot d.DS.buffered_driver_tcp_history
            (DS.server_driver_history 'received
              (B.append st_derived.CS.cs_wire_log.CL.raw_sent
                (CPI.output_prefix sent_network write_result.BN.local_write_written))));
      if complete {
        record_flight_output_indexed d #'st0 #st_derived #st_sent #sent_network #sent_application #B.empty
          write_result ServerFlightOk;
        ServerFlightOk
      } else {
        record_flight_output_indexed d #'st0 #st_derived #st_sent #sent_network #sent_application #B.empty
          write_result ServerFlightTransportFailed;
        ServerFlightTransportFailed
      }
    } else {
      empty_flight_output_indexed d #'st0 #st_derived ServerFlightSendNotReady;
      ServerFlightSendNotReady
    }
  } else {
    empty_flight_output_indexed d #'st0 #'st0 ServerFlightDeriveFailed;
    ServerFlightDeriveFailed
  }
}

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
{
  unfold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent. _;
  let result = select_derive_send_hybrid_server_hello_from_payload_once_indexed
    d payload payload_len network_out network_out_len app_out app_out_len;
  with st1 network_out_bytes app_out_bytes. _;
  forget_flight_input_indices d result;
  result
}
