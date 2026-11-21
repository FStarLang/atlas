module TLS13.Impl.Client.Driver.Core

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module A = Pulse.Lib.Array
module BT = Common.BufferedTCP
module BS = Common.BufferedStream
module C = TLS13.Impl.Client
module CChannel = TLS13.Impl.Client.ChannelImplementation
module CP = TLS13.Impl.Client.CanonicalProtocol
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CL = TLS13.ConnectionLog
module CQ = TLS13.Impl.ConnectionState.Queries
module CR = TLS13.Impl.ConnectionState.Repr
module CV = TLS13.Impl.Client.CertificateVerify
module CS = TLS13.Spec.StateMachine
module CSL = TLS13.ConnectionState.Lemmas
module CT = TLS13.Impl.Client.Types
module D = TLS13.Impl.Client.Drain
module CTypes = TLS13.Impl.CanonicalTypes
module EC = TLS13.Spec.Endpoint.Client
module ID = FStar.IndefiniteDescription
module L = TLS13.Impl.Messages
module M = TLS13.Messages
module MR = Pulse.Lib.MonotonicGhostRef
module CI = Common.ChannelImplementation
module CPI = Common.ProtocolImplementation
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec
module PK = TLS13.Impl.X509.PublicKey
module U64 = FStar.UInt64
module XF = TLS13.Impl.X509.Fields
module XV = TLS13.Impl.X509.Validate
module GCert = TLS13.Wire.Generated.Certificate
module Box = Pulse.Lib.Box
module R = Pulse.Lib.Reference
module Seq = FStar.Seq
module SeqP = FStar.Seq.Properties
module SM = TLS13.Spec.StateMachine.ClientTrace
module SZ = FStar.SizeT
module TChannel = TLS13.Impl.Channel
module U16 = FStar.UInt16
module U8 = FStar.UInt8
module V = Pulse.Lib.Vec
module DS = TLS13.Impl.Client.Driver.State
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module Interrupted = TLS13.Impl.Client.Driver.Interrupted
module LocalOutput = TLS13.Impl.Client.Driver.LocalOutput
module HLocal = TLS13.Impl.Handle.Local
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module RTrace = TLS13.Impl.Client.RandomTrace
module SP = TLS13.Impl.Client.StartPreservation
module STrace = TLS13.Impl.Client.StartTrace
module AT = TLS13.Impl.Client.ActionTrace
module HT = TLS13.Impl.Client.HandshakeTrace
module HTO = TLS13.Impl.Client.HandshakeTrace.Current
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module SnapshotOutput = TLS13.Impl.Client.HandshakeTrace.Output
open TLS13.Impl.Client.Driver.State

noextract
let driver_connection_frame_indexed
  (d:driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (pending_len:SZ.t)
  (model:BT.phys_buffer)
  (received committed sent:B.bytes)
  : slprop =
    buffered_driver_canonical_progress (driver_as_buffered d) st **
    BT.is_buffered d.driver_channel model received committed sent **
    MR.pts_to d.driver_tcp_history #1.0R (wire_history received sent) **
    pure (
      BT.same_storage d.driver_channel d.driver_storage /\
      BT.capacity model == SZ.v driver_rx_capacity /\
      client_driver_wire_logs_match_witness
        st received sent committed buffered pending_len /\
      Seq.equal buffered (BT.pending model) /\
      SZ.v pending_len == B.length (BT.pending model))

noextract
let driver_connection_frame
  (d:driver) (st:CS.connection_state) (buffered:B.bytes) (pending_len:SZ.t) : slprop =
  exists* model received committed sent.
    driver_connection_frame_indexed d st buffered pending_len model received committed sent

ghost
fn open_driver_connection_indexed
  (d:driver)
  requires buffered_driver_indexed (driver_as_buffered d)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent
  ensures C.connection_exactly d.driver_client 'st **
    driver_connection_frame_indexed d 'st 'buffered 'pending_len 'model 'received 'committed 'sent
{
  unfold (buffered_driver_indexed (driver_as_buffered d)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent);
  fold (driver_connection_frame_indexed d 'st 'buffered 'pending_len 'model 'received 'committed 'sent)
}

ghost
fn close_driver_connection_indexed
  (d:driver)
  requires C.connection_exactly d.driver_client 'st **
    driver_connection_frame_indexed d 'st 'buffered 'pending_len 'model 'received 'committed 'sent
  ensures buffered_driver_indexed (driver_as_buffered d)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent
{
  unfold (driver_connection_frame_indexed d 'st 'buffered 'pending_len 'model 'received 'committed 'sent);
  fold (buffered_driver_indexed (driver_as_buffered d)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent)
}

ghost
fn open_driver_connection
  (d:driver)
  requires driver_exactly d 'st 'buffered 'pending_len
  ensures
    C.connection_exactly d.driver_client 'st **
    driver_connection_frame d 'st 'buffered 'pending_len
{
  unfold (driver_exactly d 'st 'buffered 'pending_len);
  unfold (buffered_driver_exactly
    (driver_as_buffered d) 'st 'buffered 'pending_len);
  with model received committed sent. _;
  open_driver_connection_indexed d;
  fold (driver_connection_frame d 'st 'buffered 'pending_len);
}

ghost
fn close_driver_connection
  (d:driver)
  requires
    C.connection_exactly d.driver_client 'st **
    driver_connection_frame d 'st 'buffered 'pending_len
  ensures driver_exactly d 'st 'buffered 'pending_len
{
  unfold (driver_connection_frame d 'st 'buffered 'pending_len);
  with model received committed sent. _;
  close_driver_connection_indexed d;
  fold (buffered_driver_exactly
    (driver_as_buffered d) 'st 'buffered 'pending_len);
  fold (driver_exactly d 'st 'buffered 'pending_len);
}

noextract
let client_buffer_read_decision
  (resp:CT.client_buffer_response)
  =
  if resp.CT.response.CT.status == CT.NeedMoreInput
  then (BS.NeedMore <: BS.classification unit unit)
  else (BS.Reject () <: BS.classification unit unit)

let lemma_client_buffered_network_io_step_correct_intro
  (st0 st1:CS.connection_state)
  (result:buffered_network_io_result)
  (input old_network_out network_out old_app_out app_out:B.bytes)
  : Lemma
      (requires
        D.drained_network_bytes_end_to_end_correct
          st0
          st1
          result.buffered_network_io_buffered.buffered_network_read.network_read_buffer_resp
          input
          old_network_out
          network_out
          old_app_out
          app_out)
      (ensures
        client_buffered_network_io_step_correct
          st1 result network_out app_out)
=
  FStar.Classical.exists_intro
    (fun old_app_out' ->
      D.drained_network_bytes_end_to_end_correct
        st0 st1
        result.buffered_network_io_buffered.buffered_network_read.network_read_buffer_resp
        input old_network_out network_out old_app_out' app_out)
    old_app_out;
  FStar.Classical.exists_intro
    (fun old_network_out' ->
      exists old_app_out'.
        D.drained_network_bytes_end_to_end_correct
          st0 st1
          result.buffered_network_io_buffered.buffered_network_read.network_read_buffer_resp
          input old_network_out' network_out old_app_out' app_out)
    old_network_out;
  FStar.Classical.exists_intro
    (fun input' ->
      exists old_network_out' old_app_out'.
        D.drained_network_bytes_end_to_end_correct
          st0 st1
          result.buffered_network_io_buffered.buffered_network_read.network_read_buffer_resp
          input' old_network_out' network_out old_app_out' app_out)
    input;
  FStar.Classical.exists_intro
    (fun st_before ->
      exists input' old_network_out' old_app_out'.
        D.drained_network_bytes_end_to_end_correct
          st_before st1
          result.buffered_network_io_buffered.buffered_network_read.network_read_buffer_resp
          input' old_network_out' network_out old_app_out' app_out)
    st0

fn driver_control_snapshot_indexed
  (d:driver)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent
  returns snapshot:CR.control_snapshot
  ensures buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pure (CR.control_snapshot_matches snapshot 'st0)
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let snapshot = C.control_snapshot d.driver_client;
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  snapshot
}

fn driver_control_snapshot
  (d:driver)
  requires driver_exactly d 'st0 'buffered 'pending_len
  returns snapshot:CR.control_snapshot
  ensures driver_exactly d 'st0 'buffered 'pending_len **
          pure (CR.control_snapshot_matches snapshot 'st0)
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_control_snapshot_indexed d;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

(** Is the pending protected-handshake buffer drained?  See
    [TLS13.Impl.Client.protected_handshake_buffer_empty]. *)
fn driver_protected_handshake_buffer_empty_indexed
  (d:driver)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent
  returns empty:bool
  ensures buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pure (empty <==>
            CS.protected_handshake_buffer_empty 'st0.CS.cs_model)
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let empty = C.protected_handshake_buffer_empty d.driver_client;
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  empty
}

fn driver_protected_handshake_buffer_empty
  (d:driver)
  requires driver_exactly d 'st0 'buffered 'pending_len
  returns empty:bool
  ensures driver_exactly d 'st0 'buffered 'pending_len **
          pure (empty <==>
            CS.protected_handshake_buffer_empty 'st0.CS.cs_model)
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_protected_handshake_buffer_empty_indexed d;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

fn driver_copy_certificate_leaf_der_indexed
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_handshake_flight_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der with
                 | Some leaf ->
                   SZ.v copied_len == B.length leaf /\
                   Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) leaf
                 | None -> False))
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let copied_len =
    C.copy_certificate_leaf_der
      d.driver_client
      out
      out_len;
  with out_bytes.
    assert (CR.connection_exactly d.driver_client 'st0 **
            pts_to out out_bytes);
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  copied_len
}

fn driver_copy_certificate_leaf_der
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_handshake_flight_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          driver_exactly d 'st0 'buffered 'pending_len **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der with
                 | Some leaf ->
                   SZ.v copied_len == B.length leaf /\
                   Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) leaf
                 | None -> False))
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_copy_certificate_leaf_der_indexed d out out_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

(** Copy the peer's certificate chain out of the connection for the
    certificate validator.  The chain layout (entry [i] at
    [chain_out[offsets[i] .. offsets[i] + lens[i])], entry 0 the leaf) is the
    one [C.copy_certificate_chain] establishes. *)
fn driver_copy_certificate_chain_indexed
  (d:driver)
  (chain_out:array U8.t)
  (chain_out_len:SZ.t)
  (offsets_out:array SZ.t)
  (offsets_out_len:SZ.t)
  (lens_out:array SZ.t)
  (lens_out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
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
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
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
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let snapshot =
    C.copy_certificate_chain
      d.driver_client
      chain_out
      chain_out_len
      offsets_out
      offsets_out_len
      lens_out
      lens_out_len;
  with chain_bytes offsets lens.
    assert (CR.connection_exactly d.driver_client 'st0 **
            pts_to chain_out chain_bytes **
            pts_to offsets_out offsets **
            pts_to lens_out lens);
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  snapshot
}

fn driver_copy_certificate_chain
  (d:driver)
  (chain_out:array U8.t)
  (chain_out_len:SZ.t)
  (offsets_out:array SZ.t)
  (offsets_out_len:SZ.t)
  (lens_out:array SZ.t)
  (lens_out_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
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
          driver_exactly d 'st0 'buffered 'pending_len **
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
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_copy_certificate_chain_indexed d chain_out chain_out_len offsets_out offsets_out_len lens_out lens_out_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

fn driver_trust_anchors_capacity_indexed
  (d:driver)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent
  returns n:SZ.t
  ensures buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pure (SZ.v n == CR.trust_anchors_cap
                  'st0.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors)
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let n = CQ.trust_anchors_capacity d.driver_client;
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  n
}

fn driver_trust_anchors_capacity
  (d:driver)
  requires driver_exactly d 'st0 'buffered 'pending_len
  returns n:SZ.t
  ensures driver_exactly d 'st0 'buffered 'pending_len **
          pure (SZ.v n == CR.trust_anchors_cap
                  'st0.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors)
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_trust_anchors_capacity_indexed d;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

fn driver_copy_validation_config_indexed
  (d:driver)
  (name_out:array U8.t)
  (name_out_len:SZ.t)
  (anchors_out:array U8.t)
  (anchors_out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           pts_to name_out 'old_name_out **
           pts_to anchors_out 'old_anchors_out **
           pure (B.length 'old_name_out == SZ.v name_out_len /\
                 Bounds.max_hostname_len <= SZ.v name_out_len /\
                 B.length 'old_anchors_out == SZ.v anchors_out_len /\
                 CR.trust_anchors_cap
                   'st0.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors
                   <= SZ.v anchors_out_len)
  returns cfg:CQ.validation_config
  ensures exists* name_bytes anchors_bytes.
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pts_to name_out name_bytes **
          pts_to anchors_out anchors_bytes **
          pure (B.length name_bytes == SZ.v name_out_len /\
                B.length anchors_bytes == SZ.v anchors_out_len /\
                SZ.v cfg.CQ.validation_name_len <= B.length name_bytes /\
                SZ.v cfg.CQ.validation_anchors_len <= B.length anchors_bytes /\
                Seq.equal (Seq.slice name_bytes 0 (SZ.v cfg.CQ.validation_name_len))
                  'st0.CS.cs_model.CS.model_config.CS.config_server_name /\
                Seq.equal (Seq.slice anchors_bytes 0 (SZ.v cfg.CQ.validation_anchors_len))
                  'st0.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors /\
                SZ.v cfg.CQ.validation_time_seconds ==
                  'st0.CS.cs_model.CS.model_config.CS.config_validation_time.X.seconds_since_epoch /\
                (cfg.CQ.validation_is_client <==>
                  'st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint))
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let cfg =
    CQ.copy_validation_config d.driver_client name_out name_out_len anchors_out anchors_out_len;
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  cfg
}

fn driver_copy_validation_config
  (d:driver)
  (name_out:array U8.t)
  (name_out_len:SZ.t)
  (anchors_out:array U8.t)
  (anchors_out_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
           pts_to name_out 'old_name_out **
           pts_to anchors_out 'old_anchors_out **
           pure (B.length 'old_name_out == SZ.v name_out_len /\
                 Bounds.max_hostname_len <= SZ.v name_out_len /\
                 B.length 'old_anchors_out == SZ.v anchors_out_len /\
                 CR.trust_anchors_cap
                   'st0.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors
                   <= SZ.v anchors_out_len)
  returns cfg:CQ.validation_config
  ensures exists* name_bytes anchors_bytes.
          driver_exactly d 'st0 'buffered 'pending_len **
          pts_to name_out name_bytes **
          pts_to anchors_out anchors_bytes **
          pure (B.length name_bytes == SZ.v name_out_len /\
                B.length anchors_bytes == SZ.v anchors_out_len /\
                SZ.v cfg.CQ.validation_name_len <= B.length name_bytes /\
                SZ.v cfg.CQ.validation_anchors_len <= B.length anchors_bytes /\
                Seq.equal (Seq.slice name_bytes 0 (SZ.v cfg.CQ.validation_name_len))
                  'st0.CS.cs_model.CS.model_config.CS.config_server_name /\
                Seq.equal (Seq.slice anchors_bytes 0 (SZ.v cfg.CQ.validation_anchors_len))
                  'st0.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors /\
                SZ.v cfg.CQ.validation_time_seconds ==
                  'st0.CS.cs_model.CS.model_config.CS.config_validation_time.X.seconds_since_epoch /\
                (cfg.CQ.validation_is_client <==>
                  'st0.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint))
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_copy_validation_config_indexed d name_out name_out_len anchors_out anchors_out_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

let validation_accepted
  (st:CS.connection_state)
  (cert:GCert.certificate)
  (hostname anchors payload:B.bytes)
  (t:nat)
  : Lemma
    (requires
      st.CS.cs_model.CS.model_handshake.CS.hs_certificate == Some cert /\
      st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
      hostname == st.CS.cs_model.CS.model_config.CS.config_server_name /\
      anchors == st.CS.cs_model.CS.model_config.CS.config_trust_store.X.anchors /\
      t == st.CS.cs_model.CS.model_config.CS.config_validation_time.X.seconds_since_epoch /\
      XV.accepted hostname t anchors (Sem.certificate_entries cert) /\
      payload == FStar.List.Tot.hd (Sem.certificate_entries cert))
    (ensures CT.local_input_wf st CT.LocalValidateCertificate payload)
  = let cfg = st.CS.cs_model.CS.model_config in
    assert (cfg.CS.config_validation_time == { X.seconds_since_epoch = t });
    assert (cfg.CS.config_trust_store == { X.anchors = anchors })

(** Validate the peer's certificate chain against the configured trust
    anchors, server name and validation time -- with the verified validator
    [TLS13.Impl.X509.Validate] -- and on success copy the leaf, the validated
    peer's public key, into [payload]. *)
#push-options "--z3rlimit 10"
fn driver_validate_certificate_indexed
  (d:driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           pts_to payload 'old_payload **
           pure (B.length 'old_payload == SZ.v payload_len /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate)
  returns ok:bool
  ensures exists* payload_bytes.
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pts_to payload payload_bytes **
          pure (B.length payload_bytes == SZ.v payload_len /\
                ok == AT.certificate_decision 'st0 (SZ.v payload_len) /\
                (ok ==> CT.local_input_wf 'st0 CT.LocalValidateCertificate payload_bytes))
{
  let cert : erased GCert.certificate =
    Some?.v 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate;
  let chain_scratch = V.alloc 0uy L.max_certificate_chain_bytes_sz;
  let offsets_scratch = V.alloc 0sz L.max_certificate_chain_entries_sz;
  let lens_scratch = V.alloc 0sz L.max_certificate_chain_entries_sz;
  let name_scratch = V.alloc 0uy Bounds.max_hostname_len_sz;
  let anchors_cap = driver_trust_anchors_capacity_indexed d;
  let anchors_scratch = V.alloc 0uy anchors_cap;
  V.to_array_pts_to chain_scratch;
  V.to_array_pts_to offsets_scratch;
  V.to_array_pts_to lens_scratch;
  V.to_array_pts_to name_scratch;
  V.to_array_pts_to anchors_scratch;
  let snap =
    driver_copy_certificate_chain_indexed
      d
      (V.vec_to_array chain_scratch)
      L.max_certificate_chain_bytes_sz
      (V.vec_to_array offsets_scratch)
      L.max_certificate_chain_entries_sz
      (V.vec_to_array lens_scratch)
      L.max_certificate_chain_entries_sz;
  with chain_bytes offsets lens.
    assert (pts_to (V.vec_to_array chain_scratch) chain_bytes **
            pts_to (V.vec_to_array offsets_scratch) offsets **
            pts_to (V.vec_to_array lens_scratch) lens);
  let cfg =
    driver_copy_validation_config_indexed
      d
      (V.vec_to_array name_scratch)
      Bounds.max_hostname_len_sz
      (V.vec_to_array anchors_scratch)
      anchors_cap;
  with name_bytes anchors_bytes.
    assert (pts_to (V.vec_to_array name_scratch) name_bytes **
            pts_to (V.vec_to_array anchors_scratch) anchors_bytes);
  let valid =
    XV.validate_into
      (V.vec_to_array chain_scratch)
      snap.CR.certificate_chain_bytes_len
      (V.vec_to_array offsets_scratch)
      (V.vec_to_array lens_scratch)
      snap.CR.certificate_chain_cert_count
      (V.vec_to_array anchors_scratch)
      cfg.CQ.validation_anchors_len
      (V.vec_to_array name_scratch)
      cfg.CQ.validation_name_len
      cfg.CQ.validation_time_seconds
      payload
      payload_len
      #(Sem.certificate_entries cert);
  with payload_bytes. assert (pts_to payload payload_bytes);
  let ok = valid && cfg.CQ.validation_is_client;
  if ok {
    validation_accepted 'st0 cert
      (XF.cb name_bytes cfg.CQ.validation_name_len)
      (XF.cb anchors_bytes cfg.CQ.validation_anchors_len)
      payload_bytes
      (SZ.v cfg.CQ.validation_time_seconds);
    ()
  };
  V.to_vec_pts_to chain_scratch;
  V.to_vec_pts_to offsets_scratch;
  V.to_vec_pts_to lens_scratch;
  V.to_vec_pts_to name_scratch;
  V.to_vec_pts_to anchors_scratch;
  V.free chain_scratch;
  V.free offsets_scratch;
  V.free lens_scratch;
  V.free name_scratch;
  V.free anchors_scratch;
  ok
}

fn driver_validate_certificate
  (d:driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
           pts_to payload 'old_payload **
           pure (B.length 'old_payload == SZ.v payload_len /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate)
  returns ok:bool
  ensures exists* payload_bytes.
          driver_exactly d 'st0 'buffered 'pending_len **
          pts_to payload payload_bytes **
          pure (B.length payload_bytes == SZ.v payload_len /\
                ok == AT.certificate_decision 'st0 (SZ.v payload_len) /\
                (ok ==> CT.local_input_wf 'st0 CT.LocalValidateCertificate payload_bytes))
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_validate_certificate_indexed d payload payload_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}
#pop-options

fn driver_copy_certificate_verify_input_indexed
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input with
                 | Some input ->
                   SZ.v copied_len == B.length input /\
                   Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) input
                 | None -> False))
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let copied_len =
    C.copy_certificate_verify_input
      d.driver_client
      out
      out_len;
  with out_bytes.
    assert (CR.connection_exactly d.driver_client 'st0 **
            pts_to out out_bytes);
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  copied_len
}

fn driver_copy_certificate_verify_input
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          driver_exactly d 'st0 'buffered 'pending_len **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input with
                 | Some input ->
                   SZ.v copied_len == B.length input /\
                   Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) input
                 | None -> False))
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_copy_certificate_verify_input_indexed d out out_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

fn driver_copy_certificate_verify_signature_indexed
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 L.max_signature_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify)
  returns snapshot:CR.certificate_verify_signature_snapshot
  ensures exists* out_bytes.
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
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
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let snapshot =
    C.copy_certificate_verify_signature
      d.driver_client
      out
      out_len;
  with out_bytes.
    assert (CR.connection_exactly d.driver_client 'st0 **
            pts_to out out_bytes);
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  snapshot
}

fn driver_copy_certificate_verify_signature
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 L.max_signature_len <= SZ.v out_len /\
                 Some?
                   'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify)
  returns snapshot:CR.certificate_verify_signature_snapshot
  ensures exists* out_bytes.
          driver_exactly d 'st0 'buffered 'pending_len **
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
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_copy_certificate_verify_signature_indexed d out out_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

fn driver_can_verify_certificate_signature_indexed
  (d:driver)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent
  returns ok:bool
  ensures buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pure (ok <==> C.local_action_enabled 'st0 0 0 CT.LocalVerifyCertificateSignature)
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let ok = C.can_verify_certificate_signature d.driver_client;
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  ok
}

fn driver_can_verify_certificate_signature
  (d:driver)
  requires driver_exactly d 'st0 'buffered 'pending_len
  returns ok:bool
  ensures driver_exactly d 'st0 'buffered 'pending_len **
          pure (ok <==> C.local_action_enabled 'st0 0 0 CT.LocalVerifyCertificateSignature)
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_can_verify_certificate_signature_indexed d;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

fn driver_copy_validated_peer_public_key_indexed
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_public_key_len <= SZ.v out_len /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          buffered_driver_indexed (driver_as_buffered d)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer with
                 | Some peer ->
                   SZ.v copied_len == B.length peer.X.leaf_public_key /\
                   Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) peer.X.leaf_public_key
                 | None -> False))
{
  open_driver_connection_indexed d;
  rewrite (C.connection_exactly d.driver_client 'st0)
    as (CR.connection_exactly d.driver_client 'st0);
  let copied_len = C.copy_validated_peer_public_key d.driver_client out out_len;
  with out_bytes.
    assert (CR.connection_exactly d.driver_client 'st0 **
            pts_to out out_bytes);
  rewrite (CR.connection_exactly d.driver_client 'st0)
    as (C.connection_exactly d.driver_client 'st0);
  close_driver_connection_indexed d;
  copied_len
}

fn driver_copy_validated_peer_public_key
  (d:driver)
  (out:array U8.t)
  (out_len:SZ.t)
  requires driver_exactly d 'st0 'buffered 'pending_len **
           pts_to out 'old_out **
           pure (B.length 'old_out == SZ.v out_len /\
                 Bounds.max_public_key_len <= SZ.v out_len /\
                 Some? 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer)
  returns copied_len:SZ.t
  ensures exists* out_bytes.
          driver_exactly d 'st0 'buffered 'pending_len **
          pts_to out out_bytes **
          pure (B.length out_bytes == SZ.v out_len /\
                SZ.v copied_len <= B.length out_bytes /\
                (match 'st0.CS.cs_model.CS.model_handshake.CS.hs_validated_peer with
                 | Some peer ->
                   SZ.v copied_len == B.length peer.X.leaf_public_key /\
                   Seq.equal (Seq.slice out_bytes 0 (SZ.v copied_len)) peer.X.leaf_public_key
                 | None -> False))
{
  unfold (driver_exactly d 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_copy_validated_peer_public_key_indexed d out out_len;
  fold (buffered_driver_exactly (driver_as_buffered d) 'st0 'buffered 'pending_len);
  fold (driver_exactly d 'st0 'buffered 'pending_len);
  result
}

#push-options "--z3rlimit 10"

let ready_write_complete (result:ready_local_action_result) : bool =
  AT.write_complete result

let ready_action_sent (before:CS.connection_state) (network:B.bytes)
  (result:ready_local_action_result) : B.bytes =
  AT.sent before network result

let ready_action_ownership (d:top_driver) (before after:CS.connection_state)
  (network:B.bytes) (result:ready_local_action_result) (buffered:B.bytes) (pending_len:SZ.t) : slprop =
  Interrupted.after_write_sent (ready_write_complete result) (top_driver_as_buffered d)
    after buffered pending_len (ready_action_sent before network result)

let ready_action_ownership_indexed (d:top_driver) (model:BT.phys_buffer)
  (received committed:B.bytes) (before after:CS.connection_state)
  (network:B.bytes) (result:ready_local_action_result) (buffered:B.bytes) (pending_len:SZ.t) : slprop =
  Interrupted.settled_indexed (ready_write_complete result) (driver_as_buffered d.top_driver_core)
    after buffered pending_len model received committed (ready_action_sent before network result)

ghost fn forget_ready_input_indices (d:top_driver)
  requires ready_action_ownership_indexed d 'model 'received 'committed
    'before 'after 'network 'result 'buffered 'pending_len
  ensures ready_action_ownership d 'before 'after 'network 'result 'buffered 'pending_len
{
  unfold (ready_action_ownership_indexed d 'model 'received 'committed
    'before 'after 'network 'result 'buffered 'pending_len);
  Interrupted.package_write_sent (top_driver_as_buffered d) (ready_write_complete 'result);
  fold (ready_action_ownership d 'before 'after 'network 'result 'buffered 'pending_len)
}

ghost fn resume_current_indexed (d:top_driver) (complete:bool)
  requires Interrupted.settled_indexed complete (driver_as_buffered d.top_driver_core)
      'st 'buffered 'pending_len 'model 'received 'committed 'sent **
    pure complete
  ensures buffered_driver_indexed (driver_as_buffered d.top_driver_core)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent
{
  rewrite (Interrupted.settled_indexed complete (driver_as_buffered d.top_driver_core)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent)
    as (Interrupted.settled_indexed true (driver_as_buffered d.top_driver_core)
      'st 'buffered 'pending_len 'model 'received 'committed 'sent);
  unfold (Interrupted.settled_indexed true (driver_as_buffered d.top_driver_core)
    'st 'buffered 'pending_len 'model 'received 'committed 'sent)
}

ghost fn forget_ready_ownership (d:top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#network:B.bytes) (#result:ready_local_action_result)
  requires ready_action_ownership d before after network result 'buffered 'pending_len
  ensures Interrupted.top_after_write (ready_write_complete result) d after 'buffered 'pending_len
{
  unfold (ready_action_ownership d before after network result 'buffered 'pending_len);
  Interrupted.forget_sent (top_driver_as_buffered d) (ready_write_complete result);
  Interrupted.top_write d (ready_write_complete result);
}

ghost fn own_ready_complete_indexed (d:top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#network:B.bytes) (#application:B.bytes) (#result:ready_local_action_result)
  requires buffered_driver_indexed (driver_as_buffered d.top_driver_core)
      after 'buffered 'pending_len 'model 'received 'committed 'sent **
    pure (ready_write_complete result /\ AT.functional before after result network application)
  ensures ready_action_ownership_indexed d 'model 'received 'committed
    before after network result 'buffered 'pending_len
{
  AT.sent_complete before after result network application;
  unfold (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
    after 'buffered 'pending_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim 'sent after.CS.cs_wire_log.CL.raw_sent;
  fold (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
    after 'buffered 'pending_len 'model 'received 'committed 'sent);
  fold (Interrupted.settled_indexed true (driver_as_buffered d.top_driver_core)
    after 'buffered 'pending_len 'model 'received 'committed 'sent);
  rewrite (Interrupted.settled_indexed true (driver_as_buffered d.top_driver_core)
    after 'buffered 'pending_len 'model 'received 'committed 'sent)
    as (Interrupted.settled_indexed (ready_write_complete result) (driver_as_buffered d.top_driver_core)
      after 'buffered 'pending_len 'model 'received 'committed (ready_action_sent before network result));
  fold (ready_action_ownership_indexed d 'model 'received 'committed
    before after network result 'buffered 'pending_len)
}

ghost fn own_ready_complete (d:top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#network:B.bytes) (#application:B.bytes) (#result:ready_local_action_result)
  requires top_driver_exactly d after 'buffered 'pending_len **
    pure (ready_write_complete result /\ AT.functional before after result network application)
  ensures ready_action_ownership d before after network result 'buffered 'pending_len
{
  unfold (top_driver_exactly d after 'buffered 'pending_len);
  unfold (driver_exactly d.top_driver_core after 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) after 'buffered 'pending_len);
  with model received committed sent. _;
  own_ready_complete_indexed d #before #after #network #application #result;
  forget_ready_input_indices d;
}

let ready_action_observation (hist:MR.mref CI.io_history_preorder)
  (before:CS.connection_state) (network:B.bytes) (result:ready_local_action_result) : slprop =
  exists* received.
    MR.snapshot hist (wire_history received (ready_action_sent before network result))

ghost fn close_ready_observation
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#network:B.bytes) (#result:ready_local_action_result)
  (#received:B.bytes) (#sent:B.bytes)
  requires MR.snapshot hist (wire_history received sent) **
    pure (sent == ready_action_sent before network result)
  ensures ready_action_observation hist before network result
{
  rewrite (MR.snapshot hist (wire_history received sent))
    as (MR.snapshot hist (wire_history received (ready_action_sent before network result)));
  fold (ready_action_observation hist before network result);
}

ghost fn observe_ready_noop_indexed
  (d:top_driver) (#before:CS.connection_state) (#network:B.bytes) (#result:ready_local_action_result)
  requires buffered_driver_indexed (driver_as_buffered d.top_driver_core)
      before 'buffered 'pending_len 'model 'received 'committed 'sent **
    pure (not result.ready_local_processed)
  ensures buffered_driver_indexed (driver_as_buffered d.top_driver_core)
      before 'buffered 'pending_len 'model 'received 'committed 'sent **
    ready_action_observation d.top_driver_core.driver_tcp_history before network result
{
  unfold (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
    before 'buffered 'pending_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim 'sent before.CS.cs_wire_log.CL.raw_sent;
  MR.take_snapshot d.top_driver_core.driver_tcp_history (wire_history 'received 'sent);
  fold (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
    before 'buffered 'pending_len 'model 'received 'committed 'sent);
  close_ready_observation d.top_driver_core.driver_tcp_history #before #network #result #'received #'sent
}

ghost fn observe_ready_noop
  (d:top_driver) (#before:CS.connection_state) (#network:B.bytes) (#result:ready_local_action_result)
  requires top_driver_exactly d before 'buffered 'pending_len **
    pure (not result.ready_local_processed)
  ensures top_driver_exactly d before 'buffered 'pending_len **
    ready_action_observation d.top_driver_core.driver_tcp_history before network result
{
  unfold (top_driver_exactly d before 'buffered 'pending_len);
  unfold (driver_exactly d.top_driver_core before 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) before 'buffered 'pending_len);
  with model received committed sent. _;
  observe_ready_noop_indexed d #before #network #result;
  fold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) before 'buffered 'pending_len);
  fold (driver_exactly d.top_driver_core before 'buffered 'pending_len);
  fold (top_driver_exactly d before 'buffered 'pending_len);
}

noextract
let ready_action_trace
  (history:RT.trace) (before after:CS.connection_state)
  (result:ready_local_action_result) (final_history:RT.trace) : prop =
  AT.trace history before after result final_history

let local_start_preservation
  (before after:CS.connection_state) (resp:CT.client_response)
  (kind:CT.local_event_kind) (payload network_out app_out:B.bytes)
  : Lemma
      (requires CT.local_event_end_to_end_correct
        before after resp kind payload network_out app_out)
      (ensures kind <> CT.LocalStartHandshake ==> SP.same_start before after)
=
  if kind = CT.LocalStartHandshake then ()
  else SP.local before after resp kind payload network_out app_out

let ready_action_start_source
  (history:RT.trace) (before after:CS.connection_state)
  (result:ready_local_action_result) (final_history:RT.trace)
  : Lemma
      (requires ready_action_trace history before after result final_history)
      (ensures STrace.traced before after history final_history)
=
  if result.ready_local_processed then
    STrace.local before after result.ready_local_action.CT.next_local_kind
      result.ready_local_resp history final_history
  else STrace.unchanged before after history

let ready_action_trace_bounds
  (history:RT.trace) (before after:CS.connection_state)
  (result:ready_local_action_result) (final_history:RT.trace)
  : Lemma
      (requires ready_action_trace history before after result final_history)
      (ensures RTrace.bounded_trace 1
        (result.ready_local_processed &&
         result.ready_local_resp.CT.status = CT.IllegalTransition)
        history final_history)
=
  if result.ready_local_processed then
    RTrace.local history final_history before after
      result.ready_local_action.CT.next_local_kind result.ready_local_resp
  else
    RTrace.empty 1 false history

fn process_ready_internal_local_action_once_indexed
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d.top_driver_core)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
          GR.pts_to log 'history **
          pts_to empty_payload 'empty_payload_bytes **
          pts_to network_out 'old_network_out **
          pts_to app_out 'old_app_out **
          pure (B.length 'empty_payload_bytes == 0 /\
                B.length 'old_network_out == SZ.v network_out_len /\
                B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes app_out_bytes final_history.
           ready_action_ownership_indexed d 'model 'received 'committed 'st0 st1 network_out_bytes result 'buffered 'pending_len **
           GR.pts_to log final_history **
           pure (ready_action_trace 'history 'st0 st1 result final_history) **
           pure (AT.functional 'st0 st1 result network_out_bytes app_out_bytes) **
           pure (AT.internal_processed result) **
           pure (AT.internal_only result) **
           ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.CT.network_out_len /\
                 C.next_local_action_exact 'st0 (SZ.v network_out_len)
                   (SZ.v certificate_public_key_len) result.ready_local_action /\
                 C.next_local_action_sound
                   'st0
                   network_out_len
                   certificate_public_key_len
                   server_finished_payload_len
                   result.ready_local_action /\
                 (result.ready_local_processed ==>
                  result.ready_local_action.CT.next_local_ready == true /\
                  CT.local_event_end_to_end_correct
                    'st0
                    st1
                    result.ready_local_resp
                    result.ready_local_action.CT.next_local_kind
                    (Ghost.reveal 'empty_payload_bytes)
                    network_out_bytes
                    app_out_bytes /\
                  (result.ready_local_resp.CT.status == CT.StepOk ==>
                   SZ.v result.ready_local_written <=
                   SZ.v                   result.ready_local_resp.CT.network_out_len) /\
                  True) /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed == false ==> st1 == 'st0))
{
  unfold (buffered_driver_indexed
    (driver_as_buffered d.top_driver_core)
    'st0
    (Ghost.reveal 'buffered)
    (Ghost.reveal 'pending_len)
    'model
    'received
    'committed
    'sent);
  rewrite
    (C.connection_exactly d.top_driver_core.driver_client 'st0)
    as
    (CR.connection_exactly d.top_driver_core.driver_client 'st0);
  let action =
    C.next_local_action
      d.top_driver_core.driver_client
      network_out_len
      certificate_public_key_len
      server_finished_payload_len;
  rewrite
    (CR.connection_exactly d.top_driver_core.driver_client 'st0)
    as
    (C.connection_exactly d.top_driver_core.driver_client 'st0);
  fold (buffered_driver_indexed
    (driver_as_buffered d.top_driver_core)
    'st0
    (Ghost.reveal 'buffered)
    (Ghost.reveal 'pending_len)
    'model
    'received
    'committed
    'sent);
  assert (pure (C.next_local_action_sound
    'st0
    network_out_len
    certificate_public_key_len
    server_finished_payload_len
    action));
  assert (pure (forall (i:nat{i < B.length (Ghost.reveal 'empty_payload_bytes)}).
    Seq.index (Ghost.reveal 'empty_payload_bytes) i == Seq.index B.empty i));
  Seq.lemma_eq_intro (Ghost.reveal 'empty_payload_bytes) B.empty;
  let no_op_resp = {
    CT.network_out_len = 0sz;
    CT.app_out_len = 0sz;
    CT.status = CT.NeedMoreInput;
  };
  let ready = action.CT.next_local_ready;
  if ready {
    assert (pure (action.CT.next_local_ready == true));
    let needs_external_payload =
      action.CT.next_local_kind = CT.LocalValidateCertificate ||
      action.CT.next_local_kind = CT.LocalVerifyCertificateSignature;
    if needs_external_payload {
      assert (pure ('st0.CS.cs_model.CS.model_config ==
        'st0.CS.cs_model.CS.model_config));
      assert (pure ('st0 == 'st0));
      let result = {
        ready_local_action = action;
        ready_local_processed = false;
        ready_local_resp = no_op_resp;
        ready_local_written = 0sz;
      };
      AT.from_payload 'st0 'st0 result B.empty 'old_network_out 'old_app_out;
      observe_ready_noop_indexed d #'st0 #'old_network_out #result;
      own_ready_complete_indexed d #'st0 #'st0 #'old_network_out #'old_app_out #result;
      result
    } else {
      assert (pure (C.next_local_action_internal_input_ready 'st0 action));
      assert (pure (internal_local_action_kind action.CT.next_local_kind));
      lemma_ready_internal_action_empty_payload_wf
        'st0
        network_out_len
        certificate_public_key_len
        server_finished_payload_len
        action
        (Ghost.reveal 'empty_payload_bytes);
      assert (pure (CT.local_input_wf
        'st0
        action.CT.next_local_kind
        (Ghost.reveal 'empty_payload_bytes)));
      let write_result =
        BN.process_local_event_indexed
          #log
          (top_driver_as_buffered d)
          action.CT.next_local_kind
          empty_payload
          0sz
          network_out
          network_out_len
          app_out
          app_out_len;
      with st1 network_out_bytes app_out_bytes.
        assert (Interrupted.settled_indexed
                  (SZ.eq write_result.local_write_written write_result.local_write_resp.CT.network_out_len)
                  (driver_as_buffered d.top_driver_core)
                  st1
                  (Ghost.reveal 'buffered)
                  (Ghost.reveal 'pending_len) 'model 'received 'committed
                  (B.append 'st0.CS.cs_wire_log.CL.raw_sent
                    (CPI.output_prefix network_out_bytes write_result.local_write_written)) **
                pts_to empty_payload 'empty_payload_bytes **
                pts_to network_out network_out_bytes **
                pts_to app_out app_out_bytes);
      assert (MR.snapshot d.top_driver_core.driver_tcp_history
          (wire_history 'received (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes write_result.local_write_written))));
      unfold (HLocal.traced_local_event log 'history 'st0 st1
        action.CT.next_local_kind write_result.local_write_resp);
      with final_history. assert (GR.pts_to log final_history);
      assert (pure (CT.local_event_end_to_end_correct
        'st0
        st1
        write_result.local_write_resp
        action.CT.next_local_kind
        (Ghost.reveal 'empty_payload_bytes)
        network_out_bytes
        app_out_bytes));
      CT.lemma_local_event_end_to_end_correct_preserves_config
        'st0
        st1
        write_result.local_write_resp
        action.CT.next_local_kind
        (Ghost.reveal 'empty_payload_bytes)
        network_out_bytes
        app_out_bytes;
      local_start_preservation 'st0 st1 write_result.local_write_resp
        action.CT.next_local_kind (Ghost.reveal 'empty_payload_bytes)
        network_out_bytes app_out_bytes;
      assert (pure (st1.CS.cs_model.CS.model_config ==
        'st0.CS.cs_model.CS.model_config));
      assert (pure (write_result.local_write_resp.CT.status == CT.StepOk ==>
        SZ.v write_result.local_write_written <=
        SZ.v write_result.local_write_resp.CT.network_out_len));
      let result = {
        ready_local_action = action;
        ready_local_processed = true;
        ready_local_resp = write_result.local_write_resp;
        ready_local_written = write_result.local_write_written;
      };
      AT.from_payload 'st0 st1 result 'empty_payload_bytes network_out_bytes app_out_bytes;
      close_ready_observation d.top_driver_core.driver_tcp_history #'st0 #network_out_bytes #result
        #'received #(B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes write_result.local_write_written));
      rewrite (Interrupted.settled_indexed
        (SZ.eq write_result.local_write_written write_result.local_write_resp.CT.network_out_len)
        (driver_as_buffered d.top_driver_core) st1 'buffered 'pending_len 'model 'received 'committed
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes write_result.local_write_written)))
        as (Interrupted.settled_indexed (ready_write_complete result) (driver_as_buffered d.top_driver_core)
          st1 'buffered 'pending_len 'model 'received 'committed (ready_action_sent 'st0 network_out_bytes result));
      fold (ready_action_ownership_indexed d 'model 'received 'committed 'st0 st1 network_out_bytes result 'buffered 'pending_len);
      result
    }
  } else {
    assert (pure ('st0.CS.cs_model.CS.model_config ==
      'st0.CS.cs_model.CS.model_config));
    assert (pure ('st0 == 'st0));
    let result = {
      ready_local_action = action;
      ready_local_processed = false;
      ready_local_resp = no_op_resp;
      ready_local_written = 0sz;
    };
    AT.from_payload 'st0 'st0 result B.empty 'old_network_out 'old_app_out;
    observe_ready_noop_indexed d #'st0 #'old_network_out #result;
    own_ready_complete_indexed d #'st0 #'st0 #'old_network_out #'old_app_out #result;
    result
  }
}

fn process_ready_internal_local_action_once_traced
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
          GR.pts_to log 'history **
          pts_to empty_payload 'empty_payload_bytes **
          pts_to network_out 'old_network_out **
          pts_to app_out 'old_app_out **
          pure (B.length 'empty_payload_bytes == 0 /\
                B.length 'old_network_out == SZ.v network_out_len /\
                B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes app_out_bytes final_history.
           ready_action_ownership d 'st0 st1 network_out_bytes result 'buffered 'pending_len **
           GR.pts_to log final_history **
           pure (ready_action_trace 'history 'st0 st1 result final_history) **
           pure (AT.functional 'st0 st1 result network_out_bytes app_out_bytes) **
           ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.CT.network_out_len /\
                 C.next_local_action_sound
                   'st0
                   network_out_len
                   certificate_public_key_len
                   server_finished_payload_len
                   result.ready_local_action /\
                 (result.ready_local_processed ==>
                  result.ready_local_action.CT.next_local_ready == true /\
                  CT.local_event_end_to_end_correct
                    'st0
                    st1
                    result.ready_local_resp
                    result.ready_local_action.CT.next_local_kind
                    (Ghost.reveal 'empty_payload_bytes)
                    network_out_bytes
                    app_out_bytes /\
                  (result.ready_local_resp.CT.status == CT.StepOk ==>
                   SZ.v result.ready_local_written <=
                   SZ.v                   result.ready_local_resp.CT.network_out_len) /\
                  True) /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed == false ==> st1 == 'st0))
{
  unfold (top_driver_exactly d 'st0 'buffered 'pending_len);
  unfold (driver_exactly d.top_driver_core 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = process_ready_internal_local_action_once_indexed #log d empty_payload network_out network_out_len certificate_public_key_len server_finished_payload_len app_out app_out_len;
  forget_ready_input_indices d;
  result
}

fn process_ready_internal_local_action_once
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
          pts_to empty_payload 'empty_payload_bytes **
          pts_to network_out 'old_network_out **
          pts_to app_out 'old_app_out **
          pure (B.length 'empty_payload_bytes == 0 /\
                B.length 'old_network_out == SZ.v network_out_len /\
                B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes app_out_bytes.
           Interrupted.top_after_write (ready_write_complete result) d st1 'buffered 'pending_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 C.next_local_action_sound
                   'st0 network_out_len certificate_public_key_len
                   server_finished_payload_len result.ready_local_action /\
                 (result.ready_local_processed ==>
                  result.ready_local_action.CT.next_local_ready == true /\
                  CT.local_event_end_to_end_correct 'st0 st1
                    result.ready_local_resp result.ready_local_action.CT.next_local_kind
                    (Ghost.reveal 'empty_payload_bytes) network_out_bytes app_out_bytes /\
                  (result.ready_local_resp.CT.status == CT.StepOk ==>
                   SZ.v result.ready_local_written <=
                   SZ.v result.ready_local_resp.CT.network_out_len) /\
                  True) /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed == false ==> st1 == 'st0))
{
  let log = GR.alloc #RT.trace [];
  let result = process_ready_internal_local_action_once_traced #log d
    empty_payload network_out network_out_len certificate_public_key_len
    server_finished_payload_len app_out app_out_len;
  forget_ready_ownership d;
  with network_out_bytes. assert (pts_to network_out network_out_bytes);
  unfold (ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result);
  with final_history. assert (GR.pts_to log final_history);
  GR.free log;
  result
}

#pop-options

let lemma_ready_local_action_progress
  (st0 st1:CS.connection_state)
  (result:ready_local_action_result)
  (payload network_out app_out:B.bytes)
  : Lemma
      (requires
        (result.ready_local_processed ==>
          CT.local_event_end_to_end_correct
            st0
            st1
            result.ready_local_resp
            result.ready_local_action.CT.next_local_kind
            payload
            network_out
            app_out) /\
        (result.ready_local_processed == false ==> st1 == st0))
      (ensures
        EC.client_progress_preorder #CTypes.client_local_event st0 st1)
=
  if result.ready_local_processed then
    CP.lemma_client_local_progress
      st0
      st1
      {
        CTypes.client_local_kind = result.ready_local_action.CT.next_local_kind;
        CTypes.client_local_payload = payload;
      }
      result.ready_local_resp
      network_out
      app_out
  else
    assert (EC.client_progress_preorder #CTypes.client_local_event st0 st1)

fn driver_handshake_step_indexed
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d.top_driver_core)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           GR.pts_to log 'history **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes app_out_bytes final_history.
           ready_action_ownership_indexed d 'model 'received 'committed 'st0 st1 network_out_bytes result 'buffered 'pending_len **
           GR.pts_to log final_history **
           pure (ready_action_trace 'history 'st0 st1 result final_history) **
           pure (AT.functional 'st0 st1 result network_out_bytes app_out_bytes) **
           pure (AT.internal_processed result) **
           pure (AT.internal_only result) **
           ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.CT.network_out_len /\
                 C.next_local_action_exact 'st0 (SZ.v network_out_len)
                   (SZ.v certificate_public_key_len) result.ready_local_action /\
                 C.next_local_action_sound
                   'st0
                   network_out_len
                   certificate_public_key_len
                   server_finished_payload_len
                   result.ready_local_action /\
                 (result.ready_local_processed ==>
                  result.ready_local_action.CT.next_local_ready == true /\
                  CT.local_event_end_to_end_correct
                    'st0
                    st1
                    result.ready_local_resp
                    result.ready_local_action.CT.next_local_kind
                    (Ghost.reveal 'empty_payload_bytes)
                    network_out_bytes
                    app_out_bytes /\
                  (result.ready_local_resp.CT.status == CT.StepOk ==>
                   SZ.v result.ready_local_written <=
                   SZ.v                   result.ready_local_resp.CT.network_out_len) /\
                  True) /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed == false ==> st1 == 'st0))
{
  let result =
    process_ready_internal_local_action_once_indexed
      #log
      d
      empty_payload
      network_out
      network_out_len
      certificate_public_key_len
      server_finished_payload_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (ready_action_ownership_indexed d 'model 'received 'committed 'st0 st1 network_out_bytes result
              (Ghost.reveal 'buffered) (Ghost.reveal 'pending_len) **
            pts_to empty_payload 'empty_payload_bytes **
            pts_to network_out network_out_bytes **
            pts_to app_out app_out_bytes);
  lemma_ready_local_action_result_preserves_config
    'st0
    st1
    result
    (Ghost.reveal 'empty_payload_bytes)
    network_out_bytes
    app_out_bytes;
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  result
}

fn driver_handshake_step_traced
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
           GR.pts_to log 'history **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes app_out_bytes final_history.
           ready_action_ownership d 'st0 st1 network_out_bytes result 'buffered 'pending_len **
           GR.pts_to log final_history **
           pure (ready_action_trace 'history 'st0 st1 result final_history) **
           pure (AT.functional 'st0 st1 result network_out_bytes app_out_bytes) **
           ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.CT.network_out_len /\
                 C.next_local_action_sound
                   'st0
                   network_out_len
                   certificate_public_key_len
                   server_finished_payload_len
                   result.ready_local_action /\
                 (result.ready_local_processed ==>
                  result.ready_local_action.CT.next_local_ready == true /\
                  CT.local_event_end_to_end_correct
                    'st0
                    st1
                    result.ready_local_resp
                    result.ready_local_action.CT.next_local_kind
                    (Ghost.reveal 'empty_payload_bytes)
                    network_out_bytes
                    app_out_bytes /\
                  (result.ready_local_resp.CT.status == CT.StepOk ==>
                   SZ.v result.ready_local_written <=
                   SZ.v                   result.ready_local_resp.CT.network_out_len) /\
                  True) /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed == false ==> st1 == 'st0))
{
  unfold (top_driver_exactly d 'st0 'buffered 'pending_len);
  unfold (driver_exactly d.top_driver_core 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = driver_handshake_step_indexed #log d empty_payload network_out network_out_len certificate_public_key_len server_finished_payload_len app_out app_out_len;
  forget_ready_input_indices d;
  result
}

fn driver_handshake_step
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes app_out_bytes.
           Interrupted.top_after_write (ready_write_complete result) d st1 'buffered 'pending_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 C.next_local_action_sound
                   'st0 network_out_len certificate_public_key_len
                   server_finished_payload_len result.ready_local_action /\
                 (result.ready_local_processed ==>
                  result.ready_local_action.CT.next_local_ready == true /\
                  CT.local_event_end_to_end_correct 'st0 st1
                    result.ready_local_resp result.ready_local_action.CT.next_local_kind
                    (Ghost.reveal 'empty_payload_bytes) network_out_bytes app_out_bytes /\
                  (result.ready_local_resp.CT.status == CT.StepOk ==>
                   SZ.v result.ready_local_written <=
                   SZ.v result.ready_local_resp.CT.network_out_len) /\
                  True) /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed == false ==> st1 == 'st0))
{
  let log = GR.alloc #RT.trace [];
  let result = driver_handshake_step_traced #log d empty_payload
    network_out network_out_len certificate_public_key_len
    server_finished_payload_len app_out app_out_len;
  forget_ready_ownership d;
  with network_out_bytes. assert (pts_to network_out network_out_bytes);
  unfold (ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result);
  with final_history. assert (GR.pts_to log final_history);
  GR.free log;
  result
}

fn rec driver_drain_local_actions
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: driver_drain_result
  ensures exists* st1 network_out_bytes app_out_bytes.
           Interrupted.top_after_write (ready_write_complete result.driver_drain_last)
             d st1 'buffered 'pending_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 (result.driver_drain_last.ready_local_processed \/
                  result.driver_drain_last.ready_local_written == 0sz) /\
                 (result.driver_drain_exhausted ==>
                  result.driver_drain_last.ready_local_processed == false /\
                  result.driver_drain_last.ready_local_written == 0sz))
  decreases (SZ.v fuel)
{
  let no_op_action = {
    CT.next_local_ready = false;
    CT.next_local_kind = CT.LocalFail;
    CT.next_local_payload = CT.LocalPayloadNone;
  };
  let no_op_resp = {
    CT.network_out_len = 0sz;
    CT.app_out_len = 0sz;
    CT.status = CT.NeedMoreInput;
  };
  let no_op_last = {
    ready_local_action = no_op_action;
    ready_local_processed = false;
    ready_local_resp = no_op_resp;
    ready_local_written = 0sz;
  };
  if (fuel = 0sz) {
    assert (pure (false == false /\ 0sz == 0sz));
    Interrupted.keep_top_live d (ready_write_complete no_op_last);
    ({
      driver_drain_last = no_op_last;
      driver_drain_exhausted = true;
    })
  } else {
    assert (pure (0 < SZ.v fuel));
    let step =
      driver_handshake_step
        d
        empty_payload
        network_out
        network_out_len
        certificate_public_key_len
        server_finished_payload_len
        app_out
        app_out_len;
    with st1 network_out_bytes app_out_bytes.
      assert (Interrupted.top_after_write (ready_write_complete step) d st1
                (Ghost.reveal 'buffered) (Ghost.reveal 'pending_len) **
              pts_to empty_payload 'empty_payload_bytes **
              pts_to network_out network_out_bytes **
              pts_to app_out app_out_bytes);
    assert (pure (B.length network_out_bytes == SZ.v network_out_len));
    assert (pure (B.length app_out_bytes == SZ.v app_out_len));
    assert (pure (step.ready_local_processed \/
      step.ready_local_written == 0sz));
    let proceed =
      step.ready_local_processed &&
      ready_write_complete step &&
      step.ready_local_resp.CT.status = CT.StepOk;
    if proceed {
      Interrupted.resume_top d (ready_write_complete step);
      let next_fuel = SZ.sub fuel 1sz;
      assert (pure (SZ.v next_fuel < SZ.v fuel));
      let result =
        driver_drain_local_actions
          d
          empty_payload
          network_out
          network_out_len
          certificate_public_key_len
          server_finished_payload_len
          app_out
          app_out_len
          next_fuel;
      result
    } else {
      ({
        driver_drain_last = step;
        driver_drain_exhausted = false;
      })
    }
  }
}

fn driver_progress_buffered_network_step_indexed
  (d:top_driver)
  (buffered_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires BN.received_indexed (top_driver_as_buffered d)
             'st0 'buffered buffered_len 'received **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (
             B.length 'old_network_out == SZ.v network_out_len /\
             B.length 'old_app_out == SZ.v app_out_len /\
             L.max_record_fragment_len <= SZ.v app_out_len)
  returns result:BN.completed_drive
  ensures exists* st1 buffered_after network_out_bytes app_out_bytes.
           BN.received_indexed (top_driver_as_buffered d)
             st1 buffered_after result.BN.completed_drive_pending_len
             (BS.received_after 'received
               (Ghost.reveal result.BN.completed_drive_read_chunks)) **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (
             Ghost.reveal result.BN.completed_drive_read_start == 'received /\
             Ghost.reveal result.BN.completed_drive_read_fuel == fuel /\
             List.length (Ghost.reveal result.BN.completed_drive_read_chunks) +
               SZ.v (BS.drive_fuel_left result.BN.completed_drive_outcome) == SZ.v fuel /\
             B.length buffered_after == SZ.v result.BN.completed_drive_pending_len /\
             B.length network_out_bytes == SZ.v network_out_len /\
             B.length app_out_bytes == SZ.v app_out_len /\
             st1.CS.cs_model.CS.model_config == 'st0.CS.cs_model.CS.model_config /\
             (CT.client_end_to_end_invariant 'st0 ==> CT.client_end_to_end_invariant st1) /\
             BN.completed_drive_correct 'st0 st1
               'old_network_out network_out_bytes 'old_app_out app_out_bytes result)
{
  let read_log = GR.alloc #(list B.bytes) [];
  let result = BN.drive_traced #read_log (top_driver_as_buffered d)
    network_out network_out_len app_out app_out_len buffered_len fuel;
  with chunks st1 buffered_after network_out_bytes app_out_bytes.
    assert (GR.pts_to read_log (List.append [] chunks) **
      BN.received_indexed (top_driver_as_buffered d) st1 buffered_after
        result.BN.completed_drive_pending_len (BS.received_after 'received chunks) **
      pts_to network_out network_out_bytes ** pts_to app_out app_out_bytes);
  GR.free read_log;
  rewrite (BN.received_indexed (top_driver_as_buffered d) st1 buffered_after
    result.BN.completed_drive_pending_len (BS.received_after 'received chunks))
    as (BN.received_indexed (top_driver_as_buffered d) st1 buffered_after
      result.BN.completed_drive_pending_len
      (BS.received_after 'received (Ghost.reveal result.BN.completed_drive_read_chunks)));
  result
}

fn driver_progress_buffered_network_step
  (d:top_driver)
  (buffered_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires top_driver_exactly d 'st0 'buffered buffered_len **
           pts_to network_out 'old_network_out **
           pts_to app_out 'old_app_out **
           pure (
             B.length 'old_network_out == SZ.v network_out_len /\
             B.length 'old_app_out == SZ.v app_out_len /\
             L.max_record_fragment_len <= SZ.v app_out_len)
  returns result:BN.completed_drive
  ensures exists* st1 buffered_after network_out_bytes app_out_bytes.
           top_driver_exactly
             d
             st1
             buffered_after
             result.BN.completed_drive_pending_len **
           pts_to network_out network_out_bytes **
           pts_to app_out app_out_bytes **
           pure (
             B.length buffered_after ==
               SZ.v result.BN.completed_drive_pending_len /\
             B.length network_out_bytes == SZ.v network_out_len /\
             B.length app_out_bytes == SZ.v app_out_len /\
             st1.CS.cs_model.CS.model_config ==
               'st0.CS.cs_model.CS.model_config /\
             (CT.client_end_to_end_invariant 'st0 ==>
              CT.client_end_to_end_invariant st1) /\
             BN.completed_drive_correct
               'st0
               st1
               'old_network_out
               network_out_bytes
               'old_app_out
               app_out_bytes
               result)
{
  unfold (top_driver_exactly d 'st0 'buffered buffered_len);
  unfold (driver_exactly d.top_driver_core 'st0 'buffered buffered_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core)
    'st0 'buffered buffered_len);
  with model received committed sent. _;
  fold (BN.received_indexed (top_driver_as_buffered d) 'st0 'buffered buffered_len received);
  let result =
    driver_progress_buffered_network_step_indexed
      d
      buffered_len
      network_out
      network_out_len
      app_out
      app_out_len
      fuel;
  with st1 buffered_after network_out_bytes app_out_bytes.
    assert (
      BN.received_indexed (top_driver_as_buffered d) st1 buffered_after
        result.BN.completed_drive_pending_len
        (BS.received_after received (Ghost.reveal result.BN.completed_drive_read_chunks)) **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  unfold (BN.received_indexed (top_driver_as_buffered d) st1 buffered_after
    result.BN.completed_drive_pending_len
    (BS.received_after received (Ghost.reveal result.BN.completed_drive_read_chunks)));
  with final_model final_committed final_sent. _;
  fold (buffered_driver_exactly (driver_as_buffered d.top_driver_core)
    st1 buffered_after result.BN.completed_drive_pending_len);
  fold (driver_exactly d.top_driver_core st1 buffered_after result.BN.completed_drive_pending_len);
  fold (top_driver_exactly d st1 buffered_after result.BN.completed_drive_pending_len);
  result
}

#push-options "--fuel 2 --ifuel 1 --z3rlimit 10"
let normalize_certificate_capacity (st:CS.connection_state) (network_len certificate_len:nat)
  (action:CT.next_local_action)
  : Lemma
      (requires certificate_len <= Bounds.max_public_key_len /\
        C.next_local_action_exact st network_len certificate_len action)
      (ensures C.next_local_action_exact st network_len 0 action)
=
  assert (forall kind.
    C.local_action_enabled st network_len certificate_len kind <==>
    C.local_action_enabled st network_len 0 kind)
#pop-options

fn top_driver_process_one_local_action_indexed
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (auth_leaf_der:array U8.t)
  (auth_leaf_der_len:SZ.t)
  (auth_payload:array U8.t)
  (certificate_public_key_len:SZ.t)
  (auth_cv_input:array U8.t)
  (auth_cv_input_len:SZ.t)
  (auth_signature:array U8.t)
  (auth_signature_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires buffered_driver_indexed (driver_as_buffered d.top_driver_core)
            'st0 'buffered 'pending_len 'model 'received 'committed 'sent **
           GR.pts_to log 'history **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to auth_leaf_der 'old_auth_leaf_der **
           pts_to auth_payload 'old_auth_payload **
           pts_to auth_cv_input 'old_auth_cv_input **
           pts_to auth_signature 'old_auth_signature **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_auth_leaf_der == SZ.v auth_leaf_der_len /\
                 B.length 'old_auth_payload == SZ.v certificate_public_key_len /\
                 B.length 'old_auth_cv_input == SZ.v auth_cv_input_len /\
                 B.length 'old_auth_signature == SZ.v auth_signature_len /\
                 Bounds.max_handshake_flight_len <= SZ.v auth_leaf_der_len /\
                 SZ.v certificate_public_key_len <= Bounds.max_public_key_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v auth_cv_input_len /\
                 L.max_signature_len <= SZ.v auth_signature_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes final_history.
           ready_action_ownership_indexed d 'model 'received 'committed 'st0 st1 network_out_bytes result 'buffered 'pending_len **
           GR.pts_to log final_history **
           pure (ready_action_trace 'history 'st0 st1 result final_history) **
           pure (AT.functional 'st0 st1 result network_out_bytes app_out_bytes) **
           pure (AT.internal_processed result) **
           pure (AT.signature_checked 'st0 result) **
           pure (AT.certificate_checked 'st0 result (SZ.v certificate_public_key_len)) **
           pure (C.next_local_action_exact 'st0 (B.length network_out_bytes) 0
             result.ready_local_action) **
           ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to auth_leaf_der auth_leaf_der_bytes **
           pts_to auth_payload auth_payload_bytes **
           pts_to auth_cv_input auth_cv_input_bytes **
           pts_to auth_signature auth_signature_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length auth_leaf_der_bytes == SZ.v auth_leaf_der_len /\
                 B.length auth_payload_bytes == SZ.v certificate_public_key_len /\
                 B.length auth_cv_input_bytes == SZ.v auth_cv_input_len /\
                 B.length auth_signature_bytes == SZ.v auth_signature_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.CT.network_out_len /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 (result.ready_local_processed ==>
                  (CT.client_end_to_end_invariant 'st0 ==>
                   CT.client_end_to_end_invariant st1)) /\
                 (result.ready_local_processed == false ==> st1 == 'st0) /\
                 TChannel.application_log st1 ==
                   TChannel.application_log 'st0)
{
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  reveal_opaque (`%AT.certificate_checked) AT.certificate_checked;
  let step =
    driver_handshake_step_indexed
      #log
      d
      empty_payload
      network_out
      network_out_len
      certificate_public_key_len
      server_finished_payload_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (ready_action_ownership_indexed d 'model 'received 'committed 'st0 st1 network_out_bytes step
              (Ghost.reveal 'buffered) (Ghost.reveal 'pending_len) **
            pts_to empty_payload 'empty_payload_bytes **
            pts_to network_out network_out_bytes **
            pts_to app_out app_out_bytes);
  with step_history. assert (GR.pts_to log step_history);
  normalize_certificate_capacity 'st0 (SZ.v network_out_len)
    (SZ.v certificate_public_key_len) step.ready_local_action;
  assert (pure (B.length network_out_bytes == SZ.v network_out_len));
  assert (pure (B.length app_out_bytes == SZ.v app_out_len));
  assert (pure (st1.CS.cs_model.CS.model_config ==
    'st0.CS.cs_model.CS.model_config));
  assert (pure (step.ready_local_processed ==>
    (CT.client_end_to_end_invariant 'st0 ==>
     CT.client_end_to_end_invariant st1)));
  assert (pure (step.ready_local_processed == false ==> st1 == 'st0));
  assert (pure (step.ready_local_processed ==>
    step.ready_local_action.CT.next_local_kind <>
      CT.LocalDeliverApplicationData /\
    step.ready_local_action.CT.next_local_kind <>
      CT.LocalSendApplicationData));
  CChannel.lemma_optional_receive_local_application_log
    'st0
    st1
    step.ready_local_processed
    step.ready_local_resp
    step.ready_local_action.CT.next_local_kind
    (Ghost.reveal 'empty_payload_bytes)
    network_out_bytes
    app_out_bytes;
  assert (pure (
    TChannel.application_log st1 == TChannel.application_log 'st0));
  if step.ready_local_processed {
    step
  } else {
    unfold (ready_action_ownership_indexed d 'model 'received 'committed
      'st0 st1 network_out_bytes step 'buffered 'pending_len);
    resume_current_indexed d (ready_write_complete step);
    assert (pure (step_history == 'history));
    rewrite (GR.pts_to log step_history) as (GR.pts_to log 'history);
    assert (pure (step.ready_local_written == 0sz));
    assert (pure (st1 == 'st0));
    let ready = step.ready_local_action.CT.next_local_ready;
    if ready {
      let validate =
        step.ready_local_action.CT.next_local_kind = CT.LocalValidateCertificate;
      if validate {
        assert (pure (C.next_local_action_sound
          'st0
          network_out_len
          certificate_public_key_len
          server_finished_payload_len
          step.ready_local_action));
        assert (pure (Some?
          'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der));
        assert (pure (Some?
          st1.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_leaf_der));
        assert (pure (Some?
          st1.CS.cs_model.CS.model_handshake.CS.hs_certificate));
        let leaf_len =
          driver_copy_certificate_leaf_der_indexed
            d.top_driver_core
            auth_leaf_der
            auth_leaf_der_len;
        with auth_leaf_der_bytes.
          assert (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
                    st1 'buffered 'pending_len 'model 'received 'committed
                    (ready_action_sent 'st0 network_out_bytes step) **
                  pts_to auth_leaf_der auth_leaf_der_bytes);
        let leaf_fits = SZ.lte leaf_len certificate_public_key_len;
        if leaf_fits {
          assert (pure (SZ.v leaf_len <= SZ.v certificate_public_key_len));
          A.pts_to_len auth_payload;
          assert (pure (A.length auth_payload == SZ.v certificate_public_key_len));
          A.to_mask auth_payload;
          with auth_payload_mask.
            assert (A.pts_to_mask auth_payload #1.0R auth_payload_mask (fun _ -> True));
          assert (pure (Seq.length auth_payload_mask == SZ.v certificate_public_key_len));
          assert (pure (forall (i:nat). i < Seq.length auth_payload_mask ==>
            Some? (Seq.index auth_payload_mask i)));
          let auth_payload_prefix =
            A.sub auth_payload #1.0R #(fun _ -> True) 0sz (SZ.v leaf_len);
          with auth_payload_prefix_mask.
            assert (A.pts_to_mask auth_payload_prefix #1.0R auth_payload_prefix_mask (fun _ -> True));
          assert (pure (forall (i:nat). i < Seq.length auth_payload_prefix_mask ==>
            Some? (Seq.index auth_payload_prefix_mask i)));
          A.from_mask auth_payload_prefix;
          with auth_payload_prefix_bytes_before.
            assert (pts_to auth_payload_prefix auth_payload_prefix_bytes_before);
          assert (pure (B.length auth_payload_prefix_bytes_before == SZ.v leaf_len));
          let ok =
            driver_validate_certificate_indexed
              d.top_driver_core
              auth_payload_prefix
              leaf_len;
          with auth_payload_prefix_bytes.
            assert (pts_to auth_payload_prefix auth_payload_prefix_bytes);
          assert (pure (B.length auth_payload_prefix_bytes == SZ.v leaf_len));
          if ok {
            assert (pure (CT.local_input_wf
              st1
              CT.LocalValidateCertificate
              auth_payload_prefix_bytes));
            unfold (ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes step);
            let write_result =
              BN.process_local_event_indexed
                #log
                (top_driver_as_buffered d)
                CT.LocalValidateCertificate
                auth_payload_prefix
                leaf_len
                network_out
                network_out_len
                app_out
                app_out_len;
            with st2 network_out_bytes2 app_out_bytes2.
              assert (Interrupted.settled_indexed
                        (SZ.eq write_result.local_write_written write_result.local_write_resp.CT.network_out_len)
                        (driver_as_buffered d.top_driver_core)
                        st2
                        (Ghost.reveal 'buffered)
                        (Ghost.reveal 'pending_len)
                        'model 'received 'committed
                        (B.append st1.CS.cs_wire_log.CL.raw_sent
                          (CPI.output_prefix network_out_bytes2 write_result.local_write_written)) **
                      pts_to auth_payload_prefix auth_payload_prefix_bytes **
                      pts_to network_out network_out_bytes2 **
                      pts_to app_out app_out_bytes2);
            assert (MR.snapshot d.top_driver_core.driver_tcp_history
                (wire_history 'received (B.append st1.CS.cs_wire_log.CL.raw_sent
                  (CPI.output_prefix network_out_bytes2 write_result.local_write_written))));
            LocalOutput.lemma_empty st1 st2 write_result.local_write_resp
              CT.LocalValidateCertificate auth_payload_prefix_bytes
              network_out_bytes2 app_out_bytes2;
            LocalOutput.lemma_zero_write_complete write_result.local_write_resp
              write_result.local_write_written;
            resume_current_indexed d
              (SZ.eq write_result.local_write_written write_result.local_write_resp.CT.network_out_len);
            unfold (HLocal.traced_local_event log 'history st1 st2
              CT.LocalValidateCertificate write_result.local_write_resp);
            with final_history. assert (GR.pts_to log final_history);
            assert (pure (CT.local_event_end_to_end_correct
              st1
              st2
              write_result.local_write_resp
              CT.LocalValidateCertificate
              auth_payload_prefix_bytes
              network_out_bytes2
              app_out_bytes2));
            CT.lemma_local_event_end_to_end_correct_preserves_config
              st1
              st2
              write_result.local_write_resp
              CT.LocalValidateCertificate
              auth_payload_prefix_bytes
              network_out_bytes2
              app_out_bytes2;
            SP.local st1 st2 write_result.local_write_resp
              CT.LocalValidateCertificate auth_payload_prefix_bytes
              network_out_bytes2 app_out_bytes2;
            assert (pure (st2.CS.cs_model.CS.model_config ==
              'st0.CS.cs_model.CS.model_config));
            assert (pure (CT.client_end_to_end_invariant st1 ==>
              CT.client_end_to_end_invariant st2));
            assert (pure (CT.client_end_to_end_invariant 'st0 ==>
              CT.client_end_to_end_invariant st2));
            CChannel.lemma_receive_local_application_log
              st1
              st2
              write_result.local_write_resp
              CT.LocalValidateCertificate
              auth_payload_prefix_bytes
              network_out_bytes2
              app_out_bytes2;
            assert (pure (
              TChannel.application_log st2 ==
                TChannel.application_log 'st0));
            A.to_mask auth_payload_prefix;
            with auth_payload_prefix_mask_after.
              assert (A.pts_to_mask auth_payload_prefix #1.0R auth_payload_prefix_mask_after (fun _ -> True));
            assert (pure (forall (i:nat). i < Seq.length auth_payload_prefix_mask_after ==>
              Some? (Seq.index auth_payload_prefix_mask_after i)));
            rewrite
              (A.pts_to_mask auth_payload_prefix #1.0R auth_payload_prefix_mask_after (fun _ -> True))
              as
              (A.pts_to_mask (A.gsub auth_payload 0 (SZ.v leaf_len)) #1.0R auth_payload_prefix_mask_after (fun _ -> True));
            A.return_sub
              auth_payload
              #1.0R
              #auth_payload_mask
              #auth_payload_prefix_mask_after
              #(fun k -> True /\ ~(0 <= k /\ k < SZ.v leaf_len))
              #(fun _ -> True)
              #0
              #(SZ.v leaf_len);
            with auth_payload_joined_mask.
              assert (A.pts_to_mask auth_payload #1.0R auth_payload_joined_mask
                (fun k ->
                  (True /\ ~(0 <= k /\ k < SZ.v leaf_len)) \/
                  (0 <= k /\ k < SZ.v leaf_len /\ True)));
            assert (pure (forall (i:nat). i < Seq.length auth_payload_joined_mask ==>
              Some? (Seq.index auth_payload_joined_mask i)));
            A.from_mask auth_payload;
            with auth_payload_bytes.
              assert (pts_to auth_payload auth_payload_bytes);
            assert (pure (B.length auth_payload_bytes == SZ.v certificate_public_key_len));
            let result = {
              ready_local_action = step.ready_local_action;
              ready_local_processed = true;
              ready_local_resp = write_result.local_write_resp;
              ready_local_written = write_result.local_write_written;
            };
            AT.from_payload 'st0 st2 result auth_payload_prefix_bytes network_out_bytes2 app_out_bytes2;
            close_ready_observation d.top_driver_core.driver_tcp_history #'st0 #network_out_bytes2 #result
              #'received #(B.append st1.CS.cs_wire_log.CL.raw_sent
                (CPI.output_prefix network_out_bytes2 write_result.local_write_written));
            own_ready_complete_indexed d #'st0 #st2 #network_out_bytes2 #app_out_bytes2 #result;
            result
          } else {
            A.to_mask auth_payload_prefix;
            with auth_payload_prefix_mask_after.
              assert (A.pts_to_mask auth_payload_prefix #1.0R auth_payload_prefix_mask_after (fun _ -> True));
            assert (pure (forall (i:nat). i < Seq.length auth_payload_prefix_mask_after ==>
              Some? (Seq.index auth_payload_prefix_mask_after i)));
            rewrite
              (A.pts_to_mask auth_payload_prefix #1.0R auth_payload_prefix_mask_after (fun _ -> True))
              as
              (A.pts_to_mask (A.gsub auth_payload 0 (SZ.v leaf_len)) #1.0R auth_payload_prefix_mask_after (fun _ -> True));
            A.return_sub
              auth_payload
              #1.0R
              #auth_payload_mask
              #auth_payload_prefix_mask_after
              #(fun k -> True /\ ~(0 <= k /\ k < SZ.v leaf_len))
              #(fun _ -> True)
              #0
              #(SZ.v leaf_len);
            with auth_payload_joined_mask.
              assert (A.pts_to_mask auth_payload #1.0R auth_payload_joined_mask
                (fun k ->
                  (True /\ ~(0 <= k /\ k < SZ.v leaf_len)) \/
                  (0 <= k /\ k < SZ.v leaf_len /\ True)));
            assert (pure (forall (i:nat). i < Seq.length auth_payload_joined_mask ==>
              Some? (Seq.index auth_payload_joined_mask i)));
            A.from_mask auth_payload;
            with auth_payload_bytes.
              assert (pts_to auth_payload auth_payload_bytes);
            assert (pure (B.length auth_payload_bytes == SZ.v certificate_public_key_len));
            own_ready_complete_indexed d #'st0 #st1 #network_out_bytes #app_out_bytes #step;
            step
          }
        } else {
          own_ready_complete_indexed d #'st0 #st1 #network_out_bytes #app_out_bytes #step;
          step
        }
      } else {
        let verify =
          step.ready_local_action.CT.next_local_kind = CT.LocalVerifyCertificateSignature;
        if verify {
          assert (pure (C.next_local_action_sound
            'st0
            network_out_len
            certificate_public_key_len
            server_finished_payload_len
            step.ready_local_action));
          assert (pure (Some?
            'st0.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input));
          assert (pure (Some?
            st1.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input));
          assert (pure (Some?
            'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify));
          assert (pure (Some?
            st1.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify));
          let ready =
            driver_can_verify_certificate_signature_indexed d.top_driver_core;
          assert (pure (C.local_action_enabled st1 0 0 CT.LocalVerifyCertificateSignature));
          assert (pure ready);
          let input_len =
            driver_copy_certificate_verify_input_indexed
              d.top_driver_core
              auth_cv_input
              auth_cv_input_len;
          with auth_cv_input_bytes.
            assert (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
                    st1 'buffered 'pending_len 'model 'received 'committed
                    (ready_action_sent 'st0 network_out_bytes step) **
                    pts_to auth_cv_input auth_cv_input_bytes);
          let signature_snapshot =
            driver_copy_certificate_verify_signature_indexed
              d.top_driver_core
              auth_signature
              auth_signature_len;
          with auth_signature_bytes.
            assert (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
                    st1 'buffered 'pending_len 'model 'received 'committed
                    (ready_action_sent 'st0 network_out_bytes step) **
                    pts_to auth_signature auth_signature_bytes);
          let public_key_len =
            driver_copy_validated_peer_public_key_indexed
              d.top_driver_core
              auth_leaf_der
              auth_leaf_der_len;
          with auth_leaf_der_bytes.
            assert (buffered_driver_indexed (driver_as_buffered d.top_driver_core)
                    st1 'buffered 'pending_len 'model 'received 'committed
                    (ready_action_sent 'st0 network_out_bytes step) **
                    pts_to auth_leaf_der auth_leaf_der_bytes);
          Seq.lemma_eq_elim (Seq.slice auth_leaf_der_bytes 0 (SZ.v public_key_len))
            (Some?.v st1.CS.cs_model.CS.model_handshake.CS.hs_validated_peer).X.leaf_public_key;
          Seq.lemma_eq_elim (Seq.slice auth_cv_input_bytes 0 (SZ.v input_len))
            (Some?.v st1.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input);
          Seq.lemma_eq_elim (Seq.slice auth_signature_bytes 0 (SZ.v signature_snapshot.CR.cv_signature_len))
            (Sem.certificateVerify_signature_bytes
              (Some?.v st1.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify));
          let signature_ok =
            CV.verify_peer_signature
              auth_leaf_der
              public_key_len
              signature_snapshot.CR.cv_signature_scheme
              (hide (Sem.certificateVerify_scheme
                (Some?.v st1.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify)))
              auth_cv_input
              input_len
              auth_signature
              signature_snapshot.CR.cv_signature_len;
          let ok = ready && signature_ok;
          if ok {
            CT.lemma_local_input_wf_verify_certificate_signature st1;
            assert (pure (CT.local_input_wf
              st1
              CT.LocalVerifyCertificateSignature
              B.empty));
            unfold (ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes step);
            let write_result =
              BN.process_local_event_indexed
                #log
                (top_driver_as_buffered d)
                CT.LocalVerifyCertificateSignature
                empty_payload
                0sz
                network_out
                network_out_len
                app_out
                app_out_len;
            with st2 network_out_bytes2 app_out_bytes2.
              assert (Interrupted.settled_indexed
                        (SZ.eq write_result.local_write_written write_result.local_write_resp.CT.network_out_len)
                        (driver_as_buffered d.top_driver_core)
                        st2
                        (Ghost.reveal 'buffered)
                        (Ghost.reveal 'pending_len)
                        'model 'received 'committed
                        (B.append st1.CS.cs_wire_log.CL.raw_sent
                          (CPI.output_prefix network_out_bytes2 write_result.local_write_written)) **
                      pts_to empty_payload 'empty_payload_bytes **
                      pts_to network_out network_out_bytes2 **
                      pts_to app_out app_out_bytes2);
            assert (MR.snapshot d.top_driver_core.driver_tcp_history
                (wire_history 'received (B.append st1.CS.cs_wire_log.CL.raw_sent
                  (CPI.output_prefix network_out_bytes2 write_result.local_write_written))));
            LocalOutput.lemma_empty st1 st2 write_result.local_write_resp
              CT.LocalVerifyCertificateSignature (Ghost.reveal 'empty_payload_bytes)
              network_out_bytes2 app_out_bytes2;
            LocalOutput.lemma_zero_write_complete write_result.local_write_resp
              write_result.local_write_written;
            resume_current_indexed d
              (SZ.eq write_result.local_write_written write_result.local_write_resp.CT.network_out_len);
            unfold (HLocal.traced_local_event log 'history st1 st2
              CT.LocalVerifyCertificateSignature write_result.local_write_resp);
            with final_history. assert (GR.pts_to log final_history);
            assert (pure (CT.local_event_end_to_end_correct
              st1
              st2
              write_result.local_write_resp
              CT.LocalVerifyCertificateSignature
              (Ghost.reveal 'empty_payload_bytes)
              network_out_bytes2
              app_out_bytes2));
            CT.lemma_local_event_end_to_end_correct_preserves_config
              st1
              st2
              write_result.local_write_resp
              CT.LocalVerifyCertificateSignature
              (Ghost.reveal 'empty_payload_bytes)
              network_out_bytes2
              app_out_bytes2;
            SP.local st1 st2 write_result.local_write_resp
              CT.LocalVerifyCertificateSignature (Ghost.reveal 'empty_payload_bytes)
              network_out_bytes2 app_out_bytes2;
            assert (pure (st2.CS.cs_model.CS.model_config ==
              'st0.CS.cs_model.CS.model_config));
            assert (pure (CT.client_end_to_end_invariant st1 ==>
              CT.client_end_to_end_invariant st2));
            assert (pure (CT.client_end_to_end_invariant 'st0 ==>
              CT.client_end_to_end_invariant st2));
            CChannel.lemma_receive_local_application_log
              st1
              st2
              write_result.local_write_resp
              CT.LocalVerifyCertificateSignature
              (Ghost.reveal 'empty_payload_bytes)
              network_out_bytes2
              app_out_bytes2;
            assert (pure (
              TChannel.application_log st2 ==
                TChannel.application_log 'st0));
            let result = {
              ready_local_action = step.ready_local_action;
              ready_local_processed = true;
              ready_local_resp = write_result.local_write_resp;
              ready_local_written = write_result.local_write_written;
            };
            AT.from_payload 'st0 st2 result 'empty_payload_bytes network_out_bytes2 app_out_bytes2;
            close_ready_observation d.top_driver_core.driver_tcp_history #'st0 #network_out_bytes2 #result
              #'received #(B.append st1.CS.cs_wire_log.CL.raw_sent
                (CPI.output_prefix network_out_bytes2 write_result.local_write_written));
            own_ready_complete_indexed d #'st0 #st2 #network_out_bytes2 #app_out_bytes2 #result;
            result
          } else {
            own_ready_complete_indexed d #'st0 #st1 #network_out_bytes #app_out_bytes #step;
            step
          }
        } else {
          own_ready_complete_indexed d #'st0 #st1 #network_out_bytes #app_out_bytes #step;
          step
        }
      }
    } else {
      own_ready_complete_indexed d #'st0 #st1 #network_out_bytes #app_out_bytes #step;
      step
    }
  }
}

fn top_driver_process_one_local_action_traced
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (auth_leaf_der:array U8.t)
  (auth_leaf_der_len:SZ.t)
  (auth_payload:array U8.t)
  (certificate_public_key_len:SZ.t)
  (auth_cv_input:array U8.t)
  (auth_cv_input_len:SZ.t)
  (auth_signature:array U8.t)
  (auth_signature_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
           GR.pts_to log 'history **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to auth_leaf_der 'old_auth_leaf_der **
           pts_to auth_payload 'old_auth_payload **
           pts_to auth_cv_input 'old_auth_cv_input **
           pts_to auth_signature 'old_auth_signature **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_auth_leaf_der == SZ.v auth_leaf_der_len /\
                 B.length 'old_auth_payload == SZ.v certificate_public_key_len /\
                 B.length 'old_auth_cv_input == SZ.v auth_cv_input_len /\
                 B.length 'old_auth_signature == SZ.v auth_signature_len /\
                 Bounds.max_handshake_flight_len <= SZ.v auth_leaf_der_len /\
                 SZ.v certificate_public_key_len <= Bounds.max_public_key_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v auth_cv_input_len /\
                 L.max_signature_len <= SZ.v auth_signature_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes final_history.
           ready_action_ownership d 'st0 st1 network_out_bytes result 'buffered 'pending_len **
           GR.pts_to log final_history **
           pure (ready_action_trace 'history 'st0 st1 result final_history) **
           pure (AT.functional 'st0 st1 result network_out_bytes app_out_bytes) **
           pure (AT.signature_checked 'st0 result) **
           pure (AT.certificate_checked 'st0 result (SZ.v certificate_public_key_len)) **
           ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to auth_leaf_der auth_leaf_der_bytes **
           pts_to auth_payload auth_payload_bytes **
           pts_to auth_cv_input auth_cv_input_bytes **
           pts_to auth_signature auth_signature_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length auth_leaf_der_bytes == SZ.v auth_leaf_der_len /\
                 B.length auth_payload_bytes == SZ.v certificate_public_key_len /\
                 B.length auth_cv_input_bytes == SZ.v auth_cv_input_len /\
                 B.length auth_signature_bytes == SZ.v auth_signature_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.CT.network_out_len /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 (result.ready_local_processed ==>
                  (CT.client_end_to_end_invariant 'st0 ==>
                   CT.client_end_to_end_invariant st1)) /\
                 (result.ready_local_processed == false ==> st1 == 'st0) /\
                 TChannel.application_log st1 ==
                   TChannel.application_log 'st0)
{
  unfold (top_driver_exactly d 'st0 'buffered 'pending_len);
  unfold (driver_exactly d.top_driver_core 'st0 'buffered 'pending_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) 'st0 'buffered 'pending_len);
  with model received committed sent. _;
  let result = top_driver_process_one_local_action_indexed #log d empty_payload network_out network_out_len
    auth_leaf_der auth_leaf_der_len auth_payload certificate_public_key_len
    auth_cv_input auth_cv_input_len auth_signature auth_signature_len
    server_finished_payload_len app_out app_out_len;
  forget_ready_input_indices d;
  result
}

fn top_driver_process_one_local_action
  (d:top_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (auth_leaf_der:array U8.t)
  (auth_leaf_der_len:SZ.t)
  (auth_payload:array U8.t)
  (certificate_public_key_len:SZ.t)
  (auth_cv_input:array U8.t)
  (auth_cv_input_len:SZ.t)
  (auth_signature:array U8.t)
  (auth_signature_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires top_driver_exactly d 'st0 'buffered 'pending_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to auth_leaf_der 'old_auth_leaf_der **
           pts_to auth_payload 'old_auth_payload **
           pts_to auth_cv_input 'old_auth_cv_input **
           pts_to auth_signature 'old_auth_signature **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_auth_leaf_der == SZ.v auth_leaf_der_len /\
                 B.length 'old_auth_payload == SZ.v certificate_public_key_len /\
                 B.length 'old_auth_cv_input == SZ.v auth_cv_input_len /\
                 B.length 'old_auth_signature == SZ.v auth_signature_len /\
                 Bounds.max_handshake_flight_len <= SZ.v auth_leaf_der_len /\
                 SZ.v certificate_public_key_len <= Bounds.max_public_key_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v auth_cv_input_len /\
                 L.max_signature_len <= SZ.v auth_signature_len /\
                 B.length 'old_app_out == SZ.v app_out_len)
  returns result: ready_local_action_result
  ensures exists* st1 network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes.
           Interrupted.top_after_write (ready_write_complete result) d st1 'buffered 'pending_len **
           pure (AT.signature_checked 'st0 result) **
           pure (AT.certificate_checked 'st0 result (SZ.v certificate_public_key_len)) **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to auth_leaf_der auth_leaf_der_bytes **
           pts_to auth_payload auth_payload_bytes **
           pts_to auth_cv_input auth_cv_input_bytes **
           pts_to auth_signature auth_signature_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length network_out_bytes == SZ.v network_out_len /\
                 B.length auth_leaf_der_bytes == SZ.v auth_leaf_der_len /\
                 B.length auth_payload_bytes == SZ.v certificate_public_key_len /\
                 B.length auth_cv_input_bytes == SZ.v auth_cv_input_len /\
                 B.length auth_signature_bytes == SZ.v auth_signature_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (result.ready_local_processed \/
                  result.ready_local_written == 0sz) /\
                 (result.ready_local_processed ==>
                  (CT.client_end_to_end_invariant 'st0 ==>
                   CT.client_end_to_end_invariant st1)) /\
                 (result.ready_local_processed == false ==> st1 == 'st0) /\
                 TChannel.application_log st1 == TChannel.application_log 'st0)
{
  let log = GR.alloc #RT.trace [];
  let result = top_driver_process_one_local_action_traced #log d empty_payload
    network_out network_out_len auth_leaf_der auth_leaf_der_len
    auth_payload certificate_public_key_len auth_cv_input auth_cv_input_len
    auth_signature auth_signature_len server_finished_payload_len app_out app_out_len;
  forget_ready_ownership d;
  with network_out_bytes. assert (pts_to network_out network_out_bytes);
  unfold (ready_action_observation d.top_driver_core.driver_tcp_history 'st0 network_out_bytes result);
  with final_history. assert (GR.pts_to log final_history);
  GR.free log;
  result
}

let completed_drive_start_preservation
  (before after:CS.connection_state)
  (old_network_out network_out old_app_out app_out:B.bytes)
  (result:BN.completed_drive)
  : Lemma
      (requires BN.completed_drive_correct
        before after old_network_out network_out old_app_out app_out result)
      (ensures SP.same_start before after)
=
  match result.BN.completed_drive_outcome with
  | BS.DriveYield network _ _ _
  | BS.DriveReject network _ _ ->
    SP.network before after
      network.buffered_network_read.network_read_buffer_resp
      (Ghost.reveal network.buffered_network_read.network_read_prefix)
      old_network_out network_out old_app_out app_out
  | BS.DriveExhausted -> ()
  | _ -> assert False

let lemma_handshake_journal_budget (next fuel:nat)
  : Lemma
      (requires next < fuel)
      (ensures 2 * next >= 0 /\ 2 * fuel >= 0 /\ 2 + 2 * next <= 2 * fuel)
  = ()

ghost fn record_local_outputs
  (d:top_driver) (#received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#network:B.bytes) (#application:B.bytes)
  (result:ready_local_action_result)
  requires ready_action_ownership_indexed d 'model received 'committed
    before after network result 'buffered 'pending_len **
    ready_action_observation d.top_driver_core.driver_tcp_history before network result **
    pure (C.next_local_action_exact before (B.length network) 0 result.ready_local_action /\
      AT.internal_processed result /\
      AT.signature_checked before result /\
      AT.functional before after result network application /\
      AT.trace history before after result final_history)
  returns steps:Ghost.erased (list HT.step)
  ensures HTO.io_journal d received before after history final_history 'buffered 'pending_len 1
    (not (ready_write_complete result))
    (HT.continuing (HT.Local result network application) && ready_write_complete result) (Ghost.reveal steps) **
    pure (Ghost.reveal steps == [{HT.before=before; HT.after=after; HT.history=history;
      HT.final_history=final_history; HT.action=HT.Local result network application}])
{
  unfold (ready_action_observation d.top_driver_core.driver_tcp_history before network result);
  unfold (ready_action_ownership_indexed d 'model received 'committed
    before after network result 'buffered 'pending_len);
  rewrite (Interrupted.settled_indexed (ready_write_complete result) (driver_as_buffered d.top_driver_core)
    after 'buffered 'pending_len 'model received 'committed (ready_action_sent before network result))
    as (Interrupted.settled_indexed (not (not (ready_write_complete result))) (driver_as_buffered d.top_driver_core)
      after 'buffered 'pending_len 'model received 'committed
      (HT.step_sent before.CS.cs_wire_log.CL.raw_sent (HT.Local result network application)));
  HTO.io_record_named d #received #before #after #history #final_history #(HT.Local result network application)
    (not (ready_write_complete result))
    (HT.continuing (HT.Local result network application) && ready_write_complete result);
  Ghost.hide [{HT.before=before; HT.after=after; HT.history=history;
    HT.final_history=final_history; HT.action=HT.Local result network application}]
}

ghost fn finish_outputs
  (d:top_driver) (#received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small large:nat) (transport all_continuing:bool)
  (#old_transport:bool) (#old_continuing:bool)
  requires HTO.io_journal d received before after history final_history 'buffered 'pending_len small old_transport old_continuing steps **
    pure (small <= large /\ transport == old_transport /\ (all_continuing ==> old_continuing))
  ensures HTO.io_journal d received before after history final_history 'buffered 'pending_len large transport all_continuing steps
{
  unfold (HTO.io_journal d received before after history final_history 'buffered 'pending_len
    small old_transport old_continuing steps);
  with model committed. _;
  rewrite (Interrupted.settled_indexed (not old_transport) (driver_as_buffered d.top_driver_core)
    after 'buffered 'pending_len model (HT.received received steps) committed
    (HT.sent before.CS.cs_wire_log.CL.raw_sent steps))
    as (Interrupted.settled_indexed (not transport) (driver_as_buffered d.top_driver_core)
      after 'buffered 'pending_len model (HT.received received steps) committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps));
  fold (HTO.io_journal d received before after history final_history 'buffered 'pending_len
    large transport all_continuing steps);
}

fn rec driver_handshake_indexed
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (buffered_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (auth_leaf_der:array U8.t)
  (auth_leaf_der_len:SZ.t)
  (auth_payload:array U8.t)
  (auth_cv_input:array U8.t)
  (auth_cv_input_len:SZ.t)
  (auth_signature:array U8.t)
  (auth_signature_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires BN.received_indexed (top_driver_as_buffered d) 'st0 'buffered buffered_len 'received **
           GR.pts_to log 'history **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to auth_leaf_der 'old_auth_leaf_der **
           pts_to auth_payload 'old_auth_payload **
           pts_to auth_cv_input 'old_auth_cv_input **
           pts_to auth_signature 'old_auth_signature **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'buffered == SZ.v buffered_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_auth_leaf_der == SZ.v auth_leaf_der_len /\
                 B.length 'old_auth_payload == SZ.v certificate_public_key_len /\
                 B.length 'old_auth_cv_input == SZ.v auth_cv_input_len /\
                 B.length 'old_auth_signature == SZ.v auth_signature_len /\
                 Bounds.max_handshake_flight_len <= SZ.v auth_leaf_der_len /\
                 SZ.v certificate_public_key_len <= Bounds.max_public_key_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v auth_cv_input_len /\
                 L.max_signature_len <= SZ.v auth_signature_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 L.max_record_fragment_len <= SZ.v app_out_len)
  returns result: driver_workflow_result
  ensures exists* st1 buffered_after network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes final_history.
           GR.pts_to log final_history **
           Workflow.current d 'received 'st0 st1 'history final_history buffered_after result.driver_workflow_rx_len (SZ.v fuel)
             (SZ.v network_out_len) (SZ.v certificate_public_key_len)
             (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
             result.driver_workflow_status **
           pure (RTrace.bounded_trace (SZ.v fuel)
             (result.driver_workflow_status = DriverWorkflowStepFailed)
             'history final_history) **
           pure (STrace.traced 'st0 st1 'history final_history) **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to auth_leaf_der auth_leaf_der_bytes **
           pts_to auth_payload auth_payload_bytes **
           pts_to auth_cv_input auth_cv_input_bytes **
           pts_to auth_signature auth_signature_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length auth_leaf_der_bytes == SZ.v auth_leaf_der_len /\
                 B.length auth_payload_bytes == SZ.v certificate_public_key_len /\
                 B.length auth_cv_input_bytes == SZ.v auth_cv_input_len /\
                 B.length auth_signature_bytes == SZ.v auth_signature_len /\
                 B.length buffered_after == SZ.v result.driver_workflow_rx_len /\
                 B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (CT.client_end_to_end_invariant 'st0 ==>
                  CT.client_end_to_end_invariant st1) /\
                 (not (ready_write_complete result.driver_workflow_local.driver_drain_last) ==>
                  result.driver_workflow_status == DriverWorkflowStepFailed) /\
                 (result.driver_workflow_status == DriverWorkflowOk ==>
                  st1.CS.cs_model.CS.model_control == CS.ControlApplicationData /\
                  CS.protected_handshake_buffer_empty st1.CS.cs_model))
  decreases (SZ.v fuel)
{
  RTrace.empty (SZ.v fuel) false 'history;
  RTrace.empty (SZ.v fuel) true 'history;
  STrace.unchanged 'st0 'st0 'history;
  let no_op_resp = {
    CT.network_out_len = 0sz;
    CT.app_out_len = 0sz;
    CT.status = CT.NeedMoreInput;
  };
  let no_op_buffer_resp = {
    CT.response = no_op_resp;
    CT.consumed_len = 0sz;
  };
  let no_op_read = {
    network_read_len = 0sz;
    network_read_buffer_resp = no_op_buffer_resp;
    network_read_written = 0sz;
    network_read_prefix = Ghost.hide B.empty;
  };
  let no_op_buffered = {
    buffered_network_read = no_op_read;
    buffered_network_new_len = buffered_len;
  };
  let no_op_io = {
    buffered_network_io_read_len = 0sz;
    buffered_network_io_buffered = no_op_buffered;
  };
  let no_op_action = {
    CT.next_local_ready = false;
    CT.next_local_kind = CT.LocalFail;
    CT.next_local_payload = CT.LocalPayloadNone;
  };
  let no_op_local = {
    ready_local_action = no_op_action;
    ready_local_processed = false;
    ready_local_resp = no_op_resp;
    ready_local_written = 0sz;
  };
  if (fuel = 0sz) {
    Workflow.empty d #'received #'st0 #'history (SZ.v fuel)
      (SZ.v network_out_len) (SZ.v certificate_public_key_len)
      (not (ready_write_complete no_op_local)) DriverWorkflowExhausted;
    ({
      driver_workflow_status = DriverWorkflowExhausted;
      driver_workflow_rx_len = buffered_len;
      driver_workflow_local = {
        driver_drain_last = no_op_local;
        driver_drain_exhausted = false;
      };
      driver_workflow_network = no_op_io;
    })
  } else {
    assert (pure (0 < SZ.v fuel));
    assert (pure (2 <= 2 * SZ.v fuel));
    unfold (BN.received_indexed (top_driver_as_buffered d) 'st0 'buffered buffered_len 'received);
    with model committed sent. _;
    let snapshot = driver_control_snapshot_indexed d.top_driver_core;
    // Reaching ControlApplicationData is not on its own the end of the
    // handshake: a coalesced record can leave protected-handshake plaintext
    // still buffered, and that plaintext is internal work the driver owes.
    // Report Ok only once it is drained, so that `client_driver_application_ready`
    // really does mean "nothing left to do".
    let buffer_drained = driver_protected_handshake_buffer_empty_indexed d.top_driver_core;
    Workflow.application_ready_correct 'st0;
    let app_ready = snapshot.CR.snapshot_control_tag = 2uy && buffer_drained;
    if app_ready {
      assert (pure (CR.control_snapshot_matches snapshot 'st0));
      assert (pure ('st0.CS.cs_model.CS.model_control == CS.ControlApplicationData));
      assert (pure (CS.protected_handshake_buffer_empty 'st0.CS.cs_model));
      fold (BN.received_indexed (top_driver_as_buffered d) 'st0 'buffered buffered_len 'received);
      Workflow.empty d #'received #'st0 #'history (SZ.v fuel)
        (SZ.v network_out_len) (SZ.v certificate_public_key_len)
        (not (ready_write_complete no_op_local)) DriverWorkflowOk;
      ({
        driver_workflow_status = DriverWorkflowOk;
        driver_workflow_rx_len = buffered_len;
        driver_workflow_local = {
          driver_drain_last = no_op_local;
          driver_drain_exhausted = false;
        };
        driver_workflow_network = no_op_io;
      })
    } else {
      let failed = snapshot.CR.snapshot_control_tag = 5uy;
      if failed {
        fold (BN.received_indexed (top_driver_as_buffered d) 'st0 'buffered buffered_len 'received);
        Workflow.empty d #'received #'st0 #'history (SZ.v fuel)
          (SZ.v network_out_len) (SZ.v certificate_public_key_len)
          (not (ready_write_complete no_op_local)) DriverWorkflowStepFailed;
        ({
          driver_workflow_status = DriverWorkflowStepFailed;
          driver_workflow_rx_len = buffered_len;
          driver_workflow_local = {
            driver_drain_last = no_op_local;
            driver_drain_exhausted = false;
          };
          driver_workflow_network = no_op_io;
        })
      } else {
        let local =
          top_driver_process_one_local_action_indexed
            #log
            d
            empty_payload
            network_out
            network_out_len
            auth_leaf_der
            auth_leaf_der_len
            auth_payload
            certificate_public_key_len
            auth_cv_input
            auth_cv_input_len
            auth_signature
            auth_signature_len
            server_finished_payload_len
            app_out
            app_out_len;
        with st_local network_out_local auth_leaf_der_local auth_payload_local auth_cv_input_local auth_signature_local app_out_local.
          assert (ready_action_ownership_indexed d model 'received committed
                    'st0 st_local network_out_local local 'buffered buffered_len **
                  pts_to network_out network_out_local **
                  pts_to auth_leaf_der auth_leaf_der_local **
                  pts_to auth_payload auth_payload_local **
                  pts_to auth_cv_input auth_cv_input_local **
                  pts_to auth_signature auth_signature_local **
                  pts_to app_out app_out_local);
        with local_history. assert (GR.pts_to log local_history);
        let prefix = record_local_outputs d #'received #'st0 #st_local #'history #local_history
          #network_out_local #app_out_local local;
        assert (pure (HT.output_capacity (SZ.v network_out_len) (Ghost.reveal prefix)));
        assert (pure (HT.certificate_checks (SZ.v certificate_public_key_len) (Ghost.reveal prefix)));
        ready_action_trace_bounds 'history 'st0 st_local local local_history;
        ready_action_start_source 'history 'st0 st_local local local_history;
        RTrace.weaken 1 (SZ.v fuel)
          (local.ready_local_processed &&
           local.ready_local_resp.CT.status = CT.IllegalTransition)
          true 'history local_history;
        assert (pure (st_local.CS.cs_model.CS.model_config ==
          'st0.CS.cs_model.CS.model_config));
        if local.ready_local_processed {
          assert (pure (local.ready_local_processed == true));
          assert (pure (local.ready_local_processed == true ==>
            (CT.client_end_to_end_invariant 'st0 ==>
             CT.client_end_to_end_invariant st_local)));
          assert (pure (CT.client_end_to_end_invariant 'st0 ==>
            CT.client_end_to_end_invariant st_local))
        } else {
          assert (pure (st_local == 'st0));
          assert (pure (CT.client_end_to_end_invariant 'st0 ==>
            CT.client_end_to_end_invariant st_local))
        };
        if local.ready_local_processed {
          let ok = local.ready_local_resp.CT.status = CT.StepOk;
          let wrote_all =
            local.ready_local_written = local.ready_local_resp.CT.network_out_len;
          if (ok && wrote_all) {
            finish_outputs d #'received #(Ghost.reveal prefix) #'st0 #st_local #'history #local_history
              1 1 false true;
            HTO.io_resume_named d #'received #(Ghost.reveal prefix) #'st0 #st_local #'history #local_history 1;
            // A local event can unblock handshake messages still sitting in the
            // pending protected-handshake buffer: `CertificateVerify` only
            // becomes legal once `LocalValidateCertificate` has run.  Servers
            // routinely coalesce their whole encrypted flight into one record,
            // so those messages have already arrived and no further socket read
            // will ever produce them.  Drain here, between local events, rather
            // than only when a record arrives.
            unfold (BN.received_indexed (top_driver_as_buffered d)
              st_local 'buffered buffered_len (HT.received 'received (Ghost.reveal prefix)));
            with drain_model drain_committed drain_sent. _;
            BN.drain_pending_internal_indexed (top_driver_as_buffered d);
            with st_drained. assert (
              buffered_driver_indexed (driver_as_buffered d.top_driver_core)
                st_drained 'buffered buffered_len drain_model
                (HT.received 'received (Ghost.reveal prefix)) drain_committed drain_sent);
            fold (BN.received_indexed (top_driver_as_buffered d)
              st_drained 'buffered buffered_len (HT.received 'received (Ghost.reveal prefix)));
            D.lemma_drained_facts st_local st_drained;
            HTO.io_record_live_named d #(HT.received 'received (Ghost.reveal prefix)) #st_local #st_drained #local_history #local_history #HT.Drained true;
            HTO.io_join_named d #'received #(Ghost.reveal prefix)
              #[{HT.before=st_local; HT.after=st_drained; HT.history=local_history; HT.final_history=local_history; HT.action=HT.Drained}]
              #'st0 #st_local #st_drained
              #'history #local_history #local_history 1 1 2 false true;
            SP.drained st_local st_drained;
            STrace.preserve 'st0 st_local st_drained 'history local_history;
            assert (pure (st_drained.CS.cs_model.CS.model_config ==
              'st0.CS.cs_model.CS.model_config));
            assert (pure (CT.client_end_to_end_invariant 'st0 ==>
              CT.client_end_to_end_invariant st_drained));
            let next_fuel = SZ.sub fuel 1sz;
            assert (pure (SZ.v next_fuel < SZ.v fuel));
            lemma_handshake_journal_budget (SZ.v next_fuel) (SZ.v fuel);
            let combined = Ghost.hide (List.append (Ghost.reveal prefix)
              [{HT.before=st_local; HT.after=st_drained; HT.history=local_history; HT.final_history=local_history; HT.action=HT.Drained}]);
            HT.certificate_checks_append (SZ.v certificate_public_key_len) (Ghost.reveal prefix)
              [{HT.before=st_local; HT.after=st_drained; HT.history=local_history; HT.final_history=local_history; HT.action=HT.Drained}];
            rewrite (HTO.io_journal d 'received 'st0 st_drained 'history local_history
              'buffered buffered_len 2 false true
              (List.append (Ghost.reveal prefix)
                [{HT.before=st_local; HT.after=st_drained; HT.history=local_history; HT.final_history=local_history; HT.action=HT.Drained}]))
              as (HTO.io_journal d 'received 'st0 st_drained 'history local_history
                'buffered buffered_len 2 false true (Ghost.reveal combined));
            HTO.io_resume_named d #'received #(Ghost.reveal combined) #'st0 #st_drained #'history #local_history 2;
            let result = driver_handshake_indexed
              #log
              d
              empty_payload
              buffered_len
              network_out
              network_out_len
              auth_leaf_der
              auth_leaf_der_len
              auth_payload
              auth_cv_input
              auth_cv_input_len
              auth_signature
              auth_signature_len
              certificate_public_key_len
              server_finished_payload_len
              app_out
              app_out_len
              local_fuel
              next_fuel;
            with final_history. assert (GR.pts_to log final_history);
            with st_after buffered_after.
              assert (Workflow.current d (HT.received 'received (Ghost.reveal combined)) st_drained st_after local_history final_history
                buffered_after result.driver_workflow_rx_len (SZ.v next_fuel)
                (SZ.v network_out_len) (SZ.v certificate_public_key_len)
                (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
                result.driver_workflow_status);
            STrace.compose 'st0 st_drained st_after 'history local_history final_history;
            RTrace.compose 1 (SZ.v next_fuel) (SZ.v fuel)
              (result.driver_workflow_status = DriverWorkflowStepFailed)
              'history local_history final_history;
            Workflow.local_continues (SZ.v fuel) st_after
              {HT.before='st0; HT.after=st_local; HT.history='history; HT.final_history=local_history;
               HT.action=HT.Local local network_out_local app_out_local}
              {HT.before=st_local; HT.after=st_drained; HT.history=local_history; HT.final_history=local_history; HT.action=HT.Drained};
            Workflow.prepend d #'received #(Ghost.reveal combined) #'st0 #st_drained #st_after
              #'history #local_history #final_history (SZ.v fuel) (SZ.v next_fuel)
              (SZ.v network_out_len) (SZ.v certificate_public_key_len)
              (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
              result.driver_workflow_status;
            result
          } else {
            Workflow.local_stops (SZ.v fuel) st_local
              {HT.before='st0; HT.after=st_local; HT.history='history; HT.final_history=local_history;
               HT.action=HT.Local local network_out_local app_out_local};
            Workflow.finish d #'received #(Ghost.reveal prefix) #'st0 #st_local #'history #local_history
              1 (SZ.v fuel) (SZ.v network_out_len) (SZ.v certificate_public_key_len) (not (ready_write_complete local))
              DriverWorkflowStepFailed;
            ({
              driver_workflow_status = DriverWorkflowStepFailed;
              driver_workflow_rx_len = buffered_len;
              driver_workflow_local = {
                driver_drain_last = local;
                driver_drain_exhausted = false;
              };
              driver_workflow_network = no_op_io;
            })
          }
        } else {
          RTrace.weaken 1 (SZ.v fuel) false false 'history local_history;
          let still_ready = local.ready_local_action.CT.next_local_ready;
          // Once Finished is verified, another network fallback could open a
          // record with the application key. Only local completion is allowed.
          Workflow.snapshot_read_correct snapshot 'st0;
          let allow_read = Workflow.snapshot_read_allowed snapshot;
          if (still_ready || not allow_read) {
            Workflow.local_stops (SZ.v fuel) st_local
              {HT.before='st0; HT.after=st_local; HT.history='history; HT.final_history=local_history;
               HT.action=HT.Local local network_out_local app_out_local};
            Workflow.finish d #'received #(Ghost.reveal prefix) #'st0 #st_local #'history #local_history
              1 (SZ.v fuel) (SZ.v network_out_len) (SZ.v certificate_public_key_len) (not (ready_write_complete local))
              DriverWorkflowStepFailed;
            ({
              driver_workflow_status = DriverWorkflowStepFailed;
              driver_workflow_rx_len = buffered_len;
              driver_workflow_local = {
                driver_drain_last = local;
                driver_drain_exhausted = false;
              };
              driver_workflow_network = no_op_io;
            })
          } else {
            finish_outputs d #'received #(Ghost.reveal prefix) #'st0 #st_local #'history #local_history
              1 1 false true;
            HTO.io_resume_named d #'received #(Ghost.reveal prefix) #'st0 #st_local #'history #local_history 1;
            let network =
              driver_progress_buffered_network_step_indexed
                d
                buffered_len
                network_out
                network_out_len
                app_out
                app_out_len
                fuel;
            with st_network buffered_network network_out_network app_out_network.
              assert (
                BN.received_indexed (top_driver_as_buffered d)
                  st_network buffered_network network.BN.completed_drive_pending_len
                  (BS.received_after (HT.received 'received (Ghost.reveal prefix))
                    (Ghost.reveal network.BN.completed_drive_read_chunks)) **
                pts_to network_out network_out_network **
                pts_to app_out app_out_network);
            HTO.io_record_live_named d #(HT.received 'received (Ghost.reveal prefix)) #st_local #st_network #local_history #local_history
              #(HT.Network network_out_local network_out_network app_out_local app_out_network network)
              (BS.DriveYield? network.BN.completed_drive_outcome);
            HTO.io_join_named d #'received #(Ghost.reveal prefix)
              #[{HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                 HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network}]
              #'st0 #st_local #st_network
              #'history #local_history #local_history 1 1 2 false (BS.DriveYield? network.BN.completed_drive_outcome);
            completed_drive_start_preservation st_local st_network
              network_out_local network_out_network app_out_local app_out_network network;
            STrace.preserve 'st0 st_local st_network 'history local_history;
            let combined = Ghost.hide (List.append (Ghost.reveal prefix)
              [{HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network}]);
            HT.capacity_append (SZ.v network_out_len) (Ghost.reveal prefix)
              [{HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network}];
            HT.certificate_checks_append (SZ.v certificate_public_key_len) (Ghost.reveal prefix)
              [{HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network}];
            rewrite (HTO.io_journal d 'received 'st0 st_network 'history local_history
              buffered_network network.BN.completed_drive_pending_len 2 false
              (BS.DriveYield? network.BN.completed_drive_outcome)
              (List.append (Ghost.reveal prefix)
                [{HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                  HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network}]))
              as (HTO.io_journal d 'received 'st0 st_network 'history local_history
                buffered_network network.BN.completed_drive_pending_len 2 false
                (BS.DriveYield? network.BN.completed_drive_outcome) (Ghost.reveal combined));
            Workflow.network_stops (SZ.v fuel) st_network
              {HT.before='st0; HT.after=st_local; HT.history='history; HT.final_history=local_history;
               HT.action=HT.Local local network_out_local app_out_local}
              {HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
               HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network};
            match network.BN.completed_drive_outcome {
              BS.DriveYield network_result consumed output fuel_left -> {
                finish_outputs d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history
                  2 2 false true;
                let next_fuel = SZ.sub fuel 1sz;
                assert (pure (SZ.v next_fuel < SZ.v fuel));
                lemma_handshake_journal_budget (SZ.v next_fuel) (SZ.v fuel);
                HTO.io_resume_named d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history 2;
                let result = driver_handshake_indexed
                  #log
                  d
                  empty_payload
                  network.BN.completed_drive_pending_len
                  network_out
                  network_out_len
                  auth_leaf_der
                  auth_leaf_der_len
                  auth_payload
                  auth_cv_input
                  auth_cv_input_len
                  auth_signature
                  auth_signature_len
                  certificate_public_key_len
                  server_finished_payload_len
                  app_out
                  app_out_len
                  local_fuel
                  next_fuel;
                with final_history. assert (GR.pts_to log final_history);
                with st_after buffered_after.
                  assert (Workflow.current d (HT.received 'received (Ghost.reveal combined)) st_network st_after local_history final_history
                    buffered_after result.driver_workflow_rx_len (SZ.v next_fuel)
                    (SZ.v network_out_len) (SZ.v certificate_public_key_len)
                    (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
                    result.driver_workflow_status);
                STrace.compose 'st0 st_network st_after 'history local_history final_history;
                RTrace.compose 1 (SZ.v next_fuel) (SZ.v fuel)
                  (result.driver_workflow_status = DriverWorkflowStepFailed)
                  'history local_history final_history;
                Workflow.network_continues (SZ.v fuel) st_after
                  {HT.before='st0; HT.after=st_local; HT.history='history; HT.final_history=local_history;
                   HT.action=HT.Local local network_out_local app_out_local}
                  {HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                   HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network};
                Workflow.prepend d #'received #(Ghost.reveal combined) #'st0 #st_network #st_after
                  #'history #local_history #final_history (SZ.v fuel) (SZ.v next_fuel)
                  (SZ.v network_out_len) (SZ.v certificate_public_key_len)
                  (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
                  result.driver_workflow_status;
                result
              }
              BS.DriveProgress network_result consumed fuel_left -> {
                finish_outputs d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history
                  2 2 false true;
                let next_fuel = SZ.sub fuel 1sz;
                assert (pure (SZ.v next_fuel < SZ.v fuel));
                lemma_handshake_journal_budget (SZ.v next_fuel) (SZ.v fuel);
                HTO.io_resume_named d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history 2;
                let result = driver_handshake_indexed
                  #log
                  d
                  empty_payload
                  network.BN.completed_drive_pending_len
                  network_out
                  network_out_len
                  auth_leaf_der
                  auth_leaf_der_len
                  auth_payload
                  auth_cv_input
                  auth_cv_input_len
                  auth_signature
                  auth_signature_len
                  certificate_public_key_len
                  server_finished_payload_len
                  app_out
                  app_out_len
                  local_fuel
                  next_fuel;
                with final_history. assert (GR.pts_to log final_history);
                with st_after buffered_after.
                  assert (Workflow.current d (HT.received 'received (Ghost.reveal combined)) st_network st_after local_history final_history
                    buffered_after result.driver_workflow_rx_len (SZ.v next_fuel)
                    (SZ.v network_out_len) (SZ.v certificate_public_key_len)
                    (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
                    result.driver_workflow_status);
                STrace.compose 'st0 st_network st_after 'history local_history final_history;
                RTrace.compose 1 (SZ.v next_fuel) (SZ.v fuel)
                  (result.driver_workflow_status = DriverWorkflowStepFailed)
                  'history local_history final_history;
                Workflow.network_continues (SZ.v fuel) st_after
                  {HT.before='st0; HT.after=st_local; HT.history='history; HT.final_history=local_history;
                   HT.action=HT.Local local network_out_local app_out_local}
                  {HT.before=st_local; HT.after=st_network; HT.history=local_history; HT.final_history=local_history;
                   HT.action=HT.Network network_out_local network_out_network app_out_local app_out_network network};
                Workflow.prepend d #'received #(Ghost.reveal combined) #'st0 #st_network #st_after
                  #'history #local_history #final_history (SZ.v fuel) (SZ.v next_fuel)
                  (SZ.v network_out_len) (SZ.v certificate_public_key_len)
                  (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
                  result.driver_workflow_status;
                result
              }
              BS.DriveReject network_result status fuel_left -> {
                Workflow.finish d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history
                  2 (SZ.v fuel) (SZ.v network_out_len) (SZ.v certificate_public_key_len) (not (ready_write_complete local)) DriverWorkflowStepFailed;
                ({
                  driver_workflow_status = DriverWorkflowStepFailed;
                  driver_workflow_rx_len =
                    network.BN.completed_drive_pending_len;
                  driver_workflow_local = {
                    driver_drain_last = local;
                    driver_drain_exhausted = false;
                  };
                  driver_workflow_network = {
                    buffered_network_io_read_len = 0sz;
                    buffered_network_io_buffered = network_result;
                  };
                })
              }
              BS.DriveBufferFull network_result fuel_left -> {
                Workflow.finish d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history
                  2 (SZ.v fuel) (SZ.v network_out_len) (SZ.v certificate_public_key_len) (not (ready_write_complete local)) DriverWorkflowStepFailed;
                ({
                  driver_workflow_status = DriverWorkflowStepFailed;
                  driver_workflow_rx_len =
                    network.BN.completed_drive_pending_len;
                  driver_workflow_local = {
                    driver_drain_last = local;
                    driver_drain_exhausted = false;
                  };
                  driver_workflow_network = {
                    buffered_network_io_read_len = 0sz;
                    buffered_network_io_buffered = network_result;
                  };
                })
              }
              BS.DriveExhausted -> {
                Workflow.finish d #'received #(Ghost.reveal combined) #'st0 #st_network #'history #local_history
                  2 (SZ.v fuel) (SZ.v network_out_len) (SZ.v certificate_public_key_len) (not (ready_write_complete local)) DriverWorkflowExhausted;
                ({
                  driver_workflow_status = DriverWorkflowExhausted;
                  driver_workflow_rx_len =
                    network.BN.completed_drive_pending_len;
                  driver_workflow_local = {
                    driver_drain_last = local;
                    driver_drain_exhausted = false;
                  };
                  driver_workflow_network = {
                    buffered_network_io_read_len = 0sz;
                    buffered_network_io_buffered = {
                      buffered_network_read = no_op_read;
                      buffered_network_new_len =
                        network.BN.completed_drive_pending_len;
                    };
                  };
                })
              }
            }
          }
        }
      }
    }
  }
}

fn driver_handshake_traced
  (#log:GR.ref RT.trace)
  (d:top_driver)
  (empty_payload:array U8.t)
  (buffered_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (auth_leaf_der:array U8.t)
  (auth_leaf_der_len:SZ.t)
  (auth_payload:array U8.t)
  (auth_cv_input:array U8.t)
  (auth_cv_input_len:SZ.t)
  (auth_signature:array U8.t)
  (auth_signature_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires top_driver_exactly d 'st0 'buffered buffered_len **
           GR.pts_to log 'history **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to auth_leaf_der 'old_auth_leaf_der **
           pts_to auth_payload 'old_auth_payload **
           pts_to auth_cv_input 'old_auth_cv_input **
           pts_to auth_signature 'old_auth_signature **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'buffered == SZ.v buffered_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_auth_leaf_der == SZ.v auth_leaf_der_len /\
                 B.length 'old_auth_payload == SZ.v certificate_public_key_len /\
                 B.length 'old_auth_cv_input == SZ.v auth_cv_input_len /\
                 B.length 'old_auth_signature == SZ.v auth_signature_len /\
                 Bounds.max_handshake_flight_len <= SZ.v auth_leaf_der_len /\
                 SZ.v certificate_public_key_len <= Bounds.max_public_key_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v auth_cv_input_len /\
                 L.max_signature_len <= SZ.v auth_signature_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 L.max_record_fragment_len <= SZ.v app_out_len)
  returns result:driver_workflow_result
  ensures exists* st1 buffered_after network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes final_history.
           GR.pts_to log final_history **
           HTO.outputs d 'st0 st1 'history final_history buffered_after result.driver_workflow_rx_len (2 * SZ.v fuel)
             (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
             (result.driver_workflow_status = DriverWorkflowOk) **
           pure (RTrace.bounded_trace (SZ.v fuel)
             (result.driver_workflow_status = DriverWorkflowStepFailed)
             'history final_history) **
           pure (STrace.traced 'st0 st1 'history final_history) **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to auth_leaf_der auth_leaf_der_bytes **
           pts_to auth_payload auth_payload_bytes **
           pts_to auth_cv_input auth_cv_input_bytes **
           pts_to auth_signature auth_signature_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length auth_leaf_der_bytes == SZ.v auth_leaf_der_len /\
                 B.length auth_payload_bytes == SZ.v certificate_public_key_len /\
                 B.length auth_cv_input_bytes == SZ.v auth_cv_input_len /\
                 B.length auth_signature_bytes == SZ.v auth_signature_len /\
                 B.length buffered_after == SZ.v result.driver_workflow_rx_len /\
                 B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 st1.CS.cs_model.CS.model_config == 'st0.CS.cs_model.CS.model_config /\
                 (CT.client_end_to_end_invariant 'st0 ==> CT.client_end_to_end_invariant st1) /\
                 (not (ready_write_complete result.driver_workflow_local.driver_drain_last) ==>
                  result.driver_workflow_status == DriverWorkflowStepFailed) /\
                 (result.driver_workflow_status == DriverWorkflowOk ==>
                  st1.CS.cs_model.CS.model_control == CS.ControlApplicationData /\
                  CS.protected_handshake_buffer_empty st1.CS.cs_model))
{
  unfold (top_driver_exactly d 'st0 'buffered buffered_len);
  unfold (driver_exactly d.top_driver_core 'st0 'buffered buffered_len);
  unfold (buffered_driver_exactly (driver_as_buffered d.top_driver_core) 'st0 'buffered buffered_len);
  with model received committed sent. _;
  fold (BN.received_indexed (top_driver_as_buffered d) 'st0 'buffered buffered_len received);
  let result = driver_handshake_indexed #log d empty_payload buffered_len
    network_out network_out_len auth_leaf_der auth_leaf_der_len auth_payload
    auth_cv_input auth_cv_input_len auth_signature auth_signature_len
    certificate_public_key_len server_finished_payload_len app_out app_out_len local_fuel fuel;
  with st1 buffered_after final_history.
    assert (GR.pts_to log final_history **
      Workflow.current d received 'st0 st1 'history final_history buffered_after
        result.driver_workflow_rx_len (SZ.v fuel) (SZ.v network_out_len) (SZ.v certificate_public_key_len)
        (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
        result.driver_workflow_status);
  Workflow.forget d #received #'st0 #st1 #'history #final_history (SZ.v fuel)
    (SZ.v network_out_len) (SZ.v certificate_public_key_len)
    (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
    result.driver_workflow_status;
  HTO.io_forget d #received #'st0 #st1 #'history #final_history (2 * SZ.v fuel)
    (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
    (result.driver_workflow_status = DriverWorkflowOk);
  result
}

ghost fn forget_handshake_outputs
  (d:top_driver) (fuel:nat) (result:driver_workflow_result)
  requires HTO.outputs d 'before 'after 'history 'final_history 'buffered result.driver_workflow_rx_len
    (2 * fuel) (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
    (result.driver_workflow_status = DriverWorkflowOk)
  ensures Interrupted.top_after_write (ready_write_complete result.driver_workflow_local.driver_drain_last)
    d 'after 'buffered result.driver_workflow_rx_len **
    SnapshotOutput.outputs d.top_driver_core.driver_tcp_history 'before 'after 'history 'final_history
      (2 * fuel) (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
      (result.driver_workflow_status = DriverWorkflowOk)
{
  HTO.observe d #'before #'after #'history #'final_history (2 * fuel)
    (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
    (result.driver_workflow_status = DriverWorkflowOk);
  rewrite (Interrupted.top_after_write (not (not (ready_write_complete result.driver_workflow_local.driver_drain_last)))
    d 'after 'buffered result.driver_workflow_rx_len)
    as (Interrupted.top_after_write (ready_write_complete result.driver_workflow_local.driver_drain_last)
      d 'after 'buffered result.driver_workflow_rx_len);
}

fn driver_handshake
  (d:top_driver)
  (empty_payload:array U8.t)
  (buffered_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (auth_leaf_der:array U8.t)
  (auth_leaf_der_len:SZ.t)
  (auth_payload:array U8.t)
  (auth_cv_input:array U8.t)
  (auth_cv_input_len:SZ.t)
  (auth_signature:array U8.t)
  (auth_signature_len:SZ.t)
  (certificate_public_key_len:SZ.t)
  (server_finished_payload_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires top_driver_exactly d 'st0 'buffered buffered_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out 'old_network_out **
           pts_to auth_leaf_der 'old_auth_leaf_der **
           pts_to auth_payload 'old_auth_payload **
           pts_to auth_cv_input 'old_auth_cv_input **
           pts_to auth_signature 'old_auth_signature **
           pts_to app_out 'old_app_out **
           pure (B.length 'empty_payload_bytes == 0 /\
                 B.length 'buffered == SZ.v buffered_len /\
                 B.length 'old_network_out == SZ.v network_out_len /\
                 B.length 'old_auth_leaf_der == SZ.v auth_leaf_der_len /\
                 B.length 'old_auth_payload == SZ.v certificate_public_key_len /\
                 B.length 'old_auth_cv_input == SZ.v auth_cv_input_len /\
                 B.length 'old_auth_signature == SZ.v auth_signature_len /\
                 Bounds.max_handshake_flight_len <= SZ.v auth_leaf_der_len /\
                 SZ.v certificate_public_key_len <= Bounds.max_public_key_len /\
                 Bounds.max_certificate_verify_input_len <= SZ.v auth_cv_input_len /\
                 L.max_signature_len <= SZ.v auth_signature_len /\
                 B.length 'old_app_out == SZ.v app_out_len /\
                 L.max_record_fragment_len <= SZ.v app_out_len)
  returns result: driver_workflow_result
  ensures exists* st1 buffered_after network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes.
           Interrupted.top_after_write
             (ready_write_complete result.driver_workflow_local.driver_drain_last)
             d st1 buffered_after result.driver_workflow_rx_len **
           pts_to empty_payload 'empty_payload_bytes **
           pts_to network_out network_out_bytes **
           pts_to auth_leaf_der auth_leaf_der_bytes **
           pts_to auth_payload auth_payload_bytes **
           pts_to auth_cv_input auth_cv_input_bytes **
           pts_to auth_signature auth_signature_bytes **
           pts_to app_out app_out_bytes **
           pure (B.length auth_leaf_der_bytes == SZ.v auth_leaf_der_len /\
                 B.length auth_payload_bytes == SZ.v certificate_public_key_len /\
                 B.length auth_cv_input_bytes == SZ.v auth_cv_input_len /\
                 B.length auth_signature_bytes == SZ.v auth_signature_len /\
                 B.length buffered_after == SZ.v result.driver_workflow_rx_len /\
                 B.length network_out_bytes == SZ.v network_out_len /\
                 B.length app_out_bytes == SZ.v app_out_len /\
                 st1.CS.cs_model.CS.model_config ==
                   'st0.CS.cs_model.CS.model_config /\
                 (CT.client_end_to_end_invariant 'st0 ==>
                  CT.client_end_to_end_invariant st1) /\
                 (not (ready_write_complete result.driver_workflow_local.driver_drain_last) ==>
                  result.driver_workflow_status == DriverWorkflowStepFailed) /\
                 (result.driver_workflow_status == DriverWorkflowOk ==>
                  st1.CS.cs_model.CS.model_control == CS.ControlApplicationData /\
                  CS.protected_handshake_buffer_empty st1.CS.cs_model))
{
  let log = GR.alloc #RT.trace [];
  let result = driver_handshake_traced #log d empty_payload buffered_len
    network_out network_out_len auth_leaf_der auth_leaf_der_len auth_payload
    auth_cv_input auth_cv_input_len auth_signature auth_signature_len
    certificate_public_key_len server_finished_payload_len app_out app_out_len
    local_fuel fuel;
  forget_handshake_outputs d (SZ.v fuel) result;
  with final_history. assert (GR.pts_to log final_history);
  with st1 buffered_after.
    assert (Interrupted.top_after_write
      (ready_write_complete result.driver_workflow_local.driver_drain_last)
      d st1 buffered_after result.driver_workflow_rx_len);
  unfold (SnapshotOutput.outputs d.top_driver_core.driver_tcp_history 'st0 st1 [] final_history (2 * SZ.v fuel)
    (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
    (result.driver_workflow_status = DriverWorkflowOk));
  GR.free log;
  result
}
