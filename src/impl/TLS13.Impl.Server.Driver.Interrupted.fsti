module TLS13.Impl.Server.Driver.Interrupted

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module Box = Pulse.Lib.Box
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module CPI = Common.ProtocolImplementation
module DS = TLS13.Impl.Server.Driver.State
module BTrans = TLS13.Impl.Server.Driver.BufferedTransport
module H = Common.TCP.History
module IO = Common.TCP
module MR = Pulse.Lib.MonotonicGhostRef
module O = TLS13.Impl.ServerCredentials
module S = TLS13.Impl.Server
module Seq = FStar.Seq
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT

noextract
let indexed
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  (model:BT.phys_buffer)
  (received committed sent:B.bytes)
  : slprop =
  S.connection_exactly d.DS.buffered_driver_server st **
  O.is_server_credentials d.DS.buffered_driver_credentials
    certificate_chain credential_identity **
  DS.buffered_driver_canonical_progress d st **
  BT.is_buffered d.DS.buffered_driver_channel model received committed sent **
  MR.pts_to d.DS.buffered_driver_tcp_history #1.0R
    (DS.server_driver_history received sent) **
  pure (
    BT.same_storage d.DS.buffered_driver_channel d.DS.buffered_driver_storage /\
    BT.capacity model == SZ.v DS.driver_rx_capacity /\
    Seq.equal (BT.pending model) buffered /\
    DS.server_driver_wire_logs_match_witness st received
      st.CS.cs_wire_log.CL.raw_sent committed buffered buffered_len /\
    H.bytes_exact_prefix sent st.CS.cs_wire_log.CL.raw_sent /\
    B.length sent < B.length st.CS.cs_wire_log.CL.raw_sent /\
    ST.server_end_to_end_invariant st /\
    DS.server_driver_config_matches_credentials st certificate_chain credential_identity /\
    DS.server_driver_supported_profile_selection st credential_identity)

noextract
let exactly
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  exists* model received committed sent.
    indexed d st certificate_chain credential_identity buffered buffered_len
      model received committed sent

noextract
let settled_indexed
  (complete:bool)
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  (model:BT.phys_buffer)
  (received committed sent:B.bytes)
  : slprop =
  if complete
  then DS.buffered_driver_indexed d st certificate_chain credential_identity
    buffered buffered_len model received committed sent
  else indexed d st certificate_chain credential_identity
    buffered buffered_len model received committed sent

noextract
let after_write_sent
  (complete:bool)
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  (sent:B.bytes)
  : slprop =
  exists* model received committed.
    settled_indexed complete d st certificate_chain credential_identity
      buffered buffered_len model received committed sent

noextract
let after_write
  (complete:bool)
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  if complete
  then DS.buffered_driver_exactly d st certificate_chain credential_identity buffered buffered_len
  else exactly d st certificate_chain credential_identity buffered buffered_len

ghost
fn keep_live (d:DS.buffered_driver) (complete:bool)
requires DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len ** pure complete
ensures after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len

ghost
fn reindex (d:DS.buffered_driver) (before after:bool)
requires after_write before d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len ** pure (before == after)
ensures after_write after d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len

ghost
fn resume (d:DS.buffered_driver) (complete:bool)
requires after_write complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len ** pure complete
ensures DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len

ghost
fn package_write (d:DS.buffered_driver) (complete:bool)
requires settled_indexed complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len

ghost
fn package_write_sent (d:DS.buffered_driver) (complete:bool)
requires settled_indexed complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write_sent complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'sent

ghost
fn from_live (d:DS.buffered_driver)
requires DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len
ensures after_write_sent true d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'st.CS.cs_wire_log.CL.raw_sent

ghost
fn forget_sent (d:DS.buffered_driver) (complete:bool)
requires after_write_sent complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'sent
ensures after_write complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len

ghost
fn observe_sent (d:DS.buffered_driver) (complete:bool)
requires after_write_sent complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'sent
ensures after_write complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len **
  (exists* received. MR.snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history received 'sent))

ghost
fn finish_write (d:DS.buffered_driver) (written requested:SZ.t)
  (buffered:Ghost.erased B.bytes) (buffered_len:Ghost.erased SZ.t)
requires
  S.connection_exactly d.DS.buffered_driver_server 'st **
  O.is_server_credentials d.DS.buffered_driver_credentials
    'certificate_chain 'credential_identity **
  DS.buffered_driver_canonical_progress d 'st **
  BT.is_buffered d.DS.buffered_driver_channel 'model 'received 'committed
    (Seq.append 'sent_before (CPI.output_prefix 'output written)) **
  MR.pts_to d.DS.buffered_driver_tcp_history #1.0R
    (DS.server_driver_history 'received
      (Seq.append 'sent_before (CPI.output_prefix 'output written))) **
  pure (
    SZ.v written <= SZ.v requested /\ SZ.v requested <= B.length 'output /\
    BT.same_storage d.DS.buffered_driver_channel d.DS.buffered_driver_storage /\
    BT.capacity 'model == SZ.v DS.driver_rx_capacity /\
    Seq.equal (BT.pending 'model) buffered /\
    DS.server_driver_wire_logs_match_witness 'st 'received
      'st.CS.cs_wire_log.CL.raw_sent 'committed buffered buffered_len /\
    Seq.equal 'st.CS.cs_wire_log.CL.raw_sent
      (Seq.append 'sent_before (CPI.output_prefix 'output requested)) /\
    ST.server_end_to_end_invariant 'st /\
    DS.server_driver_config_matches_credentials 'st 'certificate_chain 'credential_identity /\
    DS.server_driver_supported_profile_selection 'st 'credential_identity)
ensures
  settled_indexed (SZ.eq written requested) d 'st 'certificate_chain 'credential_identity
    buffered buffered_len 'model 'received 'committed
    (Seq.append 'sent_before (CPI.output_prefix 'output written))

noextract
let top_indexed
  (d:DS.top_server_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (received sent:B.bytes)
  (channel:BT.t)
  (model:BT.phys_buffer)
  (committed:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  indexed (DS.top_server_as_buffered d channel) st certificate_chain credential_identity
    (BT.pending model) buffered_len model received committed sent **
  DS.top_server_driver_buffers d **
  pure (SZ.v buffered_len == B.length (BT.pending model))

noextract
let top_exactly
  (d:DS.top_server_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (received sent:B.bytes)
  : slprop =
  exists* channel model committed buffered_len.
    top_indexed d st certificate_chain credential_identity received sent
      channel model committed buffered_len

noextract
let top_after_write
  (complete:bool)
  (d:DS.top_server_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (received sent:B.bytes)
  : slprop =
  if complete
  then DS.top_server_driver_connected d st certificate_chain credential_identity received sent
  else top_exactly d st certificate_chain credential_identity received sent

ghost
fn package_top_indexed (d:DS.top_server_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  settled_indexed false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
  DS.top_server_driver_buffers d
ensures top_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent

ghost
fn package_top_sent (d:DS.top_server_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  after_write_sent false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'sent **
  DS.top_server_driver_buffers d
ensures exists* received.
  top_after_write false d 'st 'certificate_chain 'credential_identity received 'sent

ghost
fn package_top (d:DS.top_server_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  exactly (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len **
  DS.top_server_driver_buffers d
ensures exists* received sent.
  top_after_write false d 'st 'certificate_chain 'credential_identity received sent

ghost
fn keep_top_live (d:DS.top_server_driver) (complete:bool)
requires DS.top_server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent ** pure complete
ensures top_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent

ghost
fn resume_top (d:DS.top_server_driver)
requires top_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures DS.top_server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent

ghost
fn open_top_interrupted (d:DS.top_server_driver)
requires top_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent

fn close_indexed (d:DS.top_server_driver)
requires top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures
  BTrans.closed_indexed d 'st 'certificate_chain 'credential_identity 'received 'sent **
  DS.top_server_driver_io_history_snapshot d 'received 'sent **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)

fn close (d:DS.top_server_driver)
requires top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures
  DS.top_server_driver_closed d 'st 'certificate_chain 'credential_identity **
  DS.top_server_driver_io_history_snapshot d 'received 'sent **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)

noextract
let raw_after_write
  (complete:bool)
  (d:DS.server_driver)
  (st:CS.connection_state)
  (certificate_chain:B.bytes)
  (credential_identity:CS.server_credential_identity)
  (received sent:B.bytes)
  : slprop =
  if complete then
    DS.server_driver_connected d st certificate_chain credential_identity received sent
  else
    DS.server_driver_closed d st certificate_chain credential_identity **
    DS.server_driver_io_history_snapshot d received sent **
    pure (
      H.bytes_exact_prefix sent st.CS.cs_wire_log.CL.raw_sent /\
      B.length sent < B.length st.CS.cs_wire_log.CL.raw_sent)

ghost
fn keep_raw_live (d:DS.server_driver) (complete:bool)
requires DS.server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent ** pure complete
ensures raw_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent

ghost
fn resume_raw (d:DS.server_driver) (complete:bool)
requires raw_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent **
  pure complete
ensures DS.server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent

ghost
fn reindex_raw (d:DS.server_driver) (before after:bool)
requires raw_after_write before d 'st 'certificate_chain 'credential_identity 'received 'sent **
  pure (before == after)
ensures raw_after_write after d 'st 'certificate_chain 'credential_identity 'received 'sent

fn close_raw (d:DS.server_driver) (channel:IO.channel)
requires
  S.connection_exactly d.DS.server_driver_server 'st **
  O.is_server_credentials d.DS.server_driver_credentials 'certificate_chain 'credential_identity **
  DS.server_driver_canonical_progress d 'st **
  Box.pts_to d.DS.server_driver_channel (Some channel) **
  IO.is_channel channel 'received 'sent **
  DS.server_driver_io_history d 'received 'sent **
  DS.server_driver_buffers d 'buffered 'buffered_len **
  pure (
    ST.server_end_to_end_invariant 'st /\
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
ensures raw_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent

ghost
fn recall_history (d:DS.top_server_driver)
requires
  top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent **
  DS.top_server_channel_snapshot d 'old_received 'old_sent 'old_log
ensures
  top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent **
  DS.top_server_channel_snapshot d 'old_received 'old_sent 'old_log **
  pure (CPI.histories_ahead 'old_received 'old_sent 'received 'sent)
