module TLS13.Impl.Server.Driver.Interrupted

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module Box = Pulse.Lib.Box
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Server.Driver.State
module H = Common.TCP.History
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

fn close (d:DS.top_server_driver)
requires top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures
  DS.top_server_driver_closed d 'st 'certificate_chain 'credential_identity **
  DS.top_server_driver_io_history_snapshot d 'received 'sent **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
