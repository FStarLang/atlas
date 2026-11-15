module TLS13.Impl.Client.Driver.Interrupted

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module Box = Pulse.Lib.Box
module C = TLS13.Impl.Client
module Cleanup = TLS13.Impl.Client.Driver.Cleanup
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module CPI = Common.ProtocolImplementation
module DS = TLS13.Impl.Client.Driver.State
module H = Common.TCP.History
module MR = Pulse.Lib.MonotonicGhostRef
module Seq = FStar.Seq
module SZ = FStar.SizeT

noextract
let indexed
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  (model:BT.phys_buffer)
  (received committed sent:B.bytes)
  : slprop =
  C.connection_exactly d.DS.buffered_driver_client st **
  DS.buffered_driver_canonical_progress d st **
  BT.is_buffered d.DS.buffered_driver_channel model received committed sent **
  MR.pts_to d.DS.buffered_driver_tcp_history #1.0R (DS.wire_history received sent) **
  pure (
    BT.same_storage d.DS.buffered_driver_channel d.DS.buffered_driver_storage /\
    BT.capacity model == SZ.v DS.driver_rx_capacity /\
    Seq.equal (BT.pending model) buffered /\
    DS.client_driver_wire_logs_match_witness st received
      st.CS.cs_wire_log.CL.raw_sent committed buffered buffered_len /\
    H.bytes_exact_prefix sent st.CS.cs_wire_log.CL.raw_sent /\
    B.length sent < B.length st.CS.cs_wire_log.CL.raw_sent)

noextract
let exactly
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  exists* model received committed sent.
    indexed d st buffered buffered_len model received committed sent

noextract
let settled_indexed
  (complete:bool)
  (d:DS.buffered_driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  (model:BT.phys_buffer)
  (received committed sent:B.bytes)
  : slprop =
  if complete
  then DS.buffered_driver_indexed d st buffered buffered_len model received committed sent
  else indexed d st buffered buffered_len model received committed sent

noextract
let after_write
  (complete:bool)
  (d:DS.top_buffered_driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  if complete
  then DS.top_buffered_driver_exactly d st buffered buffered_len
  else exactly d.DS.top_buffered_driver_core st buffered buffered_len

noextract
let after_write_sent
  (complete:bool)
  (d:DS.top_buffered_driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  (sent:B.bytes)
  : slprop =
  exists* model received committed.
    settled_indexed complete d.DS.top_buffered_driver_core
      st buffered buffered_len model received committed sent

noextract
let top_after_write
  (complete:bool)
  (d:DS.top_driver)
  (st:CS.connection_state)
  (buffered:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  if complete
  then DS.top_driver_exactly d st buffered buffered_len
  else exactly (DS.driver_as_buffered d.DS.top_driver_core) st buffered buffered_len

ghost
fn top_write (d:DS.top_driver) (complete:bool)
requires after_write complete (DS.top_driver_as_buffered d) 'st 'buffered 'buffered_len
ensures top_after_write complete d 'st 'buffered 'buffered_len

ghost
fn keep_top_live (d:DS.top_driver) (complete:bool)
requires DS.top_driver_exactly d 'st 'buffered 'buffered_len ** pure complete
ensures top_after_write complete d 'st 'buffered 'buffered_len

ghost
fn resume_top (d:DS.top_driver) (complete:bool)
requires top_after_write complete d 'st 'buffered 'buffered_len ** pure complete
ensures DS.top_driver_exactly d 'st 'buffered 'buffered_len

ghost
fn package_write (d:DS.top_buffered_driver) (complete:bool)
requires settled_indexed complete d.DS.top_buffered_driver_core
  'st 'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write complete d 'st 'buffered 'buffered_len

ghost
fn package_write_sent (d:DS.top_buffered_driver) (complete:bool)
requires settled_indexed complete d.DS.top_buffered_driver_core
  'st 'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write_sent complete d 'st 'buffered 'buffered_len 'sent

ghost
fn from_top (d:DS.top_driver)
requires DS.top_driver_exactly d 'st 'buffered 'buffered_len
ensures after_write_sent true (DS.top_driver_as_buffered d)
  'st 'buffered 'buffered_len 'st.CS.cs_wire_log.CL.raw_sent

ghost
fn forget_sent (d:DS.top_buffered_driver) (complete:bool)
requires after_write_sent complete d 'st 'buffered 'buffered_len 'sent
ensures after_write complete d 'st 'buffered 'buffered_len

ghost
fn finish_write (d:DS.buffered_driver) (written requested:SZ.t)
  (buffered:Ghost.erased B.bytes) (buffered_len:Ghost.erased SZ.t)
requires
  C.connection_exactly d.DS.buffered_driver_client 'st **
  DS.buffered_driver_canonical_progress d 'st **
  BT.is_buffered d.DS.buffered_driver_channel 'model 'received 'committed
    (Seq.append 'sent_before (CPI.output_prefix 'output written)) **
  MR.pts_to d.DS.buffered_driver_tcp_history #1.0R
    (DS.wire_history 'received
      (Seq.append 'sent_before (CPI.output_prefix 'output written))) **
  pure (
    SZ.v written <= SZ.v requested /\ SZ.v requested <= B.length 'output /\
    BT.same_storage d.DS.buffered_driver_channel d.DS.buffered_driver_storage /\
    BT.capacity 'model == SZ.v DS.driver_rx_capacity /\
    Seq.equal (BT.pending 'model) buffered /\
    DS.client_driver_wire_logs_match_witness 'st 'received
      'st.CS.cs_wire_log.CL.raw_sent 'committed buffered buffered_len /\
    Seq.equal 'st.CS.cs_wire_log.CL.raw_sent
      (Seq.append 'sent_before (CPI.output_prefix 'output requested)))
ensures
  settled_indexed (SZ.eq written requested) d 'st buffered buffered_len
    'model 'received 'committed
    (Seq.append 'sent_before (CPI.output_prefix 'output written))

noextract
let top_indexed
  (d:DS.client_driver)
  (st:CS.connection_state)
  (received sent:B.bytes)
  (channel:BT.t)
  (model:BT.phys_buffer)
  (committed:B.bytes)
  (buffered_len:SZ.t)
  : slprop =
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  indexed (DS.client_buffered_driver d channel) st
    (BT.pending model) buffered_len model received committed sent **
  DS.client_driver_buffers d **
  pure (SZ.v buffered_len == B.length (BT.pending model))

noextract
let top_exactly
  (d:DS.client_driver)
  (st:CS.connection_state)
  (received sent:B.bytes)
  : slprop =
  exists* channel model committed buffered_len.
    top_indexed d st received sent channel model committed buffered_len

noextract
let connected_after_write
  (complete:bool)
  (d:DS.client_driver)
  (st:CS.connection_state)
  (received sent:B.bytes)
  : slprop =
  if complete then DS.client_driver_connected d st received sent
  else top_exactly d st received sent

ghost
fn package_top_indexed (d:DS.client_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  settled_indexed false (DS.client_buffered_driver d channel)
    'st 'buffered 'buffered_len 'model 'received 'committed 'sent **
  DS.client_driver_buffers d
ensures top_exactly d 'st 'received 'sent

ghost
fn package_top_sent (d:DS.client_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  after_write_sent false (DS.client_top_buffered_driver d channel) 'st 'buffered 'buffered_len 'sent **
  DS.client_driver_buffers d
ensures exists* received. top_exactly d 'st received 'sent

ghost
fn package_top (d:DS.client_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  exactly (DS.client_buffered_driver d channel) 'st 'buffered 'buffered_len **
  DS.client_driver_buffers d
ensures exists* received sent. top_exactly d 'st received sent

ghost
fn keep_connected (d:DS.client_driver) (complete:bool)
requires DS.client_driver_connected d 'st 'received 'sent ** pure complete
ensures connected_after_write complete d 'st 'received 'sent

ghost
fn resume_connected (d:DS.client_driver) (complete:bool)
requires connected_after_write complete d 'st 'received 'sent ** pure complete
ensures DS.client_driver_connected d 'st 'received 'sent

ghost
fn keep_interrupted (d:DS.client_driver) (complete:bool)
requires top_exactly d 'st 'received 'sent ** pure (not complete)
ensures connected_after_write complete d 'st 'received 'sent

ghost
fn open_interrupted (d:DS.client_driver) (complete:bool)
requires connected_after_write complete d 'st 'received 'sent ** pure (not complete)
ensures top_exactly d 'st 'received 'sent

ghost
fn facts (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures top_exactly d 'st 'received 'sent **
  pure (
    DS.client_driver_received_log_accounted 'st 'received /\
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)

ghost
fn recall_history (d:DS.client_driver)
requires
  top_exactly d 'st 'received 'sent **
  DS.client_channel_snapshot d 'old_received 'old_sent 'old_log
ensures
  top_exactly d 'st 'received 'sent **
  DS.client_channel_snapshot d 'old_received 'old_sent 'old_log **
  pure (CPI.histories_ahead 'old_received 'old_sent 'received 'sent)

fn close_indexed (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures
  Cleanup.closed_indexed d 'st (DS.wire_history 'received 'sent) **
  MR.snapshot d.DS.client_driver_tcp_history (DS.wire_history 'received 'sent) **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)

fn close (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures
  DS.client_driver_closed d 'st **
  MR.snapshot d.DS.client_driver_tcp_history (DS.wire_history 'received 'sent) **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
