module TLS13.Impl.Client.Driver.Interrupted

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Class.Duplicable

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module Box = Pulse.Lib.Box
module CL = TLS13.ConnectionLog
module CI = Common.ChannelImplementation
module CS = TLS13.Spec.StateMachine
module CPI = Common.ProtocolImplementation
module Cleanup = TLS13.Impl.Client.Driver.Cleanup
module DS = TLS13.Impl.Client.Driver.State
module H = Common.TCP.History
module MR = Pulse.Lib.MonotonicGhostRef
module Seq = FStar.Seq
module SZ = FStar.SizeT
module C = TLS13.Impl.Client

#set-options "--z3rlimit 10"

ghost
fn top_write (d:DS.top_driver) (complete:bool)
requires after_write complete (DS.top_driver_as_buffered d) 'st 'buffered 'buffered_len
ensures top_after_write complete d 'st 'buffered 'buffered_len
{
  rewrite (after_write complete (DS.top_driver_as_buffered d) 'st 'buffered 'buffered_len)
    as (top_after_write complete d 'st 'buffered 'buffered_len);
}

ghost
fn keep_top_live (d:DS.top_driver) (complete:bool)
requires DS.top_driver_exactly d 'st 'buffered 'buffered_len ** pure complete
ensures top_after_write complete d 'st 'buffered 'buffered_len
{
  fold (top_after_write true d 'st 'buffered 'buffered_len);
  rewrite (top_after_write true d 'st 'buffered 'buffered_len)
    as (top_after_write complete d 'st 'buffered 'buffered_len);
}

ghost
fn resume_top (d:DS.top_driver) (complete:bool)
requires top_after_write complete d 'st 'buffered 'buffered_len ** pure complete
ensures DS.top_driver_exactly d 'st 'buffered 'buffered_len
{
  rewrite (top_after_write complete d 'st 'buffered 'buffered_len)
    as (top_after_write true d 'st 'buffered 'buffered_len);
  unfold (top_after_write true d 'st 'buffered 'buffered_len);
}

ghost
fn package_write (d:DS.top_buffered_driver) (complete:bool)
requires settled_indexed complete d.DS.top_buffered_driver_core
  'st 'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write complete d 'st 'buffered 'buffered_len
{
  if complete {
    rewrite (settled_indexed complete d.DS.top_buffered_driver_core
      'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (settled_indexed true d.DS.top_buffered_driver_core
        'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (settled_indexed true d.DS.top_buffered_driver_core
      'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    fold (DS.buffered_driver_exactly d.DS.top_buffered_driver_core 'st 'buffered 'buffered_len);
    fold (DS.top_buffered_driver_exactly d 'st 'buffered 'buffered_len);
    fold (after_write true d 'st 'buffered 'buffered_len);
    rewrite (after_write true d 'st 'buffered 'buffered_len)
      as (after_write complete d 'st 'buffered 'buffered_len)
  } else {
    rewrite (settled_indexed complete d.DS.top_buffered_driver_core
      'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (settled_indexed false d.DS.top_buffered_driver_core
        'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (settled_indexed false d.DS.top_buffered_driver_core
      'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    fold (exactly d.DS.top_buffered_driver_core 'st 'buffered 'buffered_len);
    fold (after_write false d 'st 'buffered 'buffered_len);
    rewrite (after_write false d 'st 'buffered 'buffered_len)
      as (after_write complete d 'st 'buffered 'buffered_len)
  }
}

ghost
fn package_write_sent (d:DS.top_buffered_driver) (complete:bool)
requires settled_indexed complete d.DS.top_buffered_driver_core
  'st 'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write_sent complete d 'st 'buffered 'buffered_len 'sent
{
  fold (after_write_sent complete d 'st 'buffered 'buffered_len 'sent);
}

ghost
fn from_top (d:DS.top_driver)
requires DS.top_driver_exactly d 'st 'buffered 'buffered_len
ensures after_write_sent true (DS.top_driver_as_buffered d)
  'st 'buffered 'buffered_len 'st.CS.cs_wire_log.CL.raw_sent
{
  unfold (DS.top_driver_exactly d 'st 'buffered 'buffered_len);
  unfold (DS.driver_exactly d.DS.top_driver_core 'st 'buffered 'buffered_len);
  unfold (DS.buffered_driver_exactly (DS.driver_as_buffered d.DS.top_driver_core)
    'st 'buffered 'buffered_len);
  with model received committed sent.
    unfold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
      'st 'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent 'st.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    'st 'buffered 'buffered_len model received committed sent);
  fold (settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
    'st 'buffered 'buffered_len model received committed sent);
  package_write_sent (DS.top_driver_as_buffered d) true;
  rewrite (after_write_sent true (DS.top_driver_as_buffered d) 'st 'buffered 'buffered_len sent)
    as (after_write_sent true (DS.top_driver_as_buffered d)
      'st 'buffered 'buffered_len 'st.CS.cs_wire_log.CL.raw_sent);
}

ghost
fn forget_sent (d:DS.top_buffered_driver) (complete:bool)
requires after_write_sent complete d 'st 'buffered 'buffered_len 'sent
ensures after_write complete d 'st 'buffered 'buffered_len
{
  unfold (after_write_sent complete d 'st 'buffered 'buffered_len 'sent);
  with model received committed.
    assert (settled_indexed complete d.DS.top_buffered_driver_core
      'st 'buffered 'buffered_len model received committed 'sent);
  package_write d complete;
}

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
{
  H.lemma_append_partial 'sent_before 'output (SZ.v requested) (SZ.v written);
  Seq.lemma_eq_elim 'st.CS.cs_wire_log.CL.raw_sent
    (Seq.append 'sent_before (CPI.output_prefix 'output requested));
  if SZ.eq written requested {
    fold (DS.buffered_driver_indexed d 'st buffered buffered_len
      'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    fold (settled_indexed true d 'st buffered buffered_len
      'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    rewrite (settled_indexed true d 'st buffered buffered_len
      'model 'received 'committed (Seq.append 'sent_before (CPI.output_prefix 'output written)))
      as (settled_indexed (SZ.eq written requested) d 'st buffered buffered_len
        'model 'received 'committed (Seq.append 'sent_before (CPI.output_prefix 'output written)))
  } else {
    assert (pure (SZ.v written < SZ.v requested));
    fold (indexed d 'st buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    fold (settled_indexed false d 'st buffered buffered_len
      'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    rewrite (settled_indexed false d 'st buffered buffered_len
      'model 'received 'committed (Seq.append 'sent_before (CPI.output_prefix 'output written)))
      as (settled_indexed (SZ.eq written requested) d 'st buffered buffered_len
        'model 'received 'committed (Seq.append 'sent_before (CPI.output_prefix 'output written)))
  }
}

ghost
fn package_top_indexed (d:DS.client_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  settled_indexed false (DS.client_buffered_driver d channel)
    'st 'buffered 'buffered_len 'model 'received 'committed 'sent **
  DS.client_driver_buffers d
ensures top_exactly d 'st 'received 'sent
{
  unfold (settled_indexed false (DS.client_buffered_driver d channel)
    'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
  unfold (indexed (DS.client_buffered_driver d channel) 'st 'buffered
    'buffered_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim (BT.pending 'model) 'buffered;
  fold (indexed (DS.client_buffered_driver d channel) 'st (BT.pending 'model)
    'buffered_len 'model 'received 'committed 'sent);
  fold (top_indexed d 'st 'received 'sent channel 'model 'committed 'buffered_len);
  fold (top_exactly d 'st 'received 'sent);
}

ghost
fn package_top_sent (d:DS.client_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  after_write_sent false (DS.client_top_buffered_driver d channel) 'st 'buffered 'buffered_len 'sent **
  DS.client_driver_buffers d
ensures exists* received. top_exactly d 'st received 'sent
{
  unfold (after_write_sent false (DS.client_top_buffered_driver d channel) 'st 'buffered 'buffered_len 'sent);
  with model received committed.
    assert (settled_indexed false (DS.client_buffered_driver d channel)
      'st 'buffered 'buffered_len model received committed 'sent);
  package_top_indexed d channel;
}

ghost
fn package_top (d:DS.client_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.client_driver_channel (Some channel) **
  exactly (DS.client_buffered_driver d channel) 'st 'buffered 'buffered_len **
  DS.client_driver_buffers d
ensures exists* received sent. top_exactly d 'st received sent
{
  unfold (exactly (DS.client_buffered_driver d channel) 'st 'buffered 'buffered_len);
  with model received committed sent.
    assert (indexed (DS.client_buffered_driver d channel) 'st 'buffered
      'buffered_len model received committed sent);
  fold (settled_indexed false (DS.client_buffered_driver d channel)
    'st 'buffered 'buffered_len model received committed sent);
  package_write_sent (DS.client_top_buffered_driver d channel) false;
  package_top_sent d channel;
}

ghost
fn keep_connected (d:DS.client_driver) (complete:bool)
requires DS.client_driver_connected d 'st 'received 'sent ** pure complete
ensures connected_after_write complete d 'st 'received 'sent
{
  fold (connected_after_write true d 'st 'received 'sent);
  rewrite (connected_after_write true d 'st 'received 'sent)
    as (connected_after_write complete d 'st 'received 'sent);
}

ghost
fn resume_connected (d:DS.client_driver) (complete:bool)
requires connected_after_write complete d 'st 'received 'sent ** pure complete
ensures DS.client_driver_connected d 'st 'received 'sent
{
  rewrite (connected_after_write complete d 'st 'received 'sent)
    as (connected_after_write true d 'st 'received 'sent);
  unfold (connected_after_write true d 'st 'received 'sent);
}

ghost
fn keep_interrupted (d:DS.client_driver) (complete:bool)
requires top_exactly d 'st 'received 'sent ** pure (not complete)
ensures connected_after_write complete d 'st 'received 'sent
{
  fold (connected_after_write false d 'st 'received 'sent);
  rewrite (connected_after_write false d 'st 'received 'sent)
    as (connected_after_write complete d 'st 'received 'sent);
}

ghost
fn open_interrupted (d:DS.client_driver) (complete:bool)
requires connected_after_write complete d 'st 'received 'sent ** pure (not complete)
ensures top_exactly d 'st 'received 'sent
{
  rewrite (connected_after_write complete d 'st 'received 'sent)
    as (connected_after_write false d 'st 'received 'sent);
  unfold (connected_after_write false d 'st 'received 'sent);
}

ghost
fn facts (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures top_exactly d 'st 'received 'sent **
  pure (
    DS.client_driver_received_log_accounted 'st 'received /\
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
{
  unfold (top_exactly d 'st 'received 'sent);
  with channel model committed buffered_len.
    unfold (top_indexed d 'st 'received 'sent channel model committed buffered_len);
  unfold (indexed (DS.client_buffered_driver d channel) 'st
    (BT.pending model) buffered_len model 'received committed 'sent);
  DS.lemma_client_driver_wire_logs_match_received_accounted
    'st 'received 'st.CS.cs_wire_log.CL.raw_sent (BT.pending model) buffered_len;
  fold (indexed (DS.client_buffered_driver d channel) 'st
    (BT.pending model) buffered_len model 'received committed 'sent);
  fold (top_indexed d 'st 'received 'sent channel model committed buffered_len);
  fold (top_exactly d 'st 'received 'sent);
}

ghost
fn recall_history (d:DS.client_driver)
requires
  top_exactly d 'st 'received 'sent **
  DS.client_channel_snapshot d 'old_received 'old_sent 'old_log
ensures
  top_exactly d 'st 'received 'sent **
  DS.client_channel_snapshot d 'old_received 'old_sent 'old_log **
  pure (CPI.histories_ahead 'old_received 'old_sent 'received 'sent)
{
  unfold (DS.client_channel_snapshot d 'old_received 'old_sent 'old_log);
  with old_st. _;
  dup (MR.snapshot d.DS.client_driver_tcp_history
    (DS.wire_history 'old_received 'old_sent)) ();
  unfold (top_exactly d 'st 'received 'sent);
  with channel model committed buffered_len.
    unfold (top_indexed d 'st 'received 'sent channel model committed buffered_len);
  unfold (indexed (DS.client_buffered_driver d channel) 'st
    (BT.pending model) buffered_len model 'received committed 'sent);
  MR.recall_snapshot d.DS.client_driver_tcp_history #1.0R
    #(DS.wire_history 'received 'sent)
    #(DS.wire_history 'old_received 'old_sent);
  CI.lemma_io_history_preorder_extends
    (DS.wire_history 'old_received 'old_sent) (DS.wire_history 'received 'sent);
  fold (indexed (DS.client_buffered_driver d channel) 'st
    (BT.pending model) buffered_len model 'received committed 'sent);
  fold (top_indexed d 'st 'received 'sent channel model committed buffered_len);
  fold (top_exactly d 'st 'received 'sent);
  fold (DS.client_channel_snapshot d 'old_received 'old_sent 'old_log);
}

fn close_indexed (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures
  Cleanup.closed_indexed d 'st (DS.wire_history 'received 'sent) **
  MR.snapshot d.DS.client_driver_tcp_history (DS.wire_history 'received 'sent) **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
{
  unfold (top_exactly d 'st 'received 'sent);
  with channel model committed buffered_len.
    assert (top_indexed d 'st 'received 'sent channel model committed buffered_len);
  unfold (top_indexed d 'st 'received 'sent channel model committed buffered_len);
  let current = Box.(!d.DS.client_driver_channel);
  let concrete_channel = Some?.v current;
  assert (pure (concrete_channel == channel));
  rewrite (indexed (DS.client_buffered_driver d channel) 'st
    (BT.pending model) buffered_len model 'received committed 'sent)
    as (indexed (DS.client_buffered_driver d concrete_channel) 'st
      (BT.pending model) buffered_len model 'received committed 'sent);
  unfold (indexed (DS.client_buffered_driver d concrete_channel) 'st
    (BT.pending model) buffered_len model 'received committed 'sent);
  MR.take_snapshot d.DS.client_driver_tcp_history (DS.wire_history 'received 'sent);
  let detached = BT.close_detach concrete_channel;
  with detached_model.
    assert (BT.is_storage detached detached_model);
  BT.lemma_same_storage_unique concrete_channel d.DS.client_driver_storage detached;
  rewrite (BT.is_storage detached detached_model)
    as (BT.is_storage d.DS.client_driver_storage detached_model);
  Box.(d.DS.client_driver_channel := DS.no_channel);
  rewrite (DS.buffered_driver_canonical_progress
    (DS.client_buffered_driver d concrete_channel) 'st)
    as (DS.client_driver_canonical_progress d 'st);
  Cleanup.free_disconnected_client_driver_indexed d
}

fn close (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures
  DS.client_driver_closed d 'st **
  MR.snapshot d.DS.client_driver_tcp_history (DS.wire_history 'received 'sent) **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
{
  close_indexed d;
  Cleanup.forget_history d;
}
