module TLS13.Impl.Server.Driver.Interrupted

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

#set-options "--z3rlimit 10"

ghost
fn keep_live (d:DS.buffered_driver) (complete:bool)
requires DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len ** pure complete
ensures after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len
{
  fold (after_write true d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  rewrite (after_write true d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len)
    as (after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
}

ghost
fn reindex (d:DS.buffered_driver) (before after:bool)
requires after_write before d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len ** pure (before == after)
ensures after_write after d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len
{
  rewrite (after_write before d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len)
    as (after_write after d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
}

ghost
fn resume (d:DS.buffered_driver) (complete:bool)
requires after_write complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len ** pure complete
ensures DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len
{
  reindex d complete true;
  unfold (after_write true d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
}

ghost
fn package_write (d:DS.buffered_driver) (complete:bool)
requires settled_indexed complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len
{
  if complete {
    rewrite (settled_indexed complete d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (settled_indexed true d 'st 'certificate_chain 'credential_identity
        'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (settled_indexed true d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent);
    fold (DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len);
    fold (after_write true d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
    rewrite (after_write true d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len)
      as (after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len)
  } else {
    rewrite (settled_indexed complete d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (settled_indexed false d 'st 'certificate_chain 'credential_identity
        'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (settled_indexed false d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'model 'received 'committed 'sent);
    fold (exactly d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
    fold (after_write false d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
    rewrite (after_write false d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len)
      as (after_write complete d 'st 'certificate_chain 'credential_identity 'buffered 'buffered_len)
  }
}

ghost
fn package_write_sent (d:DS.buffered_driver) (complete:bool)
requires settled_indexed complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'model 'received 'committed 'sent
ensures after_write_sent complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'sent
{
  fold (after_write_sent complete d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'sent);
}

ghost
fn from_live (d:DS.buffered_driver)
requires DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len
ensures after_write_sent true d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'st.CS.cs_wire_log.CL.raw_sent
{
  unfold (DS.buffered_driver_exactly d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len);
  with model received committed sent.
    unfold (DS.buffered_driver_indexed d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent 'st.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len model received committed sent);
  fold (settled_indexed true d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len model received committed sent);
  package_write_sent d true;
  rewrite (after_write_sent true d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len sent)
    as (after_write_sent true d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len 'st.CS.cs_wire_log.CL.raw_sent);
}

ghost
fn forget_sent (d:DS.buffered_driver) (complete:bool)
requires after_write_sent complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'sent
ensures after_write complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len
{
  unfold (after_write_sent complete d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'sent);
  with model received committed.
    assert (settled_indexed complete d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
  package_write d complete;
}

ghost
fn snapshot_indexed (d:DS.buffered_driver) (complete:bool)
  (#model:BT.phys_buffer) (#received:B.bytes) (#committed:B.bytes)
requires settled_indexed complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len model received committed 'sent
ensures settled_indexed complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len model received committed 'sent **
  MR.snapshot d.DS.buffered_driver_tcp_history (DS.server_driver_history received 'sent)
{
  if complete {
    rewrite (settled_indexed complete d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent)
      as (settled_indexed true d 'st 'certificate_chain 'credential_identity
        'buffered 'buffered_len model received committed 'sent);
    unfold (settled_indexed true d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    unfold (DS.buffered_driver_indexed d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    MR.take_snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received 'sent);
    fold (DS.buffered_driver_indexed d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    fold (settled_indexed true d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    rewrite (settled_indexed true d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent)
      as (settled_indexed complete d 'st 'certificate_chain 'credential_identity
        'buffered 'buffered_len model received committed 'sent);
  } else {
    rewrite (settled_indexed complete d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent)
      as (settled_indexed false d 'st 'certificate_chain 'credential_identity
        'buffered 'buffered_len model received committed 'sent);
    unfold (settled_indexed false d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    unfold (indexed d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    MR.take_snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received 'sent);
    fold (indexed d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    fold (settled_indexed false d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent);
    rewrite (settled_indexed false d 'st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed 'sent)
      as (settled_indexed complete d 'st 'certificate_chain 'credential_identity
        'buffered 'buffered_len model received committed 'sent);
  }
}

ghost
fn observe_sent (d:DS.buffered_driver) (complete:bool)
requires after_write_sent complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len 'sent
ensures after_write complete d 'st 'certificate_chain 'credential_identity
  'buffered 'buffered_len **
  (exists* received. MR.snapshot d.DS.buffered_driver_tcp_history
    (DS.server_driver_history received 'sent))
{
  unfold (after_write_sent complete d 'st 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'sent);
  with model received committed. _;
  snapshot_indexed d complete #model #received #committed;
  package_write d complete;
}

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
{
  H.lemma_append_partial 'sent_before 'output (SZ.v requested) (SZ.v written);
  Seq.lemma_eq_elim 'st.CS.cs_wire_log.CL.raw_sent
    (Seq.append 'sent_before (CPI.output_prefix 'output requested));
  if SZ.eq written requested {
    fold (DS.buffered_driver_indexed d 'st 'certificate_chain 'credential_identity
      buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    fold (settled_indexed true d 'st 'certificate_chain 'credential_identity
      buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    rewrite (settled_indexed true d 'st 'certificate_chain 'credential_identity
      buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)))
      as (settled_indexed (SZ.eq written requested) d 'st 'certificate_chain 'credential_identity
        buffered buffered_len 'model 'received 'committed
        (Seq.append 'sent_before (CPI.output_prefix 'output written)))
  } else {
    assert (pure (SZ.v written < SZ.v requested));
    fold (indexed d 'st 'certificate_chain 'credential_identity
      buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    fold (settled_indexed false d 'st 'certificate_chain 'credential_identity
      buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)));
    rewrite (settled_indexed false d 'st 'certificate_chain 'credential_identity
      buffered buffered_len 'model 'received 'committed
      (Seq.append 'sent_before (CPI.output_prefix 'output written)))
      as (settled_indexed (SZ.eq written requested) d 'st 'certificate_chain 'credential_identity
        buffered buffered_len 'model 'received 'committed
        (Seq.append 'sent_before (CPI.output_prefix 'output written)))
  }
}

ghost
fn package_top_indexed (d:DS.top_server_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  settled_indexed false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent **
  DS.top_server_driver_buffers d
ensures top_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  unfold (settled_indexed false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent);
  unfold (indexed (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim (BT.pending 'model) 'buffered;
  fold (indexed (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity (BT.pending 'model) 'buffered_len 'model 'received 'committed 'sent);
  fold (top_indexed d 'st 'certificate_chain 'credential_identity 'received 'sent
    channel 'model 'committed 'buffered_len);
  fold (top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent);
  fold (top_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

ghost
fn package_top_sent (d:DS.top_server_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  after_write_sent false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'sent **
  DS.top_server_driver_buffers d
ensures exists* received.
  top_after_write false d 'st 'certificate_chain 'credential_identity received 'sent
{
  unfold (after_write_sent false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len 'sent);
  with model received committed. _;
  package_top_indexed d channel;
}

ghost
fn package_top (d:DS.top_server_driver) (channel:BT.t)
requires
  Box.pts_to d.DS.top_server_driver_channel (Some channel) **
  exactly (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len **
  DS.top_server_driver_buffers d
ensures exists* received sent.
  top_after_write false d 'st 'certificate_chain 'credential_identity received sent
{
  unfold (exactly (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len);
  with model received committed sent.
    assert (indexed (DS.top_server_as_buffered d channel) 'st 'certificate_chain
      'credential_identity 'buffered 'buffered_len model received committed sent);
  fold (settled_indexed false (DS.top_server_as_buffered d channel) 'st 'certificate_chain
    'credential_identity 'buffered 'buffered_len model received committed sent);
  package_write_sent (DS.top_server_as_buffered d channel) false;
  package_top_sent d channel;
}

ghost
fn keep_top_live (d:DS.top_server_driver) (complete:bool)
requires DS.top_server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent ** pure complete
ensures top_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  fold (top_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent);
  rewrite (top_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent)
    as (top_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

ghost
fn resume_top (d:DS.top_server_driver)
requires top_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures DS.top_server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  unfold (top_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

ghost
fn open_top_interrupted (d:DS.top_server_driver)
requires top_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  unfold (top_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

fn close_indexed (d:DS.top_server_driver)
requires top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures
  BTrans.closed_indexed d 'st 'certificate_chain 'credential_identity 'received 'sent **
  DS.top_server_driver_io_history_snapshot d 'received 'sent **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
{
  unfold (top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent);
  with channel model committed buffered_len.
    assert (top_indexed d 'st 'certificate_chain 'credential_identity 'received 'sent
      channel model committed buffered_len);
  unfold (top_indexed d 'st 'certificate_chain 'credential_identity 'received 'sent
    channel model committed buffered_len);
  let current = Box.(!d.DS.top_server_driver_channel);
  let concrete_channel = Some?.v current;
  assert (pure (concrete_channel == channel));
  rewrite (indexed (DS.top_server_as_buffered d channel)
    'st 'certificate_chain 'credential_identity
    (BT.pending model) buffered_len model 'received committed 'sent)
    as (indexed (DS.top_server_as_buffered d concrete_channel)
      'st 'certificate_chain 'credential_identity
      (BT.pending model) buffered_len model 'received committed 'sent);
  unfold (indexed (DS.top_server_as_buffered d concrete_channel)
    'st 'certificate_chain 'credential_identity
    (BT.pending model) buffered_len model 'received committed 'sent);
  MR.take_snapshot d.DS.top_server_driver_tcp_history
    (DS.server_driver_history 'received 'sent);
  fold (DS.top_server_driver_io_history_snapshot d 'received 'sent);
  let detached = BT.close_detach concrete_channel;
  with detached_model.
    assert (BT.is_storage detached detached_model);
  BT.lemma_same_storage_unique concrete_channel d.DS.top_server_driver_storage detached;
  rewrite (BT.is_storage detached detached_model)
    as (BT.is_storage d.DS.top_server_driver_storage detached_model);
  Box.(d.DS.top_server_driver_channel := DS.no_buffered_channel);
  unfold (DS.buffered_driver_canonical_progress
    (DS.top_server_as_buffered d concrete_channel) 'st);
  fold (DS.top_server_driver_canonical_progress d 'st);
  fold (BTrans.closed_indexed d 'st 'certificate_chain 'credential_identity 'received 'sent)
}

fn close (d:DS.top_server_driver)
requires top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures
  DS.top_server_driver_closed d 'st 'certificate_chain 'credential_identity **
  DS.top_server_driver_io_history_snapshot d 'received 'sent **
  pure (
    H.bytes_exact_prefix 'sent 'st.CS.cs_wire_log.CL.raw_sent /\
    B.length 'sent < B.length 'st.CS.cs_wire_log.CL.raw_sent)
{
  close_indexed d;
  BTrans.forget_history d;
}

ghost
fn keep_raw_live (d:DS.server_driver) (complete:bool)
requires DS.server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent ** pure complete
ensures raw_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  fold (raw_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent);
  rewrite (raw_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent)
    as (raw_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

ghost
fn resume_raw (d:DS.server_driver) (complete:bool)
requires raw_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent **
  pure complete
ensures DS.server_driver_connected
  d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  rewrite (raw_after_write complete d 'st 'certificate_chain 'credential_identity 'received 'sent)
    as (raw_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent);
  unfold (raw_after_write true d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

ghost
fn reindex_raw (d:DS.server_driver) (before after:bool)
requires raw_after_write before d 'st 'certificate_chain 'credential_identity 'received 'sent **
  pure (before == after)
ensures raw_after_write after d 'st 'certificate_chain 'credential_identity 'received 'sent
{
  rewrite (raw_after_write before d 'st 'certificate_chain 'credential_identity 'received 'sent)
    as (raw_after_write after d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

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
{
  unfold (DS.server_driver_io_history d 'received 'sent);
  MR.take_snapshot d.DS.server_driver_tcp_history (DS.server_driver_history 'received 'sent);
  fold (DS.server_driver_io_history d 'received 'sent);
  fold (DS.server_driver_io_history_snapshot d 'received 'sent);
  IO.close channel;
  Box.(d.DS.server_driver_channel := DS.no_channel);
  fold (DS.server_driver_closed d 'st 'certificate_chain 'credential_identity);
  fold (raw_after_write false d 'st 'certificate_chain 'credential_identity 'received 'sent);
}

ghost
fn recall_history (d:DS.top_server_driver)
requires
  top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent **
  DS.top_server_channel_snapshot d 'old_received 'old_sent 'old_log
ensures
  top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent **
  DS.top_server_channel_snapshot d 'old_received 'old_sent 'old_log **
  pure (CPI.histories_ahead 'old_received 'old_sent 'received 'sent)
{
  unfold (DS.top_server_channel_snapshot d 'old_received 'old_sent 'old_log);
  with old_st. _;
  unfold (DS.top_server_driver_io_history_snapshot d 'old_received 'old_sent);
  dup (MR.snapshot d.DS.top_server_driver_tcp_history
    (DS.server_driver_history 'old_received 'old_sent)) ();
  unfold (top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent);
  with channel model committed buffered_len.
    unfold (top_indexed d 'st 'certificate_chain 'credential_identity
      'received 'sent channel model committed buffered_len);
  unfold (indexed (DS.top_server_as_buffered d channel) 'st
    'certificate_chain 'credential_identity (BT.pending model) buffered_len
    model 'received committed 'sent);
  MR.recall_snapshot d.DS.top_server_driver_tcp_history #1.0R
    #(DS.server_driver_history 'received 'sent)
    #(DS.server_driver_history 'old_received 'old_sent);
  CI.lemma_io_history_preorder_extends
    (DS.server_driver_history 'old_received 'old_sent)
    (DS.server_driver_history 'received 'sent);
  fold (indexed (DS.top_server_as_buffered d channel) 'st
    'certificate_chain 'credential_identity (BT.pending model) buffered_len
    model 'received committed 'sent);
  fold (top_indexed d 'st 'certificate_chain 'credential_identity
    'received 'sent channel model committed buffered_len);
  fold (top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent);
  fold (DS.top_server_driver_io_history_snapshot d 'old_received 'old_sent);
  fold (DS.top_server_channel_snapshot d 'old_received 'old_sent 'old_log);
}
