module TLS13.Impl.Client.Driver.Interrupted

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module Box = Pulse.Lib.Box
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module Cleanup = TLS13.Impl.Client.Driver.Cleanup
module DS = TLS13.Impl.Client.Driver.State
module H = Common.TCP.History
module MR = Pulse.Lib.MonotonicGhostRef

#set-options "--z3rlimit 10"

fn close (d:DS.client_driver)
requires top_exactly d 'st 'received 'sent
ensures
  DS.client_driver_closed d 'st **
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
  Cleanup.free_disconnected_client_driver d
}
