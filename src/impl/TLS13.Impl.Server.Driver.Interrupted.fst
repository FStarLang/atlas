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

#set-options "--z3rlimit 10"

fn close (d:DS.top_server_driver)
requires top_exactly d 'st 'certificate_chain 'credential_identity 'received 'sent
ensures
  DS.top_server_driver_closed d 'st 'certificate_chain 'credential_identity **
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
  fold (DS.top_server_driver_closed d 'st 'certificate_chain 'credential_identity)
}
