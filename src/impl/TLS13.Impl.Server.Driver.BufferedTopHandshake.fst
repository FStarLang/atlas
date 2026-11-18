module TLS13.Impl.Server.Driver.BufferedTopHandshake

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module BW = TLS13.Impl.Server.Driver.BufferedWorkflow
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module Box = Pulse.Lib.Box
module Seq = FStar.Seq
module SZ = FStar.SizeT
module V = Pulse.Lib.Vec
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module O = TLS13.Impl.ServerCredentials
module HTO = TLS13.Impl.Server.HandshakeTrace.Output
module HT = TLS13.Impl.Server.HandshakeTrace
module HC = TLS13.Impl.Server.HandshakeTrace.Current
module CL = TLS13.ConnectionLog
module SigTrace = TLS13.Impl.Server.SignatureTrace
module List = FStar.List.Tot

ghost fn close_current_result
  (#log:GR.ref RT.trace) (d:DS.top_server_driver)
  (#history:RT.trace) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#steps:list HT.step) (#draws:RT.trace)
  (fuel:nat) (status:BW.handshake_status)
  requires GR.pts_to log (List.append history draws) **
    Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
      d after 'certificate_chain identity 'received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (HTO.execution before after identity secret (2 * fuel)
      (status = BW.HandshakeTransportFailed) (status = BW.HandshakeOk) draws steps /\
      BW.bounded_draws fuel status draws /\ BW.selection_source before after draws /\
      SigTrace.source identity secret before after draws /\ BW.replay_status fuel after steps == Some status)
  ensures current_result d log history before after 'certificate_chain identity secret fuel status
{
  introduce exists* (events:list HT.step).
    exists* received suffix.
      GR.pts_to log (List.append history suffix) **
      Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
        d after 'certificate_chain identity received (HT.sent before.CS.cs_wire_log.CL.raw_sent events) **
      pure (HTO.execution before after identity secret (2 * fuel)
        (status = BW.HandshakeTransportFailed) (status = BW.HandshakeOk) suffix events /\
        BW.bounded_draws fuel status suffix /\ BW.selection_source before after suffix /\
        SigTrace.source identity secret before after suffix /\ BW.replay_status fuel after events == Some status)
    with steps;
  fold (current_result d log history before after 'certificate_chain identity secret fuel status);
}

ghost fn close_current_result_indexed
  (#log:GR.ref RT.trace) (d:DS.top_server_driver) (read_fuel:nat) (#initial_received:B.bytes)
  (#history:RT.trace) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#steps:list HT.step) (#draws:RT.trace)
  (fuel:nat) (status:BW.handshake_status)
  requires GR.pts_to log (List.append history draws) **
    Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
      d after 'certificate_chain identity (HT.received initial_received steps)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (HTO.execution before after identity secret (2 * fuel)
      (status = BW.HandshakeTransportFailed) (status = BW.HandshakeOk) draws steps /\
      HT.reads_from initial_received steps /\ BW.read_budget read_fuel steps /\
      BW.bounded_draws fuel status draws /\ BW.selection_source before after draws /\
      SigTrace.source identity secret before after draws /\ BW.replay_status fuel after steps == Some status /\
      BW.startup_shape fuel steps)
  ensures current_result_indexed d read_fuel initial_received log history before after 'certificate_chain identity secret fuel status
{
  introduce exists* (events:list HT.step).
    exists* suffix.
      GR.pts_to log (List.append history suffix) **
      Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
        d after 'certificate_chain identity (HT.received initial_received events)
        (HT.sent before.CS.cs_wire_log.CL.raw_sent events) **
      pure (HTO.execution before after identity secret (2 * fuel)
        (status = BW.HandshakeTransportFailed) (status = BW.HandshakeOk) suffix events /\
        HT.reads_from initial_received events /\ BW.read_budget read_fuel events /\
        BW.bounded_draws fuel status suffix /\ BW.selection_source before after suffix /\
        SigTrace.source identity secret before after suffix /\ BW.replay_status fuel after events == Some status /\
        BW.startup_shape fuel events)
    with steps;
  fold (current_result_indexed d read_fuel initial_received log history before after 'certificate_chain identity secret fuel status)
}

ghost fn forget_current_result
  (#log:GR.ref RT.trace) (d:DS.top_server_driver) (fuel:nat) (status:BW.handshake_status)
  requires current_result d log 'history 'before 'after 'certificate_chain 'identity 'secret fuel status
  ensures exists* received sent draws.
    GR.pts_to log (List.append 'history draws) **
    Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
      d 'after 'certificate_chain 'identity received sent
{
  unfold (current_result d log 'history 'before 'after 'certificate_chain 'identity 'secret fuel status);
  with steps received draws. _;
}

fn run_connected_indexed
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.top_server_driver_connected
      d
      'st0
      'certificate_chain
      'credential_identity
      'received0
      'sent0 **
    pure (CM.can_start_server 'st0)
  returns status:BW.handshake_status
  ensures
    exists* st1.
      current_result_indexed d (SZ.v local_fuel) 'received0 log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials)
        (SZ.v network_fuel) status **
      pure (
        status == BW.HandshakeOk ==>
        st1.CS.cs_model.CS.model_control == CS.ControlApplicationData)
{
  unfold (DS.top_server_driver_connected
    d
    'st0
    'certificate_chain
    'credential_identity
    (Ghost.reveal 'received0)
    (Ghost.reveal 'sent0));
  with channel model committed buffered_len.
    assert (DS.top_server_driver_connected_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      (Ghost.reveal 'received0)
      (Ghost.reveal 'sent0)
      channel
      model
      committed
      buffered_len);
  unfold (DS.top_server_driver_connected_indexed
    d
    'st0
    'certificate_chain
    'credential_identity
    (Ghost.reveal 'received0)
    (Ghost.reveal 'sent0)
    channel
    model
    committed
    buffered_len);
  let current_channel = Box.(!d.top_server_driver_channel);
  assert (pure (current_channel == Some channel));
  let concrete_channel = Some?.v current_channel;
  assert (pure (concrete_channel == channel));
  rewrite
    (DS.buffered_driver_indexed
      (DS.top_server_as_buffered d channel)
      'st0
      'certificate_chain
      'credential_identity
      (BT.pending model)
      buffered_len
      model
      (Ghost.reveal 'received0)
      committed
      (Ghost.reveal 'sent0))
    as
    (DS.buffered_driver_indexed
      (DS.top_server_as_buffered d concrete_channel)
      'st0
      'certificate_chain
      'credential_identity
      (BT.pending model)
      buffered_len
      model
      (Ghost.reveal 'received0)
      committed
      (Ghost.reveal 'sent0));
  unfold (DS.buffered_driver_indexed
    (DS.top_server_as_buffered d concrete_channel)
    'st0
    'certificate_chain
    'credential_identity
    (BT.pending model)
    buffered_len
    model
    (Ghost.reveal 'received0)
    committed
    (Ghost.reveal 'sent0));
  let concrete_buffered_len =
    BT.pending_length concrete_channel;
  assert (pure (SZ.v concrete_buffered_len == SZ.v buffered_len));
  fold (DS.buffered_driver_indexed
    (DS.top_server_as_buffered d concrete_channel)
    'st0
    'certificate_chain
    'credential_identity
    (BT.pending model)
    concrete_buffered_len
    model
    (Ghost.reveal 'received0)
    committed
    (Ghost.reveal 'sent0));
  unfold (DS.top_server_driver_buffers d);
  with empty_payload material network_out app_out.
    assert (
      V.pts_to d.top_server_driver_empty_payload #1.0R empty_payload **
      V.pts_to d.top_server_driver_material_payload #1.0R material **
      V.pts_to d.top_server_driver_network_out #1.0R network_out **
      V.pts_to d.top_server_driver_app_out #1.0R app_out);
  V.to_array_pts_to d.top_server_driver_empty_payload;
  V.to_array_pts_to d.top_server_driver_material_payload;
  V.to_array_pts_to d.top_server_driver_network_out;
  V.to_array_pts_to d.top_server_driver_app_out;
  fold (BN.received_indexed
    (DS.top_server_as_buffered d concrete_channel)
    'st0
    'certificate_chain
    'credential_identity
    (BT.pending model)
    concrete_buffered_len 'received0);
  let result =
    BW.run_indexed
      #log
      (DS.top_server_as_buffered d concrete_channel)
      (V.vec_to_array d.top_server_driver_empty_payload)
      (V.vec_to_array d.top_server_driver_material_payload)
      (V.vec_to_array d.top_server_driver_network_out)
      DS.driver_network_out_capacity
      (V.vec_to_array d.top_server_driver_app_out)
      DS.driver_app_out_capacity
      concrete_buffered_len
      local_fuel
      network_fuel;
  with st1 buffered_after material_after network_out_after app_out_after.
    assert (
      BW.current_handshake_indexed_where (DS.top_server_as_buffered d concrete_channel) (SZ.v local_fuel) 'received0 log 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials) 'history
        (SZ.v network_fuel) result.BW.handshake_status 'st0 st1
        'certificate_chain buffered_after result.BW.handshake_pending_len (BW.startup_shape (SZ.v network_fuel)) **
      pts_to
        (V.vec_to_array d.top_server_driver_empty_payload)
        empty_payload **
      pts_to
        (V.vec_to_array d.top_server_driver_material_payload)
        material_after **
      pts_to
        (V.vec_to_array d.top_server_driver_network_out)
        network_out_after **
      pts_to
        (V.vec_to_array d.top_server_driver_app_out)
        app_out_after);
  unfold (BW.current_handshake_indexed_where (DS.top_server_as_buffered d concrete_channel) (SZ.v local_fuel) 'received0 log 'credential_identity
    (O.private_material d.DS.top_server_driver_credentials) 'history
    (SZ.v network_fuel) result.BW.handshake_status 'st0 st1
    'certificate_chain buffered_after result.BW.handshake_pending_len (BW.startup_shape (SZ.v network_fuel)));
  with draws steps. _;
  unfold (HC.journal (DS.top_server_as_buffered d concrete_channel) 'received0 'st0 st1
    'certificate_chain 'credential_identity (O.private_material d.DS.top_server_driver_credentials)
    buffered_after result.BW.handshake_pending_len (2 * SZ.v network_fuel)
    (result.BW.handshake_status = BW.HandshakeTransportFailed)
    (result.BW.handshake_status = BW.HandshakeOk) draws steps);
  with model1 committed1. _;
  V.to_vec_pts_to d.top_server_driver_empty_payload;
  V.to_vec_pts_to d.top_server_driver_material_payload;
  V.to_vec_pts_to d.top_server_driver_network_out;
  V.to_vec_pts_to d.top_server_driver_app_out;
  fold (DS.top_server_driver_buffers d);
  let complete = result.BW.handshake_status <> BW.HandshakeTransportFailed;
  if not complete {
    rewrite (Interrupted.settled_indexed (not (result.BW.handshake_status = BW.HandshakeTransportFailed))
      (DS.top_server_as_buffered d concrete_channel) st1 'certificate_chain 'credential_identity
      buffered_after result.BW.handshake_pending_len model1 (HT.received 'received0 steps) committed1
      (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
      as (Interrupted.settled_indexed false (DS.top_server_as_buffered d concrete_channel)
        st1 'certificate_chain 'credential_identity buffered_after result.BW.handshake_pending_len
        model1 (HT.received 'received0 steps) committed1
        (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
    Interrupted.package_top_indexed d concrete_channel;
    rewrite (Interrupted.top_after_write false
      d st1 'certificate_chain 'credential_identity (HT.received 'received0 steps)
      (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
      as (Interrupted.top_after_write (result.BW.handshake_status <> BW.HandshakeTransportFailed)
        d st1 'certificate_chain 'credential_identity (HT.received 'received0 steps)
        (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
    close_current_result_indexed #log d (SZ.v local_fuel) #'received0 #'history #'st0 #st1 #'credential_identity
      #(O.private_material d.DS.top_server_driver_credentials) #steps #draws
      (SZ.v network_fuel) result.BW.handshake_status;
    return result.BW.handshake_status;
  };
  HT.sent_complete 'credential_identity (O.private_material d.DS.top_server_driver_credentials) 'st0 st1 steps;
  rewrite (Interrupted.settled_indexed (not (result.BW.handshake_status = BW.HandshakeTransportFailed))
    (DS.top_server_as_buffered d concrete_channel) st1 'certificate_chain 'credential_identity
    buffered_after result.BW.handshake_pending_len model1 (HT.received 'received0 steps) committed1
    (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
    as (Interrupted.settled_indexed true
      (DS.top_server_as_buffered d concrete_channel) st1 'certificate_chain 'credential_identity
      buffered_after result.BW.handshake_pending_len model1 (HT.received 'received0 steps) committed1
      (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
  unfold (Interrupted.settled_indexed true
    (DS.top_server_as_buffered d concrete_channel) st1 'certificate_chain 'credential_identity
    buffered_after result.BW.handshake_pending_len model1 (HT.received 'received0 steps) committed1
    (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
  unfold (DS.buffered_driver_indexed
    (DS.top_server_as_buffered d concrete_channel)
    st1
    'certificate_chain
    'credential_identity
    buffered_after
    result.BW.handshake_pending_len
    model1
    (HT.received 'received0 steps)
    committed1
    (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
  assert (pure (Seq.equal (BT.pending model1) buffered_after));
  Seq.lemma_eq_elim (BT.pending model1) buffered_after;
  fold (DS.buffered_driver_indexed
    (DS.top_server_as_buffered d concrete_channel)
    st1
    'certificate_chain
    'credential_identity
    (BT.pending model1)
    result.BW.handshake_pending_len
    model1
    (HT.received 'received0 steps)
    committed1
    (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
  fold (DS.top_server_driver_connected_indexed
    d
    st1
    'certificate_chain
    'credential_identity
    (HT.received 'received0 steps)
    (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps)
    concrete_channel
    model1
    committed1
    result.BW.handshake_pending_len);
  fold (DS.top_server_driver_connected
    d
    st1
    'certificate_chain
    'credential_identity
    (HT.received 'received0 steps)
    (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
  Interrupted.keep_top_live d (result.BW.handshake_status <> BW.HandshakeTransportFailed);
  close_current_result_indexed #log d (SZ.v local_fuel) #'received0 #'history #'st0 #st1 #'credential_identity
    #(O.private_material d.DS.top_server_driver_credentials) #steps #draws
    (SZ.v network_fuel) result.BW.handshake_status;
  result.BW.handshake_status
}

fn run_connected_traced
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.top_server_driver_connected
      d 'st0 'certificate_chain 'credential_identity 'received0 'sent0 **
    pure (CM.can_start_server 'st0)
  returns status:BW.handshake_status
  ensures
    exists* st1.
      current_result d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials)
        (SZ.v network_fuel) status **
      pure (status == BW.HandshakeOk ==> st1.CS.cs_model.CS.model_control == CS.ControlApplicationData)
{
  let status = run_connected_indexed #log d local_fuel network_fuel;
  with st1. _;
  unfold (current_result_indexed d (SZ.v local_fuel) 'received0 log 'history 'st0 st1 'certificate_chain 'credential_identity
    (O.private_material d.DS.top_server_driver_credentials) (SZ.v network_fuel) status);
  with steps draws. _;
  close_current_result #log d #'history #'st0 #st1 #'credential_identity
    #(O.private_material d.DS.top_server_driver_credentials) #steps #draws (SZ.v network_fuel) status;
  status
}

fn run_connected
  (d:DS.top_server_driver)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    DS.top_server_driver_connected
      d 'st0 'certificate_chain 'credential_identity 'received0 'sent0 **
    pure (CM.can_start_server 'st0)
  returns status:BW.handshake_status
  ensures
    exists* st1 received1 sent1.
      Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
        d st1 'certificate_chain 'credential_identity received1 sent1 **
      pure (
        status == BW.HandshakeOk ==>
        st1.CS.cs_model.CS.model_control == CS.ControlApplicationData)
{
  let log = GR.alloc #RT.trace [];
  let status = run_connected_traced #log d local_fuel network_fuel;
  forget_current_result #log d (SZ.v network_fuel) status;
  with st1 received1 sent1.
    assert (Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
      d st1 'certificate_chain 'credential_identity received1 sent1);
  with draws. assert (GR.pts_to log (FStar.List.Tot.append [] draws));
  GR.free log;
  status
}
