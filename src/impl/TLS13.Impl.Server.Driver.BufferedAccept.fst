module TLS13.Impl.Server.Driver.BufferedAccept

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BT = Common.BufferedTCP
module BC = TLS13.Impl.Server.Driver.BufferedChannel
module BTH = TLS13.Impl.Server.Driver.BufferedTopHandshake
module BTrans = TLS13.Impl.Server.Driver.BufferedTransport
module BW = TLS13.Impl.Server.Driver.BufferedWorkflow
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT
module U16 = FStar.UInt16
module U8 = FStar.UInt8
module GR = Pulse.Lib.GhostReference
module RT = TLS13.Crypto.RandomTrace
module O = TLS13.Impl.ServerCredentials
module HT = TLS13.Impl.Server.HandshakeTrace
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module Seq = FStar.Seq

let lemma_application_control_not_failed
  (st:CS.connection_state)
  : Lemma
      (requires
        st.CS.cs_model.CS.model_control == CS.ControlApplicationData)
      (ensures ST.server_connection_control_not_failed st)
=
  match st.CS.cs_model.CS.model_control with
  | CS.ControlApplicationData -> ()
  | _ -> assert False

ghost fn close_current_result
  (#log:GR.ref RT.trace) (d:DS.top_server_driver)
  (#history:RT.trace) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes)
  (#steps:list HT.step) (#draws:RT.trace) (fuel:nat) (status:accept_status)
  requires GR.pts_to log (L.append history draws) **
    current_outcome d after 'certificate_chain identity 'received
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (exists last. execution before after identity secret fuel status last steps draws)
  ensures current_result d log history before after 'certificate_chain identity secret fuel status
{
  introduce exists* (events:list HT.step).
    exists* received suffix.
      GR.pts_to log (L.append history suffix) **
      current_outcome d after 'certificate_chain identity received
        (HT.sent before.CS.cs_wire_log.CL.raw_sent events) status **
      pure (exists result. execution before after identity secret fuel status result events suffix)
    with steps;
  fold (current_result d log history before after 'certificate_chain identity secret fuel status);
}

ghost fn close_current_result_indexed
  (#log:GR.ref RT.trace) (d:DS.top_server_driver) (read_fuel:nat)
  (#history:RT.trace) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#last:option BW.handshake_status)
  (#steps:list HT.step) (#draws:RT.trace) (fuel:nat) (status:accept_status)
  requires GR.pts_to log (L.append history draws) **
    current_outcome d after 'certificate_chain identity (HT.received B.empty steps)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (execution before after identity secret fuel status last steps draws /\
      HT.reads_from B.empty steps /\ BW.read_budget read_fuel steps)
  ensures current_result_indexed d read_fuel log history before after 'certificate_chain identity secret fuel status
{
  introduce exists* (events:list HT.step).
    exists* suffix.
      GR.pts_to log (L.append history suffix) **
      current_outcome d after 'certificate_chain identity (HT.received B.empty events)
        (HT.sent before.CS.cs_wire_log.CL.raw_sent events) status **
      pure (HT.reads_from B.empty events /\ BW.read_budget read_fuel events /\
        (exists result. execution before after identity secret fuel status result events suffix))
    with steps;
  fold (current_result_indexed d read_fuel log history before after 'certificate_chain identity secret fuel status)
}

ghost fn live_sent_empty (d:DS.top_server_driver)
  requires DS.top_server_driver_live d 'st 'certificate_chain 'identity
  ensures DS.top_server_driver_live d 'st 'certificate_chain 'identity **
    pure ('st.CS.cs_wire_log.CL.raw_sent == B.empty)
{
  unfold (DS.top_server_driver_live d 'st 'certificate_chain 'identity);
  with model. assert (BT.is_storage d.DS.top_server_driver_storage model);
  Seq.lemma_eq_elim B.empty 'st.CS.cs_wire_log.CL.raw_sent;
  fold (DS.top_server_driver_live d 'st 'certificate_chain 'identity);
}

ghost fn empty_current_result
  (#log:GR.ref RT.trace) (d:DS.top_server_driver) (read_fuel fuel:nat) (status:accept_status)
  requires GR.pts_to log 'history **
    BTrans.closed_indexed d 'st 'certificate_chain 'identity B.empty B.empty **
    pure ('st.CS.cs_wire_log.CL.raw_sent == B.empty /\
      (status == BufferedAcceptListenFailed \/ status == BufferedAcceptTransportFailed))
  ensures current_result_indexed d read_fuel log 'history 'st 'st 'certificate_chain 'identity
    (O.private_material d.DS.top_server_driver_credentials) fuel status
{
  LP.append_l_nil (Ghost.reveal 'history);
  rewrite (BTrans.closed_indexed d 'st 'certificate_chain 'identity B.empty B.empty)
    as (current_outcome d 'st 'certificate_chain 'identity B.empty
      (HT.sent 'st.CS.cs_wire_log.CL.raw_sent []) status);
  close_current_result_indexed #log d read_fuel #'history #'st #'st #'identity
    #(O.private_material d.DS.top_server_driver_credentials) #None #[] #[] fuel status;
}

fn finish_handshake
  (#log:GR.ref RT.trace) (d:DS.top_server_driver) (fuel:SZ.t) (last:BW.handshake_status)
  requires BTH.current_result_indexed d 'read_fuel B.empty log 'history 'before 'after 'certificate_chain 'identity
      (O.private_material d.DS.top_server_driver_credentials) (SZ.v fuel) last **
    pure (last == BW.HandshakeOk ==> 'after.CS.cs_model.CS.model_control == CS.ControlApplicationData)
  returns status:accept_status
  ensures current_result_indexed d 'read_fuel log 'history 'before 'after 'certificate_chain 'identity
    (O.private_material d.DS.top_server_driver_credentials) (SZ.v fuel) status
{
  unfold (BTH.current_result_indexed d 'read_fuel B.empty log 'history 'before 'after 'certificate_chain 'identity
    (O.private_material d.DS.top_server_driver_credentials) (SZ.v fuel) last);
  with steps draws. _;
  let status = handshake_status last;
  match last
  returns _:unit
  ensures GR.pts_to log (L.append 'history draws) **
    current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
    (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status
  {
    BW.HandshakeOk -> {
      Interrupted.resume_top d;
      fold (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptOk);
      rewrite (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptOk)
        as (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
          (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status);
    }
    BW.HandshakeExhausted -> {
      Interrupted.resume_top d;
      BTrans.close_transport_once_indexed d;
      fold (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptExhausted);
      rewrite (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptExhausted)
        as (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
          (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status);
    }
    BW.HandshakeTransportFailed -> {
      Interrupted.open_top_interrupted d;
      Interrupted.close_indexed d;
      unfold (DS.top_server_driver_io_history_snapshot d (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps));
      fold (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptTransportFailed);
      rewrite (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptTransportFailed)
        as (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
          (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status);
    }
    _ -> {
      rewrite (Interrupted.top_after_write (last <> BW.HandshakeTransportFailed)
        d 'after 'certificate_chain 'identity (HT.received B.empty steps) (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps))
        as (Interrupted.top_after_write true d 'after 'certificate_chain 'identity (HT.received B.empty steps)
          (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps));
      Interrupted.resume_top d;
      BTrans.close_transport_once_indexed d;
      fold (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptHandshakeFailed);
      rewrite (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) BufferedAcceptHandshakeFailed)
        as (current_outcome d 'after 'certificate_chain 'identity (HT.received B.empty steps)
          (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status);
    }
  };
  close_current_result_indexed #log d 'read_fuel #'history #'before #'after #'identity
    #(O.private_material d.DS.top_server_driver_credentials) #(Some last) #steps #draws
    (SZ.v fuel) status;
  return status;
}

ghost fn forget_current_result
  (#log:GR.ref RT.trace) (d:DS.top_server_driver) (fuel:nat) (status:accept_status)
  requires current_result d log 'history 'before 'after 'certificate_chain 'identity
    (O.private_material d.DS.top_server_driver_credentials) fuel status
  ensures (exists* draws. GR.pts_to log (L.append 'history draws)) **
    (match status with
     | BufferedAcceptOk ->
       exists* wire_received wire_sent pending app_log.
         DS.top_server_channel_inv d wire_received wire_sent pending app_log
     | _ -> exists* st. DS.top_server_driver_closed d st 'certificate_chain 'identity)
{
  unfold (current_result d log 'history 'before 'after 'certificate_chain 'identity
    (O.private_material d.DS.top_server_driver_credentials) fuel status);
  with steps received draws. _;
  match status {
    BufferedAcceptOk -> {
      unfold (current_outcome d 'after 'certificate_chain 'identity received
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status);
      lemma_application_control_not_failed 'after;
      BC.pack_connected_channel d 'after 'certificate_chain 'identity
        (Ghost.hide received) (Ghost.hide (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps));
    }
    _ -> {
      rewrite (current_outcome d 'after 'certificate_chain 'identity received
        (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps) status)
        as (BTrans.closed_indexed d 'after 'certificate_chain 'identity received
          (HT.sent 'before.CS.cs_wire_log.CL.raw_sent steps));
      BTrans.forget_history d;
      introduce exists* st. DS.top_server_driver_closed d st 'certificate_chain 'identity with 'after;
      rewrite (exists* st. DS.top_server_driver_closed d st 'certificate_chain 'identity)
        as (match status with
          | BufferedAcceptOk ->
            exists* wire_received wire_sent pending app_log.
              DS.top_server_channel_inv d wire_received wire_sent pending app_log
          | _ -> exists* st. DS.top_server_driver_closed d st 'certificate_chain 'identity);
    }
  }
}

fn run_indexed
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (source:BTrans.server_transport_source)
  (bind_host:array U8.t)
  (bind_host_len:SZ.t)
  (port:U16.t)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    BTrans.owns_server_transport_source
      source 'bind_host_bytes port **
    DS.top_server_driver_live
      d 'st0 'certificate_chain 'credential_identity **
    pts_to bind_host 'bind_host_bytes **
    pure (
      B.length 'bind_host_bytes == SZ.v bind_host_len /\
      CM.can_start_server 'st0)
  returns status:accept_status
  ensures
    BTrans.owns_server_transport_source
      source 'bind_host_bytes port **
    pts_to bind_host 'bind_host_bytes **
    (exists* st1.
      current_result_indexed d (SZ.v local_fuel) log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials) (SZ.v network_fuel) status)
{
  live_sent_empty d;
  let transport =
    BTrans.accept_transport_once_from
      source d bind_host bind_host_len port;
  match transport {
    DS.ServerDriverListenFailed -> {
      BTrans.close_live_without_transport_indexed d;
      empty_current_result #log d (SZ.v local_fuel) (SZ.v network_fuel) BufferedAcceptListenFailed;
      BufferedAcceptListenFailed
    }
    DS.ServerDriverAcceptFailed -> {
      BTrans.close_live_without_transport_indexed d;
      empty_current_result #log d (SZ.v local_fuel) (SZ.v network_fuel) BufferedAcceptTransportFailed;
      BufferedAcceptTransportFailed
    }
    DS.ServerDriverTransportOk -> {
      let handshake =
        BTH.run_connected_indexed #log d local_fuel network_fuel;
      finish_handshake #log d network_fuel handshake
    }
  }
}

fn run_traced
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (source:BTrans.server_transport_source)
  (bind_host:array U8.t) (bind_host_len:SZ.t) (port:U16.t)
  (local_fuel network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    DS.top_server_driver_live d 'st0 'certificate_chain 'credential_identity **
    pts_to bind_host 'bind_host_bytes **
    pure (B.length 'bind_host_bytes == SZ.v bind_host_len /\ CM.can_start_server 'st0)
  returns status:accept_status
  ensures
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    pts_to bind_host 'bind_host_bytes **
    (exists* st1.
      current_result d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials) (SZ.v network_fuel) status)
{
  let status = run_indexed #log d source bind_host bind_host_len port local_fuel network_fuel;
  with st1. _;
  unfold (current_result_indexed d (SZ.v local_fuel) log 'history 'st0 st1 'certificate_chain 'credential_identity
    (O.private_material d.DS.top_server_driver_credentials) (SZ.v network_fuel) status);
  with steps draws. _;
  close_current_result #log d #'history #'st0 #st1 #'credential_identity
    #(O.private_material d.DS.top_server_driver_credentials) #steps #draws
    (SZ.v network_fuel) status;
  status
}

fn run
  (d:DS.top_server_driver) (source:BTrans.server_transport_source)
  (bind_host:array U8.t) (bind_host_len:SZ.t) (port:U16.t)
  (local_fuel network_fuel:SZ.t)
  requires
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    DS.top_server_driver_live d 'st0 'certificate_chain 'credential_identity **
    pts_to bind_host 'bind_host_bytes **
    pure (B.length 'bind_host_bytes == SZ.v bind_host_len /\ CM.can_start_server 'st0)
  returns status:accept_status
  ensures
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    pts_to bind_host 'bind_host_bytes **
    (match status with
     | BufferedAcceptOk ->
       exists* wire_received wire_sent pending app_log.
         DS.top_server_channel_inv d wire_received wire_sent pending app_log
     | _ ->
       exists* st1. DS.top_server_driver_closed d st1 'certificate_chain 'credential_identity)
{
  let log = GR.alloc #RT.trace [];
  let status = run_traced #log d source bind_host bind_host_len port local_fuel network_fuel;
  forget_current_result #log d (SZ.v network_fuel) status;
  GR.free log;
  return status;
}
