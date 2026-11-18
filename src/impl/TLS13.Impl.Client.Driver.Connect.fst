module TLS13.Impl.Client.Driver.Connect

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module A = Pulse.Lib.Array
module BT = Common.BufferedTCP
module C = TLS13.Impl.Client
module CP = TLS13.Impl.Client.CanonicalProtocol
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CL = TLS13.ConnectionLog
module CQ = TLS13.Impl.ConnectionState.Queries
module CR = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module CSL = TLS13.ConnectionState.Lemmas
module CT = TLS13.Impl.Client.Types
module CTypes = TLS13.Impl.CanonicalTypes
module EC = TLS13.Spec.Endpoint.Client
module ID = FStar.IndefiniteDescription
module IO = Common.TCP
module L = TLS13.Impl.Messages
module M = TLS13.Messages
module MR = Pulse.Lib.MonotonicGhostRef
module Sem = TLS13.Wire.Semantics
module Box = Pulse.Lib.Box
module R = Pulse.Lib.Reference
module Seq = FStar.Seq
module SeqP = FStar.Seq.Properties
module SM = TLS13.Spec.StateMachine.ClientTrace
module SZ = FStar.SizeT
module U16 = FStar.UInt16
module U8 = FStar.UInt8
module V = Pulse.Lib.Vec
module DS = TLS13.Impl.Client.Driver.State
module DC = TLS13.Impl.Client.Driver.Core
module DCleanup = TLS13.Impl.Client.Driver.Cleanup
module Interrupted = TLS13.Impl.Client.Driver.Interrupted
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module HTO = TLS13.Impl.Client.HandshakeTrace.Output
module HT = TLS13.Impl.Client.HandshakeTrace
module HC = TLS13.Impl.Client.HandshakeTrace.Current
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module CI = Common.ChannelImplementation
module RTrace = TLS13.Impl.Client.RandomTrace
module STrace = TLS13.Impl.Client.StartTrace
open TLS13.Impl.Client.Driver.State
open TLS13.Impl.Client.Driver.Core
open TLS13.Impl.Client.Driver.Cleanup

let lemma_application_data_control_not_failed
  (st:CS.connection_state)
  : Lemma
      (requires
        st.CS.cs_model.CS.model_control == CS.ControlApplicationData)
      (ensures CT.connection_control_not_failed st)
=
  match st.CS.cs_model.CS.model_control with
  | CS.ControlApplicationData -> ()
  | _ -> assert False

ghost fn close_current_result
  (d:client_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (#steps:list HT.step) (#received:B.bytes)
  (fuel:nat) (last:option driver_workflow_status) (status:driver_workflow_status)
  (transport all_continuing:bool)
  requires current_outcome d before after received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (received == HT.received B.empty steps /\ HT.reads_from B.empty steps /\
      HTO.execution before after history final_history (2 * fuel) transport all_continuing steps /\
      (transport ==> status == DriverWorkflowStepFailed) /\
      (status == DriverWorkflowOk ==> all_continuing) /\
      completion before after history final_history fuel status last steps)
  ensures current_result_indexed d before after history final_history fuel status
{
  rewrite (current_outcome d before after received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status)
    as (current_outcome d before after (HT.received B.empty steps)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status);
  FStar.Classical.exists_intro
    (fun terminal -> completion before after history final_history fuel status terminal steps) last;
  introduce exists* (events:list HT.step).
    current_outcome d before after (HT.received B.empty events)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent events) status **
    pure (HTO.execution before after history final_history (2 * fuel)
      (not (HT.complete events)) (status = DriverWorkflowOk) events /\
      HT.reads_from B.empty events /\
      (not (HT.complete events) ==> status == DriverWorkflowStepFailed) /\
      (exists terminal. completion before after history final_history fuel status terminal events))
    with steps;
  fold (current_result_indexed d before after history final_history fuel status);
}

ghost fn close_current_failure
  (d:client_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#steps:list HT.step)
  (#received:B.bytes) (#sent:B.bytes)
  (fuel:nat) (last:option driver_workflow_status)
  (status:driver_workflow_status) (transport all_continuing:bool)
  requires DCleanup.closed_indexed d after (wire_history received sent) **
    pure (received == HT.received B.empty steps /\ HT.reads_from B.empty steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps /\
      HTO.execution before after history final_history (2 * fuel) transport all_continuing steps /\
      status <> DriverWorkflowOk /\ (transport ==> status == DriverWorkflowStepFailed) /\
      completion before after history final_history fuel status last steps)
  ensures current_result_indexed d before after history final_history fuel status
{
  rewrite (DCleanup.closed_indexed d after (wire_history received sent))
    as (current_outcome d before after received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status);
  close_current_result d #before #after #history #final_history #steps #received
    fuel last status transport all_continuing;
}

ghost fn close_current_success
  (d:client_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#steps:list HT.step)
  (#received:B.bytes) (#sent:B.bytes) (fuel:nat)
  requires client_driver_connected d after received sent **
    pure (received == HT.received B.empty steps /\ HT.reads_from B.empty steps /\
      HTO.execution before after history final_history (2 * fuel) false true steps /\
      HT.output_capacity (SZ.v driver_network_out_capacity) steps /\
      HT.certificate_checks (SZ.v driver_public_key_payload_capacity) steps /\
      Workflow.replay_status fuel after steps == Some DriverWorkflowOk /\
      client_driver_application_ready after /\
      after.CS.cs_model.CS.model_config == before.CS.cs_model.CS.model_config /\
      client_driver_sent_log_exact after sent /\
      client_driver_received_log_accounted after received /\
      client_driver_received_log_exact_prefix after received /\
      client_driver_received_no_read_ahead after received)
  ensures current_result_indexed d before after history final_history fuel DriverWorkflowOk
{
  HT.sent_complete before after history final_history steps;
  Seq.lemma_eq_elim sent after.CS.cs_wire_log.CL.raw_sent;
  rewrite (client_driver_connected d after received sent)
    as (client_driver_connected d after received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps));
  fold (current_outcome d before after received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) DriverWorkflowOk);
  close_current_result d #before #after #history #final_history #steps #received
    fuel (Some DriverWorkflowOk) DriverWorkflowOk false true;
}

ghost fn empty_current_result
  (d:client_driver) (#st:CS.connection_state) (#history:RT.trace)
  (fuel:nat)
  requires DCleanup.closed_indexed d st (wire_history B.empty B.empty) **
    pure (Seq.equal st.CS.cs_wire_log.CL.raw_sent B.empty)
  ensures current_result_indexed d st st history history fuel DriverWorkflowStepFailed
{
  Seq.lemma_eq_elim st.CS.cs_wire_log.CL.raw_sent B.empty;
  close_current_failure d #st #st #history #history #[] #B.empty #B.empty
    fuel None DriverWorkflowStepFailed false false;
}

ghost fn pending_length (d:buffered_driver) (#st:CS.connection_state)
  requires buffered_driver_indexed d st 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (CT.connection_control_not_failed st)
  ensures buffered_driver_indexed d st 'buffered 'buffered_len 'model 'received 'committed 'sent **
    pure (B.length 'received == B.length st.CS.cs_wire_log.CL.raw_received + SZ.v 'buffered_len)
{
  unfold (buffered_driver_indexed d st 'buffered 'buffered_len 'model 'received 'committed 'sent);
  Seq.lemma_eq_elim (B.append 'committed 'buffered) 'received;
  Seq.lemma_eq_elim st.CS.cs_wire_log.CL.raw_received 'committed;
  fold (buffered_driver_indexed d st 'buffered 'buffered_len 'model 'received 'committed 'sent)
}

ghost fn forget_input_indices
  (d:client_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (fuel:nat) (status:driver_workflow_status)
  requires current_result_indexed d before after history final_history fuel status
  ensures current_result d before after history final_history fuel status
{
  unfold (current_result_indexed d before after history final_history fuel status);
  with steps. _;
  fold (current_result d before after history final_history fuel status);
}

ghost fn forget_current_result
  (d:client_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (fuel:nat) (status:driver_workflow_status)
  requires current_result d before after history final_history fuel status
  ensures
    (match status with
     | DriverWorkflowOk ->
       exists* received sent.
         client_driver_connected d after received sent **
         pure (client_driver_application_ready after /\
           after.CS.cs_model.CS.model_config == before.CS.cs_model.CS.model_config /\
           client_driver_sent_log_exact after sent /\
           client_driver_received_log_accounted after received /\
           client_driver_received_log_exact_prefix after received /\
           client_driver_received_no_read_ahead after received)
     | _ -> client_driver_closed d after)
{
  unfold (current_result d before after history final_history fuel status);
  with steps received. _;
  match status {
    DriverWorkflowOk -> {
      unfold (current_outcome d before after received
        (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) DriverWorkflowOk);
    }
    _ -> {
      rewrite (current_outcome d before after received
        (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status)
        as (DCleanup.closed_indexed d after
          (wire_history received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps)));
      DCleanup.forget_history d;
      rewrite (client_driver_closed d after)
        as (match status with
          | DriverWorkflowOk ->
            exists* received sent.
              client_driver_connected d after received sent **
              pure (client_driver_application_ready after /\
                after.CS.cs_model.CS.model_config == before.CS.cs_model.CS.model_config /\
                client_driver_sent_log_exact after sent /\
                client_driver_received_log_accounted after received /\
                client_driver_received_log_exact_prefix after received /\
                client_driver_received_no_read_ahead after received)
          | _ -> client_driver_closed d after);
    }
  }
}

fn run_indexed
  (#log:GR.ref RT.trace)
  (d:client_driver)
  (connect_host:array U8.t)
  (connect_host_len:SZ.t)
  (port:U16.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires client_driver_live d 'st0 **
           GR.pts_to log 'history **
           pts_to connect_host 'connect_host_bytes **
           pure (B.length 'connect_host_bytes == SZ.v connect_host_len)
  returns status:driver_workflow_status
  ensures exists* st1 final_history.
          GR.pts_to log final_history **
          current_result_indexed d 'st0 st1 'history final_history (SZ.v fuel) status **
          pure (RTrace.bounded_trace (SZ.v fuel)
            (status = DriverWorkflowStepFailed) 'history final_history) **
          pure (STrace.traced 'st0 st1 'history final_history) **
          pts_to connect_host 'connect_host_bytes
{
         assert (pure (2 * SZ.v fuel >= 0));
         RTrace.empty (SZ.v fuel) true 'history;
         STrace.unchanged 'st0 'st0 'history;
         unfold (client_driver_live d 'st0);
         with storage_model.
           assert (
             C.connection_exactly d.client_driver_client 'st0 **
             client_driver_canonical_progress d 'st0 **
             Box.pts_to d.client_driver_channel no_channel **
             MR.pts_to d.client_driver_tcp_history #1.0R
               (wire_history B.empty B.empty) **
             client_driver_buffers d **
             BT.is_storage d.client_driver_storage storage_model);
         let ch_opt = IO.connect_tcp connect_host connect_host_len port;
         match ch_opt {
           None -> {
             free_disconnected_client_driver_indexed d;
             empty_current_result d #'st0 #'history (SZ.v fuel);
             DriverWorkflowStepFailed
           }
           Some ch -> {
             assert (IO.is_channel ch (Seq.create 0 0uy) (Seq.create 0 0uy));
             Seq.lemma_eq_intro (Seq.create 0 0uy) B.empty;
             Seq.lemma_eq_elim (Seq.create 0 0uy) B.empty;
             rewrite
               (IO.is_channel ch (Seq.create 0 0uy) (Seq.create 0 0uy))
               as
               (IO.is_channel ch B.empty B.empty);
             let buffered = BT.attach d.client_driver_storage ch;
             let core = {
               driver_client = d.client_driver_client;
               driver_channel = buffered;
               driver_storage = d.client_driver_storage;
               driver_tcp_history = d.client_driver_tcp_history;
               driver_progress = d.client_driver_progress;
               driver_initial = d.client_driver_initial;
             };
             let td = {
               top_driver_core = core;
             };
             unfold (client_driver_canonical_progress d 'st0);
             rewrite
               (MR.pts_to d.client_driver_progress #1.0R 'st0)
               as
               (MR.pts_to core.driver_progress #1.0R 'st0);
             rewrite
               (MR.snapshot d.client_driver_progress
                 (Ghost.reveal d.client_driver_initial))
               as
               (MR.snapshot core.driver_progress
                 (Ghost.reveal core.driver_initial));
             fold (buffered_driver_canonical_progress
               (driver_as_buffered core)
               'st0);
             rewrite
               (C.connection_exactly d.client_driver_client 'st0)
               as
               (C.connection_exactly
                 (driver_as_buffered core).buffered_driver_client
                 'st0);
             rewrite
               (BT.is_buffered
                 buffered storage_model B.empty B.empty B.empty)
               as
               (BT.is_buffered
                 (driver_as_buffered core).buffered_driver_channel
                 storage_model B.empty B.empty B.empty);
             rewrite
               (MR.pts_to d.client_driver_tcp_history #1.0R
                 (wire_history B.empty B.empty))
               as
               (MR.pts_to
                 (driver_as_buffered core).buffered_driver_tcp_history
                 #1.0R
                 (wire_history B.empty B.empty));
             assert (pure (client_driver_wire_logs_match_witness
               'st0 B.empty B.empty B.empty B.empty 0sz));
             fold (buffered_driver_indexed
               (driver_as_buffered core)
               'st0
               B.empty
               0sz
               storage_model
               B.empty
               B.empty
               B.empty);
             rewrite (buffered_driver_indexed (driver_as_buffered core)
               'st0 B.empty 0sz storage_model B.empty B.empty B.empty)
               as (buffered_driver_indexed (top_driver_as_buffered td).top_buffered_driver_core
                 'st0 B.empty 0sz storage_model B.empty B.empty B.empty);
             fold (BN.received_indexed (top_driver_as_buffered td) 'st0 B.empty 0sz B.empty);
             unfold (client_driver_buffers d);
             with empty_payload network_out auth_leaf_der auth_payload auth_cv_input auth_signature app_out local_app_out.
               assert (
                 V.pts_to d.client_driver_empty_payload #1.0R empty_payload **
                 V.pts_to d.client_driver_network_out #1.0R network_out **
                 V.pts_to d.client_driver_auth_leaf_der #1.0R auth_leaf_der **
                 V.pts_to d.client_driver_auth_payload #1.0R auth_payload **
                 V.pts_to d.client_driver_auth_cv_input #1.0R auth_cv_input **
                 V.pts_to d.client_driver_auth_signature #1.0R auth_signature **
                 V.pts_to d.client_driver_app_out #1.0R app_out **
                 V.pts_to d.client_driver_local_app_out #1.0R local_app_out);
             V.to_array_pts_to d.client_driver_empty_payload;
             V.to_array_pts_to d.client_driver_network_out;
             V.to_array_pts_to d.client_driver_auth_leaf_der;
             V.to_array_pts_to d.client_driver_auth_payload;
             V.to_array_pts_to d.client_driver_auth_cv_input;
             V.to_array_pts_to d.client_driver_auth_signature;
             V.to_array_pts_to d.client_driver_app_out;
             let result =
               driver_handshake_indexed
                 #log
                 td
                 (V.vec_to_array d.client_driver_empty_payload)
                 0sz
                 (V.vec_to_array d.client_driver_network_out)
                 driver_network_out_capacity
                 (V.vec_to_array d.client_driver_auth_leaf_der)
                 driver_auth_leaf_der_capacity
                 (V.vec_to_array d.client_driver_auth_payload)
                 (V.vec_to_array d.client_driver_auth_cv_input)
                 driver_certificate_verify_input_capacity
                 (V.vec_to_array d.client_driver_auth_signature)
                 driver_signature_capacity
                 driver_public_key_payload_capacity
                 driver_server_finished_payload_len
                 (V.vec_to_array d.client_driver_app_out)
                 driver_app_out_capacity
                 local_fuel
                 fuel;
             with final_history. assert (GR.pts_to log final_history);
             RTrace.weaken (SZ.v fuel) (SZ.v fuel)
               (result.driver_workflow_status = DriverWorkflowStepFailed)
               true 'history final_history;
             with st1 buffered_after network_out_bytes auth_leaf_der_bytes auth_payload_bytes auth_cv_input_bytes auth_signature_bytes app_out_bytes.
               assert (
                 Workflow.current td B.empty 'st0 st1 'history final_history buffered_after result.driver_workflow_rx_len
                   (SZ.v fuel) (SZ.v driver_network_out_capacity) (SZ.v driver_public_key_payload_capacity)
                   (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
                   result.driver_workflow_status **
                 pts_to
                   (V.vec_to_array d.client_driver_empty_payload)
                   empty_payload **
                 pts_to
                   (V.vec_to_array d.client_driver_network_out)
                   network_out_bytes **
                 pts_to
                   (V.vec_to_array d.client_driver_auth_leaf_der)
                   auth_leaf_der_bytes **
                 pts_to
                   (V.vec_to_array d.client_driver_auth_payload)
                   auth_payload_bytes **
                 pts_to
                   (V.vec_to_array d.client_driver_auth_cv_input)
                   auth_cv_input_bytes **
                 pts_to
                   (V.vec_to_array d.client_driver_auth_signature)
                   auth_signature_bytes **
                 pts_to
                   (V.vec_to_array d.client_driver_app_out)
                   app_out_bytes);
             unfold (Workflow.current td B.empty 'st0 st1 'history final_history buffered_after result.driver_workflow_rx_len
               (SZ.v fuel) (SZ.v driver_network_out_capacity) (SZ.v driver_public_key_payload_capacity)
               (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
               result.driver_workflow_status);
             with steps. _;
             unfold (HC.io_journal td B.empty 'st0 st1 'history final_history buffered_after result.driver_workflow_rx_len
               (2 * SZ.v fuel) (not (ready_write_complete result.driver_workflow_local.driver_drain_last))
               (result.driver_workflow_status = DriverWorkflowOk) steps);
             with model committed. _;
             V.to_vec_pts_to d.client_driver_empty_payload;
             V.to_vec_pts_to d.client_driver_network_out;
             V.to_vec_pts_to d.client_driver_auth_leaf_der;
             V.to_vec_pts_to d.client_driver_auth_payload;
             V.to_vec_pts_to d.client_driver_auth_cv_input;
             V.to_vec_pts_to d.client_driver_auth_signature;
             V.to_vec_pts_to d.client_driver_app_out;
             fold (client_driver_buffers d);
             let complete = ready_write_complete result.driver_workflow_local.driver_drain_last;
             if not complete {
               rewrite (Interrupted.settled_indexed (not (not (ready_write_complete result.driver_workflow_local.driver_drain_last)))
                 (driver_as_buffered td.top_driver_core) st1 buffered_after result.driver_workflow_rx_len
                 model (HT.received B.empty steps) committed
                 (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
                 as (Interrupted.settled_indexed false (client_buffered_driver d buffered)
                   st1 buffered_after result.driver_workflow_rx_len model (HT.received B.empty steps) committed
                   (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
               Box.(d.client_driver_channel := Some buffered);
               Interrupted.package_top_indexed d buffered;
               Interrupted.close_indexed d;
               close_current_failure d #'st0 #st1 #'history #final_history #steps
                 (SZ.v fuel) (Some result.driver_workflow_status)
                 DriverWorkflowStepFailed (not complete) (result.driver_workflow_status = DriverWorkflowOk);
               return DriverWorkflowStepFailed;
             };
             HT.sent_complete 'st0 st1 'history final_history steps;
             DC.resume_current_indexed td
               (not (not (ready_write_complete result.driver_workflow_local.driver_drain_last)));
             match result.driver_workflow_status {
               DriverWorkflowOk -> {
                 lemma_application_data_control_not_failed st1;
                 pending_length (driver_as_buffered td.top_driver_core) #st1;
                 let retained_empty = result.driver_workflow_rx_len = 0sz;
                 if retained_empty {
                   rewrite (buffered_driver_indexed (driver_as_buffered td.top_driver_core)
                     st1 buffered_after result.driver_workflow_rx_len model
                     (HT.received B.empty steps) committed
                     (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
                     as (buffered_driver_indexed (driver_as_buffered core)
                       st1 buffered_after result.driver_workflow_rx_len model
                       (HT.received B.empty steps) committed
                       (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                   unfold (buffered_driver_indexed
                     (driver_as_buffered core)
                     st1
                     buffered_after
                     result.driver_workflow_rx_len
                     model
                     (HT.received B.empty steps)
                     committed
                     (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                   assert (pure (Seq.equal buffered_after B.empty));
                   assert (pure (client_driver_sent_log_exact st1 (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps)));
                   lemma_client_driver_wire_logs_match_received_accounted
                     st1 (HT.received B.empty steps) (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps) buffered_after result.driver_workflow_rx_len;
                   lemma_client_driver_wire_logs_match_received_exact_prefix
                     st1 (HT.received B.empty steps) (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps) buffered_after result.driver_workflow_rx_len;
                   lemma_client_driver_wire_logs_match_received_no_read_ahead
                     st1 (HT.received B.empty steps) (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps) buffered_after result.driver_workflow_rx_len;
                   assert (pure (
                     st1.CS.cs_model.CS.model_control == CS.ControlApplicationData));
                   lemma_application_data_control_not_failed st1;
                   rewrite
                     (C.connection_exactly core.driver_client st1)
                     as
                     (CR.connection_exactly d.client_driver_client st1);
                   let keys_installed =
                     CQ.client_application_record_keys_installed_runtime
                       d.client_driver_client;
                   rewrite
                     (CR.connection_exactly d.client_driver_client st1)
                     as
                     (C.connection_exactly
                       (client_buffered_driver d buffered).buffered_driver_client
                       st1);
                   rewrite
                     (BT.is_buffered
                       (driver_as_buffered core).buffered_driver_channel
                       model
                       (HT.received B.empty steps)
                       committed
                       (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
                     as
                     (BT.is_buffered
                       (client_buffered_driver d buffered).buffered_driver_channel
                       model
                       (HT.received B.empty steps)
                       committed
                       (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                   rewrite
                     (MR.pts_to
                       (driver_as_buffered core).buffered_driver_tcp_history
                       #1.0R
                       (wire_history (HT.received B.empty steps) (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps)))
                     as
                     (MR.pts_to
                       (client_buffered_driver d buffered).buffered_driver_tcp_history
                       #1.0R
                       (wire_history (HT.received B.empty steps) (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps)));
                   rewrite
                     (buffered_driver_canonical_progress
                       (driver_as_buffered core)
                       st1)
                     as
                     (buffered_driver_canonical_progress
                       (client_buffered_driver d buffered)
                       st1);
                   fold (buffered_driver_indexed
                     (client_buffered_driver d buffered)
                     st1
                     (BT.pending model)
                     result.driver_workflow_rx_len
                     model
                     (HT.received B.empty steps)
                     committed
                     (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                   if keys_installed {
                     CSL.lemma_client_application_ready_stable_x25519_key_share_projection
                       st1;
                     Box.(d.client_driver_channel := Some buffered);
                     fold (client_driver_connected_indexed
                       d
                       st1
                       (HT.received B.empty steps)
                       (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps)
                       buffered
                       model
                       committed
                       result.driver_workflow_rx_len);
                     fold (client_driver_connected d st1 (HT.received B.empty steps) (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                     close_current_success d #'st0 #st1 #'history #final_history #steps (SZ.v fuel);
                     DriverWorkflowOk
                   } else {
                     close_failed_connect_from_indexed d buffered;
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowStepFailed (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowStepFailed
                   }
                 } else {
                   rewrite
                     (buffered_driver_indexed (driver_as_buffered td.top_driver_core)
                       st1 buffered_after result.driver_workflow_rx_len
                       model (HT.received B.empty steps) committed
                       (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
                     as
                     (buffered_driver_indexed (client_buffered_driver d buffered)
                       st1 buffered_after result.driver_workflow_rx_len
                       model (HT.received B.empty steps) committed
                       (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                   close_failed_connect_from_indexed d buffered;
                   close_current_failure d #'st0 #st1 #'history #final_history #steps
                     (SZ.v fuel) (Some result.driver_workflow_status)
                     DriverWorkflowStepFailed (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                   DriverWorkflowStepFailed
                 }
               }

               status -> {
                 rewrite
                   (buffered_driver_indexed (driver_as_buffered td.top_driver_core)
                     st1 buffered_after result.driver_workflow_rx_len
                     model (HT.received B.empty steps) committed
                     (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps))
                   as
                   (buffered_driver_indexed (client_buffered_driver d buffered)
                     st1 buffered_after result.driver_workflow_rx_len
                     model (HT.received B.empty steps) committed
                     (HT.sent 'st0.CS.cs_wire_log.CL.raw_sent steps));
                 close_failed_connect_from_indexed d buffered;
                 match status {
                   DriverWorkflowOk -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowStepFailed (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowStepFailed
                   }
                   DriverWorkflowNeedMoreInput -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowNeedMoreInput (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowNeedMoreInput
                   }
                   DriverWorkflowStepFailed -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowStepFailed (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowStepFailed
                   }
                   DriverWorkflowExhausted -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowExhausted (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowExhausted
                   }
                   DriverWorkflowClosed -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowClosed (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowClosed
                   }
                   DriverWorkflowPayloadTooLarge -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowPayloadTooLarge (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowPayloadTooLarge
                   }
                   DriverWorkflowOutputBufferTooSmall -> {
                     close_current_failure d #'st0 #st1 #'history #final_history #steps
                       (SZ.v fuel) (Some result.driver_workflow_status)
                       DriverWorkflowOutputBufferTooSmall (not complete) (result.driver_workflow_status = DriverWorkflowOk);
                     DriverWorkflowOutputBufferTooSmall
                   }
                 }
               }
             }
           }
         }
       }

fn run_traced
  (#log:GR.ref RT.trace)
  (d:client_driver)
  (connect_host:array U8.t)
  (connect_host_len:SZ.t)
  (port:U16.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires client_driver_live d 'st0 **
           GR.pts_to log 'history **
           pts_to connect_host 'connect_host_bytes **
           pure (B.length 'connect_host_bytes == SZ.v connect_host_len)
  returns status:driver_workflow_status
  ensures exists* st1 final_history.
          GR.pts_to log final_history **
          current_result d 'st0 st1 'history final_history (SZ.v fuel) status **
          pure (RTrace.bounded_trace (SZ.v fuel)
            (status = DriverWorkflowStepFailed) 'history final_history) **
          pure (STrace.traced 'st0 st1 'history final_history) **
          pts_to connect_host 'connect_host_bytes
{
  let status = run_indexed #log d connect_host connect_host_len port local_fuel fuel;
  with st1 final_history.
    assert (GR.pts_to log final_history **
      current_result_indexed d 'st0 st1 'history final_history (SZ.v fuel) status);
  forget_input_indices d #'st0 #st1 #'history #final_history (SZ.v fuel) status;
  status
}

fn run
  (d:client_driver)
  (connect_host:array U8.t)
  (connect_host_len:SZ.t)
  (port:U16.t)
  (local_fuel:SZ.t)
  (fuel:SZ.t)
  requires client_driver_live d 'st0 **
           pts_to connect_host 'connect_host_bytes **
           pure (B.length 'connect_host_bytes == SZ.v connect_host_len)
  returns status:driver_workflow_status
  ensures exists* st1.
          pts_to connect_host 'connect_host_bytes **
          (match status with
           | DriverWorkflowOk ->
             exists* received sent.
               client_driver_connected d st1 received sent **
               pure (client_driver_application_ready st1 /\
                     st1.CS.cs_model.CS.model_config ==
                       'st0.CS.cs_model.CS.model_config /\
                     client_driver_sent_log_exact st1 sent /\
                     client_driver_received_log_accounted st1 received /\
                     client_driver_received_log_exact_prefix st1 received /\
                     client_driver_received_no_read_ahead st1 received)
           | _ ->
             client_driver_closed d st1)
{
  let log = GR.alloc #RT.trace [];
  let status = run_traced #log d connect_host connect_host_len port local_fuel fuel;
  with st1 final_history.
    assert (GR.pts_to log final_history ** current_result d 'st0 st1 [] final_history (SZ.v fuel) status);
  forget_current_result d #'st0 #st1 #[] #final_history (SZ.v fuel) status;
  GR.free log;
  status
}
