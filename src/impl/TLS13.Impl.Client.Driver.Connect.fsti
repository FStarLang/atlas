module TLS13.Impl.Client.Driver.Connect

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CR = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module SZ = FStar.SizeT
module U16 = FStar.UInt16
module U8 = FStar.UInt8
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module RTrace = TLS13.Impl.Client.RandomTrace
module STrace = TLS13.Impl.Client.StartTrace
module CI = Common.ChannelImplementation
module MR = Pulse.Lib.MonotonicGhostRef
module HTO = TLS13.Impl.Client.HandshakeTrace.Output
module HT = TLS13.Impl.Client.HandshakeTrace
module CL = TLS13.ConnectionLog
module Cleanup = TLS13.Impl.Client.Driver.Cleanup
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
open TLS13.Impl.Client.Driver.State

let completion (before after:CS.connection_state) (history final_history:RT.trace)
  (fuel:nat) (status:driver_workflow_status) (last:option driver_workflow_status)
  (steps:list HT.step) : prop =
  HT.output_capacity (SZ.v driver_network_out_capacity) steps /\
  HT.certificate_checks (SZ.v driver_public_key_payload_capacity) steps /\
  (match last with
  | None ->
    steps == [] /\ before == after /\ history == final_history /\
    status == DriverWorkflowStepFailed
  | Some inner ->
    Workflow.replay_status fuel after steps == Some inner /\
    (if inner = DriverWorkflowOk then
      (status == DriverWorkflowOk \/ status == DriverWorkflowStepFailed) /\
      (status == DriverWorkflowOk <==>
        client_driver_received_no_read_ahead after (HT.received B.empty steps) /\
        CS.application_record_keys_installed_for_role CS.ClientEndpoint after.CS.cs_model)
    else status == inner))

let traced_outputs (hist:MR.mref CI.io_history_preorder)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (fuel:nat) (status:driver_workflow_status) : slprop =
  exists* (transport:bool).
    HTO.outputs hist before after history final_history (2 * fuel)
      transport (status = DriverWorkflowOk) **
    pure (transport ==> status == DriverWorkflowStepFailed)

let current_outcome (d:client_driver) (before after:CS.connection_state)
  (received sent:B.bytes) (status:driver_workflow_status) : slprop =
  match status with
  | DriverWorkflowOk ->
    client_driver_connected d after received sent **
    pure (client_driver_application_ready after /\
      after.CS.cs_model.CS.model_config == before.CS.cs_model.CS.model_config /\
      client_driver_sent_log_exact after sent /\
      client_driver_received_log_accounted after received /\
      client_driver_received_log_exact_prefix after received /\
      client_driver_received_no_read_ahead after received)
  | _ -> Cleanup.closed_indexed d after (wire_history received sent)

let current_result_indexed (d:client_driver) (before after:CS.connection_state)
  (history final_history:RT.trace) (fuel:nat) (status:driver_workflow_status) : slprop =
  exists* (steps:list HT.step).
    current_outcome d before after (HT.received B.empty steps)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (HTO.execution before after history final_history (2 * fuel)
      (not (HT.complete steps)) (status = DriverWorkflowOk) steps /\
      HT.reads_from B.empty steps /\
      (not (HT.complete steps) ==> status == DriverWorkflowStepFailed) /\
      (exists last. completion before after history final_history fuel status last steps))

let current_result (d:client_driver) (before after:CS.connection_state)
  (history final_history:RT.trace) (fuel:nat) (status:driver_workflow_status) : slprop =
  exists* (steps:list HT.step) received.
    current_outcome d before after received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (HTO.execution before after history final_history (2 * fuel)
      (not (HT.complete steps)) (status = DriverWorkflowOk) steps /\
      (not (HT.complete steps) ==> status == DriverWorkflowStepFailed) /\
      (exists last. completion before after history final_history fuel status last steps))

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
           | DS.DriverWorkflowOk ->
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
