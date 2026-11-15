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
open TLS13.Impl.Client.Driver.State

let traced_outputs (hist:MR.mref CI.io_history_preorder)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (fuel:nat) (status:driver_workflow_status) : slprop =
  exists* (transport:bool).
    HTO.outputs hist before after history final_history (2 * fuel)
      transport (status = DriverWorkflowOk) **
    pure (transport ==> status == DriverWorkflowStepFailed)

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
          traced_outputs d.client_driver_tcp_history 'st0 st1 'history final_history (SZ.v fuel) status **
          pure (RTrace.bounded_trace (SZ.v fuel)
            (status = DriverWorkflowStepFailed) 'history final_history) **
          pure (STrace.traced 'st0 st1 'history final_history) **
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
