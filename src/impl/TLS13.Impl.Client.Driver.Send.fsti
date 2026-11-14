module TLS13.Impl.Client.Driver.Send

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CR = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module Interrupted = TLS13.Impl.Client.Driver.Interrupted
module SZ = FStar.SizeT
module U16 = FStar.UInt16
module U8 = FStar.UInt8
open TLS13.Impl.Client.Driver.State

type send_result = {
  send_status: driver_workflow_status;
  send_write_complete: bool;
}

(**
  Sends [payload] as one TLS 1.3 application-data record. Payloads above the
  16,384-byte record limit are rejected without changing the connection.
  An incomplete write leaves interrupted ownership for the caller to close.
**)
fn run
  (d:client_driver)
  (payload:array U8.t)
  (payload_len:SZ.t)
  requires client_driver_connected d 'st0 'received0 'sent0 **
           pts_to payload 'payload_bytes **
           pure (B.length 'payload_bytes == SZ.v payload_len) **
           pure (CT.connection_control_not_failed 'st0)
  returns result:send_result
  ensures exists* st1 received1 sent1.
          pts_to payload 'payload_bytes **
          Interrupted.connected_after_write result.send_write_complete d st1 received1 sent1 **
          pure ((result.send_write_complete ==> client_driver_send_correct
                 'st0
                 st1
                 result.send_status
                 (Ghost.reveal 'payload_bytes)
                 (Ghost.reveal 'sent0)
                 sent1) /\
                (not result.send_write_complete ==>
                  result.send_status == DriverWorkflowStepFailed /\
                  (exists resp. client_driver_local_write_correct
                    'st0 st1 resp CT.LocalSendApplicationData 'payload_bytes
                    'st0.CS.cs_wire_log.CL.raw_sent st1.CS.cs_wire_log.CL.raw_sent)) /\
                st1.CS.cs_model.CS.model_config ==
                  'st0.CS.cs_model.CS.model_config /\
                client_driver_sent_log_exact 'st0 (Ghost.reveal 'sent0) /\
                client_driver_received_log_accounted
                  'st0
                  (Ghost.reveal 'received0) /\
                (result.send_write_complete ==> client_driver_sent_log_exact st1 sent1) /\
                client_driver_received_log_accounted st1 received1 /\
                ((result.send_status == DriverWorkflowOk \/ result.send_status == DriverWorkflowPayloadTooLarge) ==>
                  CT.connection_control_not_failed st1))

(**
  Is a mandated KeyUpdate reply due?  RFC 8446 4.6.3 obliges an endpoint that
  received [update_requested] to answer with its own KeyUpdate.  The gate is
  exactly [run_key_update]'s own success condition with the pending flag added,
  so a [true] here cannot lead to a spurious step failure.
**)
fn query_key_update_response_pending
  (d:client_driver)
  requires client_driver_connected d 'st0 'received0 'sent0
  returns pending:bool
  ensures client_driver_connected d 'st0 'received0 'sent0

(**
  Client-initiated KeyUpdate (RFC 8446 4.6.3).  [request] selects the request
  form: [true] sends [update_requested], asking the peer to rotate its own
  sending key in reply; [false] sends [update_not_requested], rotating only our
  write key.  The payload is empty, so unlike [run] there is no length bound to
  test and no payload-too-large outcome.
**)
fn run_key_update
  (d:client_driver)
  (request:bool)
  requires client_driver_connected d 'st0 'received0 'sent0 **
           pure (CT.connection_control_not_failed 'st0)
  returns result:send_result
  ensures exists* st1 received1 sent1.
          Interrupted.connected_after_write result.send_write_complete d st1 received1 sent1 **
          pure ((result.send_write_complete ==> client_driver_key_update_correct
                 'st0
                 st1
                 result.send_status
                 (if request
                  then CT.LocalSendKeyUpdateRequested
                  else CT.LocalSendKeyUpdate)
                 (Ghost.reveal 'sent0)
                 sent1) /\
                (not result.send_write_complete ==>
                  result.send_status == DriverWorkflowStepFailed /\
                  (exists resp. client_driver_local_write_correct
                    'st0 st1 resp
                    (if request then CT.LocalSendKeyUpdateRequested else CT.LocalSendKeyUpdate)
                    B.empty 'st0.CS.cs_wire_log.CL.raw_sent st1.CS.cs_wire_log.CL.raw_sent)) /\
                st1.CS.cs_model.CS.model_config ==
                  'st0.CS.cs_model.CS.model_config /\
                client_driver_sent_log_exact 'st0 (Ghost.reveal 'sent0) /\
                client_driver_received_log_accounted
                  'st0
                  (Ghost.reveal 'received0) /\
                (result.send_write_complete ==> client_driver_sent_log_exact st1 sent1) /\
                client_driver_received_log_accounted st1 received1 /\
                (result.send_status == DriverWorkflowOk ==>
                  CT.connection_control_not_failed st1))
