module Atlas.KeySchedule.ActiveNativeClient

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo
open TLS13.Impl.Client.Driver.State
module DS = TLS13.Impl.Client.Driver.State
module W = TLS13.Impl.Client.Driver.Connect
module C = TLS13.Impl.Client
module CR = TLS13.Impl.ConnectionState.Repr
module Cleanup = TLS13.Impl.Client.Driver.Cleanup
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module B = TLS13.Bytes
module HT = TLS13.Impl.Client.HandshakeTrace
module J = Atlas.KeySchedule.ActiveClientJournal
module SZ = FStar.SizeT

ghost fn evidence (d:client_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#received:B.bytes) (#sent:B.bytes) (status:driver_workflow_status)
  requires W.current_outcome d before after received sent status
  ensures W.current_outcome d before after received sent status ** pure (J.exact after)
{
  match status {
    DriverWorkflowOk -> {
      unfold (W.current_outcome d before after received sent status);
      J.reachable after;
      fold (W.current_outcome d before after received sent status);
    }
    _ -> {
      rewrite (W.current_outcome d before after received sent status)
        as (Cleanup.closed_indexed d after (wire_history received sent));
      unfold (Cleanup.closed_indexed d after (wire_history received sent));
      unfold (C.connection_exactly d.client_driver_client after);
      unfold (CR.connection_exactly d.client_driver_client after);
      J.reachable after;
      fold (CR.connection_exactly d.client_driver_client after);
      fold (C.connection_exactly d.client_driver_client after);
      fold (Cleanup.closed_indexed d after (wire_history received sent));
      rewrite (Cleanup.closed_indexed d after (wire_history received sent))
        as (W.current_outcome d before after received sent status);
    }
  }
}

noextract
fn handshake (#log:GR.ref RT.trace) (d:client_driver)
  (host:array FStar.UInt8.t) (len:SZ.t) (port:FStar.UInt16.t) (local_fuel fuel:SZ.t)
  requires client_driver_live d 'before ** GR.pts_to log 'history ** pts_to host 'bytes **
    pure (B.length 'bytes == SZ.v len)
  returns status:driver_workflow_status
  ensures exists* after final_history.
    GR.pts_to log final_history ** pts_to host 'bytes **
    W.current_result_indexed d 'before after 'history final_history (SZ.v fuel) status **
    pure (J.exact after /\ TLS13.Impl.Client.RandomTrace.bounded_trace (SZ.v fuel)
      (status = DriverWorkflowStepFailed) 'history final_history /\
      TLS13.Impl.Client.StartTrace.traced 'before after 'history final_history)
{
  let status = W.run_indexed #log d host len port local_fuel fuel;
  with after final_history. _;
  unfold (W.current_result_indexed d 'before after 'history final_history (SZ.v fuel) status);
  with steps. _;
  evidence d #'before #after #(HT.received B.empty steps)
    #(HT.sent 'before.CS.cs_wire_log.raw_sent steps) status;
  fold (W.current_result_indexed d 'before after 'history final_history (SZ.v fuel) status);
  status
}
