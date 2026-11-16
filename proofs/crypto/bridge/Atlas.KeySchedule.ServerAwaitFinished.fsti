module Atlas.KeySchedule.ServerAwaitFinished

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let waiting (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
  Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic /\
  not (BL.certificate_guard_failed st)

let probe (before:CS.connection_state) : HT.step =
  {HT.before=before; HT.after=before; HT.action=HT.Local BL.LocalNotReady []}

noeq type read = {
  network: HT.step;
  remaining: list HT.step
}

val extract (identity secret:B.bytes) (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step) (received:B.bytes)
  : Ghost (option read)
    (requires waiting before /\ HT.follows identity secret before after steps /\
      HT.ordered steps /\ HT.reads_from received steps /\
      Workflow.replay_status fuel after steps == Some last)
    (ensures (fun result ->
      match result with
      | None -> fuel == 0 /\ steps == [] /\ after == before /\ last == Workflow.HandshakeExhausted
      | Some part ->
        fuel > 0 /\ steps == probe before :: part.network :: part.remaining /\
        part.network.before == before /\ HT.valid identity secret part.network /\
        part.network.after.cs_wire_log.raw_sent == before.cs_wire_log.raw_sent /\
        HT.follows identity secret part.network.after after part.remaining /\ HT.ordered part.remaining /\
        (match part.network.action with
         | HT.Network old_network network old_app app result ->
           Ghost.reveal result.BN.completed_drive_read_start == received /\
           BN.completed_drive_correct before part.network.after old_network network old_app app result /\
           BN.completed_drive_received_input before result /\
           HT.reads_from (BS.received_after received (Ghost.reveal result.completed_drive_read_chunks))
             part.remaining /\
           (match result.completed_drive_outcome with
            | BS.DriveYield _ _ _ _ ->
              (if fuel > 0 then Workflow.replay_status (fuel-1) after part.remaining == Some last else False)
            | BS.DriveExhausted ->
              part.remaining == [] /\ last == Workflow.HandshakeExhausted
            | BS.DriveReject _ _ _ ->
              part.remaining == [] /\ last == Workflow.HandshakeStepFailed
            | _ -> False)
         | _ -> False)))
