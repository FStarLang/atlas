module Atlas.KeySchedule.ServerAwaitFinished

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT
module L = FStar.List.Tot
module ST = TLS13.Impl.Server.Types
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module Finished = Atlas.KeySchedule.FinishedTransition
module T = TLS13.Types
module G = TLS13.Wire.Generated.Finished
module DW = TLS13.Impl.Parser.DecoderWF
module CM = TLS13.Impl.ConnectionState.Model
module SN = TLS13.Impl.Server.Network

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

val replay (more:Read.classifier) (read:Read.reader) (index:nat)
  (received pending:TLS.Types.bytes) (before after:CS.connection_state)
  (old_network network old_app app:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires Read.realizes more /\
        Read.policy read index received pending (Ghost.reveal result.completed_drive_read_chunks) /\
        BN.completed_drive_correct before after old_network network old_app app result /\
        BN.completed_drive_input (E.to_bytes pending) result /\
        Ghost.reveal result.completed_drive_read_start == E.to_bytes received)
      (ensures
        Read.run (SZ.v (Ghost.reveal result.completed_drive_read_fuel)) more read index received pending ==
          {Read.received=E.from_bytes
             (BS.received_after (Ghost.reveal result.completed_drive_read_start)
               (Ghost.reveal result.completed_drive_read_chunks));
           Read.pending=E.from_bytes
             (BS.received_after (E.to_bytes pending) (Ghost.reveal result.completed_drive_read_chunks));
           Read.chunks=L.map E.from_bytes (Ghost.reveal result.completed_drive_read_chunks);
           Read.fuel_left=SZ.v (BS.drive_fuel_left result.completed_drive_outcome);
           Read.status=(if BS.DriveExhausted? result.completed_drive_outcome
             then Read.ReadExhausted else Read.InputReady)})

let accepted_state (before after:CS.connection_state) (message:M.tls_message) : prop =
  match message with
  | M.TlsHandshake (M.Finished fin) -> Finished.client_received before after fin
  | M.TlsChangeCipherSpec -> after.cs_model == before.cs_model
  | M.TlsAlert alert -> after.cs_model == CS.fail_model before.cs_model (T.AlertError alert)
  | _ -> False

let accepted_message (before after:CS.connection_state) (consumed:B.bytes)
  (message:M.tls_message) : prop =
  CS.legal_connection_delta before (ST.received_message_delta message consumed) after /\
  (not (CS.network_message_is_cleartext CL.Received message) ==>
    ST.server_protected_record_decode_correct before consumed message)

val accepted (before after:CS.connection_state) (response:ST.server_buffer_response)
  (input network app:B.bytes)
  : Ghost M.tls_message
      (requires response.response.status == ST.StepOk /\
        ST.server_network_bytes_end_to_end_correct before after response input network app /\
        ST.server_network_consumed_input_projection before after response input network app)
      (ensures (fun message ->
        let consumed = ST.server_network_consumed_prefix response input in
        accepted_message before after consumed message /\
        (before.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent ==>
          accepted_state before after message)))

val terminal (identity secret:B.bytes) (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step)
  : Lemma
      (requires not (Workflow.entry_active before) /\
        HT.follows identity secret before after steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures steps == [] /\ after == before /\
        last == (if fuel = 0 then Workflow.HandshakeExhausted
          else if CS.ControlApplicationData? before.cs_model.model_control
          then Workflow.HandshakeOk else Workflow.HandshakeStepFailed))

val accepted_read (identity secret:B.bytes) (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (part:read)
  : Ghost M.tls_message
      (requires waiting before /\ part.network.before == before /\
        HT.valid identity secret part.network /\
        HT.follows identity secret part.network.after after part.remaining /\
        Workflow.replay_status fuel after part.remaining == Some last /\
        (match part.network.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
         | _ -> False))
      (ensures (fun message ->
        accepted_state before part.network.after message /\
        (match part.network.action with
         | HT.Network _ _ _ _ result ->
           (match result.BN.completed_drive_outcome with
            | BS.DriveYield network _ _ _ ->
              let response = network.BN.buffered_network_read.BN.network_read_buffer_resp in
              let input = Ghost.reveal network.BN.buffered_network_read.BN.network_read_prefix in
              accepted_message before part.network.after
                (ST.server_network_consumed_prefix response input) message
            | _ -> False)
         | _ -> False) /\
        (match message with
         | M.TlsChangeCipherSpec -> waiting part.network.after
         | _ ->
           part.remaining == [] /\ after == part.network.after /\
           last == (if fuel = 0 then Workflow.HandshakeExhausted
             else if M.TlsAlert? message then Workflow.HandshakeStepFailed else Workflow.HandshakeOk))))

val silent (identity secret:B.bytes) (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step) (received initial:B.bytes)
  : Lemma
      (requires waiting before /\ HT.follows identity secret before after steps /\
        HT.ordered steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures HT.sent initial steps == initial /\ HT.draws steps == [])
      (decreases fuel)

val completed (identity secret:B.bytes) (fuel:nat)
  (before after:CS.connection_state) (steps:list HT.step) (received:B.bytes)
  : Ghost G.finished
      (requires waiting before /\ HT.follows identity secret before after steps /\
        HT.ordered steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some Workflow.HandshakeOk)
      (ensures (fun fin ->
        Finished.client_received before after fin /\
        HT.draws steps == [] /\
        after.cs_wire_log.raw_sent == before.cs_wire_log.raw_sent /\
        2 <= L.length steps /\ L.length steps + 2 <= 2 * fuel))
      (decreases fuel)

val rejected (before after:CS.connection_state) (pending:B.bytes)
  (old_network network old_app app:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires BN.completed_drive_correct before after old_network network old_app app result /\
        BN.completed_drive_input pending result /\
        not (BS.DriveExhausted? result.completed_drive_outcome) /\
        DW.protected_input_rejected before.cs_model.model_record.record_read
          (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks)))
      (ensures
        (match result.completed_drive_outcome with
         | BS.DriveReject received error _ ->
           error == ST.DecodeError /\
           SZ.v received.BN.buffered_network_read.BN.network_read_buffer_resp.ST.consumed_len == 0 /\
           SZ.v received.BN.buffered_network_read.BN.network_read_buffer_resp.ST.response.ST.network_out_len == 0 /\
           SZ.v received.BN.buffered_network_read.BN.network_read_buffer_resp.ST.response.ST.app_out_len == 0
         | _ -> False) /\
        CS.legal_connection_delta before
          {CS.delta_event=CS.ConnLocalEvent (CS.LocalFail CM.tls_decode_error);
           CS.delta_raw_sent=B.empty; CS.delta_raw_received=B.empty} after)

val conclusive (before after:CS.connection_state) (pending:B.bytes)
  (old_network network old_app app:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires BN.completed_drive_correct before after old_network network old_app app result /\
        BN.completed_drive_input pending result /\
        not (BS.DriveExhausted? result.completed_drive_outcome))
      (ensures
        (match result.completed_drive_outcome with
        | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
          let resp = received.BN.buffered_network_read.BN.network_read_buffer_resp in
          SN.decoded_input_result before after resp
            (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks)) /\
          resp.ST.response.ST.status <> ST.NeedMoreInput /\
          (BS.DriveYield? result.completed_drive_outcome <==> resp.ST.response.ST.status == ST.StepOk)
        | _ -> False))
