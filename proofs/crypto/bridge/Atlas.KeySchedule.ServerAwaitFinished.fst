module Atlas.KeySchedule.ServerAwaitFinished

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module ID = FStar.IndefiniteDescription
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT
module Seq = FStar.Seq
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module CT = TLS13.Impl.Client.Types
module Finished = Atlas.KeySchedule.FinishedTransition
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let no_local_step (identity secret:B.bytes) (step:LT.step)
  : Lemma (requires waiting step.before /\ LT.valid identity secret step) (ensures False)
  =
  let chain = ID.indefinite_description_ghost B.bytes
    (fun chain -> ST.server_local_event_input_ready_with_credentials
      step.before step.kind B.empty chain identity) in
  match step.kind with
  | ST.LocalStartServer
  | ST.LocalSelectServerParameters
  | ST.LocalDeriveSharedSecret
  | ST.LocalInstallClientHandshakeTrafficKeys
  | ST.LocalInstallServerHandshakeTrafficKeys
  | ST.LocalInstallClientApplicationTrafficKeys
  | ST.LocalInstallServerApplicationTrafficKeys
  | ST.LocalSignCertificateVerify
  | ST.LocalVerifyClientFinished
  | ST.LocalDeliverApplicationData
  | ST.LocalSendServerHello
  | ST.LocalSendEncryptedExtensions
  | ST.LocalSendCertificate
  | ST.LocalSendCertificateVerify
  | ST.LocalSendServerFinished
  | ST.LocalSendApplicationData
  | ST.LocalSendCloseNotify
  | ST.LocalSendKeyUpdate
  | ST.LocalSendKeyUpdateRequested
  | ST.LocalFail -> ()

let local_result (identity secret:B.bytes) (before after:CS.connection_state)
  (last:BL.local_status) (steps:list LT.step)
  : Lemma
      (requires waiting before /\ BL.execution before after identity secret 1 last steps /\
        (last == BL.LocalUnsupported ==> BL.unsupported before))
      (ensures after == before /\ steps == [] /\ last == BL.LocalNotReady)
  =
  match steps with
  | [] -> assert (not (BL.unsupported before))
  | step::_ -> no_local_step identity secret step

let extract identity secret fuel last before after steps received =
  if fuel = 0 then None
  else match steps with
  | [] -> false_elim ()
  | first::rest ->
    match first.action with
    | HT.Local status local_steps ->
      local_result identity secret before first.after status local_steps;
      match rest with
      | [] -> false_elim ()
      | network::remaining ->
        match network.action with
        | HT.Network old_network output old_app app result ->
          HT.network_sent before network.after old_network output old_app app result;
          Some {network; remaining}
        | _ -> false_elim ()
    | _ -> false_elim ()

let replay more read index received pending before after old_network network old_app app result =
  let chunks = Ghost.reveal result.BN.completed_drive_read_chunks in
  (match result.completed_drive_outcome with
   | BS.DriveYield network _ _ _ | BS.DriveReject network _ _ ->
     Seq.lemma_eq_elim (BN.result_input network) (BS.received_after (E.to_bytes pending) chunks)
   | _ -> ());
  Read.journal (SZ.v (Ghost.reveal result.completed_drive_read_fuel))
    (SZ.v (BS.drive_fuel_left result.completed_drive_outcome)) more read index received pending chunks

let classify (before after:CS.connection_state) (message:M.tls_message) (consumed:B.bytes)
  : Lemma
      (requires before.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
        CS.legal_connection_delta before (ST.received_message_delta message consumed) after)
      (ensures accepted_state before after message)
  =
  assert (CS.step_tls_message before.cs_model CL.Received message == Some after.cs_model);
  match message with
  | M.TlsHandshake (M.Finished fin) ->
    Finished.received_client before after (ST.received_message_delta message consumed) fin
  | _ -> ()

let accepted before after response input network app =
  let consumed = ST.server_network_consumed_prefix response input in
  let message = ID.indefinite_description_ghost M.tls_message
    (fun message ->
      CT.received_tls_raw_delta_legal before message consumed /\
      ST.server_decoded_message_event_projection before after response.ST.response
        message consumed network app /\
      (if CS.network_message_is_cleartext CL.Received message then True
       else ST.server_protected_record_decode_correct before consumed message)) in
  assert (ST.legal_network_response before after response.response message consumed network app);
  (match before.cs_model.model_control with
   | CS.ControlHandshaking CS.HsServerFinishedSent -> classify before after message consumed
   | _ -> ());
  message

let terminal identity secret fuel last before after steps =
  match steps with
  | [] -> ()
  | step::_ -> assert (not (Workflow.entry_active step.before))

let accepted_read identity secret fuel last before after part =
  match part.network.action with
  | HT.Network old_network output old_app app result ->
    (match result.BN.completed_drive_outcome with
     | BS.DriveYield network _ _ _ ->
       let response = network.BN.buffered_network_read.BN.network_read_buffer_resp in
       let input = Ghost.reveal network.BN.buffered_network_read.BN.network_read_prefix in
       let message = accepted before part.network.after response input output app in
       (match message with
        | M.TlsChangeCipherSpec -> ()
        | _ -> terminal identity secret fuel last part.network.after after part.remaining);
       message
     | _ -> false_elim ())
  | _ -> false_elim ()

let rec silent identity secret fuel last before after steps received initial =
  let part = extract identity secret fuel last before after steps received in
  match part with
  | None -> ()
  | Some part ->
    match part.network.action with
    | HT.Network _ _ _ _ result ->
      assert (HT.sent initial steps == HT.sent initial part.remaining);
      assert (HT.draws steps == HT.draws part.remaining);
      (match result.BN.completed_drive_outcome with
       | BS.DriveYield _ _ _ _ ->
         let message = accepted_read identity secret (fuel-1) last before after part in
         (match message with
          | M.TlsChangeCipherSpec ->
            silent identity secret (fuel-1) last part.network.after after part.remaining
              (BS.received_after received (Ghost.reveal result.completed_drive_read_chunks)) initial
          | _ -> ())
       | _ -> ())
    | _ -> false_elim ()

let rec completed identity secret fuel before after steps received =
  let part = extract identity secret fuel Workflow.HandshakeOk before after steps received in
  match part with
  | None -> false_elim ()
  | Some part ->
    match part.network.action with
    | HT.Network _ _ _ _ result ->
      (match result.BN.completed_drive_outcome with
       | BS.DriveYield _ _ _ _ ->
         assert (L.length ([] <: list HT.step) == 0);
         assert (HT.draws [] == []);
         assert (HT.draws steps == HT.draws part.remaining);
         assert (L.length steps == 2 + L.length part.remaining);
         assert (fuel >= 2);
         let message = accepted_read identity secret (fuel-1) Workflow.HandshakeOk before after part in
         (match message with
          | M.TlsChangeCipherSpec ->
            completed identity secret (fuel-1) part.network.after after part.remaining
              (BS.received_after received (Ghost.reveal result.completed_drive_read_chunks))
          | M.TlsHandshake (M.Finished fin) ->
            assert (L.length steps == 2);
            fin
          | _ -> false_elim ())
       | _ -> false_elim ())
    | _ -> false_elim ()

let rejected before after pending old_network network old_app app result =
  match result.BN.completed_drive_outcome with
  | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
    Seq.lemma_eq_elim (BN.result_input received)
      (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks))
  | _ -> ()

let conclusive before after pending old_network network old_app app result =
  match result.BN.completed_drive_outcome with
  | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
    Seq.lemma_eq_elim (BN.result_input received)
      (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks))
  | _ -> ()
