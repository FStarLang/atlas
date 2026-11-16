module Atlas.KeySchedule.FinishedTransition

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module G = TLS13.Wire.Generated.Finished
module P = TLS.Crypto
module R = Atlas.KeySchedule.Primitives
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finished
module D = Atlas.KeySchedule.Derivations
module H = TLS13.Handshake.Spec
module K = TLS13.Keys
module W = TLS13.Wire.Spec
module Records = Atlas.KeySchedule.Records

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

val sent (limit:nat) (p:P.primitives{R.agrees limit p}) (f:F.builder{F.realizes limit f})
  (before after:CS.connection_state) (delta:CS.connection_delta) (fin:G.finished)
  (shared:C.secret) (hello:B.bytes{B.length hello <= limit})
  : Lemma
      (requires Reach.connection_state_consistent before /\
        before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        Corr.transcript_checkpoint_bytes Id.TH_SH before.cs_model.model_handshake == Some hello /\
        B.length before.cs_model.model_handshake.hs_transcript <= limit /\
        delta.delta_event == CS.ConnNetworkEvent
          {CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.Finished fin)} /\
        CS.legal_connection_delta before delta after)
      (ensures
        after.cs_model.model_handshake.hs_server_finished == Some fin /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_handshake.hs_transcript ==
          F.result f before.cs_model.model_handshake.hs_transcript
            (F.handshake_key p (E.encode shared) (E.from_bytes hello)))

val received (limit:nat) (p:P.primitives{R.agrees limit p}) (f:F.builder{F.realizes limit f})
  (before after:CS.connection_state) (delta:CS.connection_delta) (fin:G.finished)
  (shared:C.secret) (hello:B.bytes{B.length hello <= limit})
  : Lemma
      (requires Reach.connection_state_consistent before /\
        before.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        Corr.transcript_checkpoint_bytes Id.TH_SH before.cs_model.model_handshake == Some hello /\
        B.length before.cs_model.model_handshake.hs_transcript + 36 <= limit /\
        delta.delta_event == CS.ConnNetworkEvent
          {CL.message_direction=CL.Received; CL.message_value=M.TlsHandshake (M.Finished fin)} /\
        CS.legal_connection_delta before delta after)
      (ensures
        (let prefix = before.cs_model.model_handshake.hs_transcript in
         let m = F.material p f (E.encode shared) (E.from_bytes hello) (E.from_bytes prefix) in
         after.cs_model.model_handshake.hs_server_finished == Some fin /\
         after.cs_model.model_handshake.hs_server_finished_verified /\
         after.cs_model.model_handshake.hs_transcript == F.result f prefix m.server_handshake /\
         after.cs_model.model_handshake.hs_keys.ks_server_application_traffic ==
           Some (CS.traffic_key_material_for_secret
             (CS.negotiated_aead_alg before.cs_model.model_handshake)
             (E.decode m.server_application))))

let client_received (before after:CS.connection_state) (fin:G.finished) : prop =
  after.cs_model.model_control == CS.ControlApplicationData /\
  after.cs_model.model_config == before.cs_model.model_config /\
  after.cs_model.model_record.record_write == before.cs_model.model_record.record_write /\
  after.cs_model.model_handshake.hs_client_finished == Some fin /\
  after.cs_model.model_handshake.hs_transcript ==
    B.append before.cs_model.model_handshake.hs_transcript (W.serialize_handshake (M.Finished fin)) /\
  (match before.cs_model.model_handshake.hs_keys.ks_master_secret,
         before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic with
   | Some master, Some client ->
     H.verify_finished client.CS.traffic_secret (C.sha256 before.cs_model.model_handshake.hs_transcript) fin /\
     (let alg = CS.negotiated_aead_alg before.cs_model.model_handshake in
      let traffic = K.client_application_traffic_secret master
        (C.sha256 before.cs_model.model_handshake.hs_transcript) in
      after.cs_model.model_handshake.hs_keys ==
        {before.cs_model.model_handshake.hs_keys with
          ks_client_application_traffic=Some (CS.traffic_key_material_for_secret alg traffic)} /\
      after.cs_model.model_record.record_read ==
        Records.traffic_state (CS.traffic_record_epoch CS.TrafficApplication) alg 0 traffic)
   | _, _ -> False)

val received_client (before after:CS.connection_state) (delta:CS.connection_delta) (fin:G.finished)
  : Lemma
      (requires before.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
        delta.delta_event == CS.ConnNetworkEvent
          {CL.message_direction=CL.Received; CL.message_value=M.TlsHandshake (M.Finished fin)} /\
        CS.legal_connection_delta before delta after)
      (ensures client_received before after fin)
