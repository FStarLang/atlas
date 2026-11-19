module Atlas.KeySchedule.ClientFlightAuthentication

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module Client = TLS13.Impl.Client
module CM = TLS13.Impl.ConnectionState.Model
module HH = TLS13.Impl.Handle.Handshake
module HL = TLS13.Impl.Handle.Local
module DW = TLS13.Impl.Parser.DecoderWF
module DR = TLS13.Impl.Client.DrainReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module X = TLS13.X509.Spec
module XD = TLS13.X509.Spec.Def
module Flight = Atlas.KeySchedule.ClientFlight
module Server = Atlas.KeySchedule.ServerFlight
module Send = TLS13.Impl.Server.Send
module Stream = Atlas.KeySchedule.ClientFlightStream
module Finished = Atlas.KeySchedule.ClientFinished
module Signature = Atlas.KeySchedule.ClientSignature
module Input = Atlas.KeySchedule.ClientInput
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription
module ReceiveBounds = Atlas.KeySchedule.ClientReceiveBounds

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let fresh flight st = ()

let scope flight st key_limit input_limit signature_limit =
  let input = Server.signing_input flight.Flight.certificate_chain flight.hello in
  assert (B.length input == 130)

private let protected (flight:Flight.server_flight) (before after:CS.connection_state)
  (response:CT.client_response) (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes)
  : Lemma
      (requires matches flight before /\ Flight.transcript flight before /\ Flight.message flight msg /\
        HH.protected_receive_result before after response msg consumed raw)
      (ensures matches flight after)
  =
  match msg with
  | M.EncryptedExtensions _ | M.Certificate _ | M.Finished _ -> ()
  | M.CertificateVerify _ ->
    if HH.protected_receive_ready before msg consumed then (
      assert (before.cs_model.model_handshake.hs_transcript ==
        B.append flight.hello (Server.unsigned flight.certificate_chain));
      let input = Server.signing_input flight.certificate_chain flight.hello in
      assert (input == TLS13.Handshake.Spec.certificate_verify_input
        (TLS13.Transcript.hash before.cs_model.model_handshake.hs_transcript))
    )
  | _ -> false_elim ()

private let direct (flight:Flight.server_flight) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes:B.bytes)
  : Lemma
      (requires matches flight before /\ Flight.transcript flight before /\
        Flight.input flight before bytes /\ Client.direct_execution before after response bytes)
      (ensures matches flight after)
  =
  match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
  | None -> ()
  | Some (count, _, pt) ->
    (match W.parse_tls_message T.Handshake pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       protected flight before after response.response msg
         (B.length pt.M.fragment) (Seq.slice bytes 0 count)
     | _ -> false_elim ())

private let network (flight:Flight.server_flight) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes old_network network old_app app:B.bytes)
  : Lemma
      (requires matches flight before /\ Flight.transcript flight before /\ Flight.input flight before bytes /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        DR.network before after response bytes old_network network old_app app)
      (ensures matches flight after)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> Client.coalesced_execution before middle response bytes old_network network old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
   | None -> () | Some _ -> ());
  assert (Client.direct_execution before middle response bytes);
  direct flight before middle response bytes;
  Flight.direct_empty before middle response bytes;
  Flight.empty_drain middle after

private let validated (flight:Flight.server_flight) (before:CS.connection_state) (peer:X.peer_identity)
  : Lemma
      (requires matches flight before /\ HL.validation_peer before == Some peer)
      (ensures matches flight (CM.validated_certificate_state before peer))
  =
  let cfg = before.cs_model.model_config in
  XD.validate_chain_def cfg.config_server_name cfg.config_validation_time cfg.config_trust_store
    [flight.certificate_chain];
  assert (peer.leaf_public_key == flight.certificate_chain)

private let verified (flight:Flight.server_flight) (before:CS.connection_state)
  (cv:TLS13.Wire.Generated.CertificateVerify.certificateVerify)
  : Lemma
      (requires matches flight before /\ before.cs_model.model_handshake.hs_certificate_verify == Some cv)
      (ensures matches flight (CM.verified_certificate_signature_state before cv))
  = ()

let step flight s =
  match s.HT.action with
  | HT.Local result _ _ ->
    if result.ready_local_processed then (
      assert (HL.installation_response s.before s.after result.ready_local_action.next_local_kind result.ready_local_resp);
      match result.ready_local_action.next_local_kind with
      | CT.LocalValidateCertificate ->
        if result.ready_local_resp.status = CT.StepOk then (
          let peer = Some?.v (HL.validation_peer s.before) in
          assert (s.after == CM.validated_certificate_state s.before peer);
          validated flight s.before peer
        )
      | CT.LocalVerifyCertificateSignature ->
        if result.ready_local_resp.status = CT.StepOk then (
          let cv = Some?.v s.before.cs_model.model_handshake.hs_certificate_verify in
          assert (s.after == CM.verified_certificate_signature_state s.before cv);
          verified flight s.before cv
        )
        else assert (s.after == CM.local_fail_state s.before CM.tls_unexpected_message_error)
      | _ -> false_elim ()
    )
  | HT.Drained -> Flight.empty_drain s.before s.after
  | HT.Network old_network network_bytes old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       network flight s.before s.after input.buffered_network_read.network_read_buffer_resp
         (BN.result_input input) old_network network_bytes old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec journal flight alg traffic initial before after history final_history steps
  key_limit input_limit signature_limit =
  match steps with
  | [] -> ()
  | first::rest ->
    if Finished.receiving_control before then (
      if Signature.ready (Input.structural before) before.CS.cs_model.model_handshake.hs_certificate_verify_verified
      then scope flight before key_limit input_limit signature_limit;
      Stream.step_state flight alg traffic initial first;
      step flight first;
      journal flight alg traffic initial first.after after history final_history rest
        key_limit input_limit signature_limit
    )

let completion flight alg traffic initial before after history final_history steps fuel last
  key_limit input_limit signature_limit =
  journal flight alg traffic initial before after history final_history steps key_limit input_limit signature_limit;
  ReceiveBounds.journal flight alg traffic initial before after history final_history steps
    key_limit input_limit signature_limit;
  Stream.receive_workflow flight alg traffic initial before after history final_history steps fuel last;
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle ->
      Flight.completion_receipt flight before after history final_history steps fuel last middle /\
      Stream.read_alignment alg traffic middle /\ Stream.wire_alignment flight alg traffic initial middle) in
  if middle.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedVerified then
    Flight.finished_room flight middle;
  middle
