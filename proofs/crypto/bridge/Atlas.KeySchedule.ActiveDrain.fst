module Atlas.KeySchedule.ActiveDrain

module A = Atlas.KeySchedule.ActiveClient
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module DR = TLS13.Impl.Client.DrainReplay
module M = TLS13.Messages
module ID = FStar.IndefiniteDescription
module Fin = TLS13.Wire.Generated.Finished
module H = TLS13.Handshake.Spec
module C = TLS13.Crypto.Spec
module W = TLS13.Wire.Spec
module DW = TLS13.Impl.Parser.DecoderWF
module T = TLS13.Types

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

// The tag is read from the native parser's pending prefix, not supplied by
// a peer. A completed drain may also do nothing or stop at a different stage.
let finished_tail (before after:CS.connection_state)
  : Lemma (requires DR.completed before after /\
      before.cs_model.model_control <> CS.ControlHandshaking CS.HsServerFinishedVerified /\
      after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
    (ensures exists (fin:Fin.finished) (n:nat).
      Client.pending_prefix before == Some (M.Finished fin,n) /\
      A.delivered before.cs_model after.cs_model (Client.pending_step before (M.Finished fin) n) (M.Finished fin) /\
      before.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified /\
      after.cs_model.model_handshake.hs_transcript == B.append before.cs_model.model_handshake.hs_transcript
        (W.serialize_handshake (M.Finished fin)) /\
      (match before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
       | None -> False | Some hs -> H.verify_finished hs.CS.traffic_secret
           (C.sha256 before.cs_model.model_handshake.hs_transcript) fin)) =
  assert (DR.accepted before after);
  let response = ID.indefinite_description_ghost CT.client_response (fun response ->
    DR.operation before after (Some response) /\ response.CT.status == CT.StepOk) in
  match Client.pending_prefix before with
  | None -> false_elim ()
  | Some (msg,n) ->
    let s = Client.pending_step before msg n in
    assert (CT.legal_delta before after (CS.ConnProtectedHandshake s) B.empty B.empty);
    match msg with
    | M.Finished fin ->
      assert (A.delivered before.cs_model after.cs_model s msg);
      (match CS.step_handshake_message before.cs_model TLS13.ConnectionLog.Received msg with
       | None -> false_elim ()
       | Some plain -> A.accepts_finished before.cs_model plain fin)
    | M.Certificate _ | M.CertificateVerify _ -> ()
    | _ -> false_elim ()

// Lift the reassembly branch of the public network contract through the
// drain. Even if the newly consumed bytes finish a pending message, the
// buffering step itself is not a Finished receipt.
let reassembled (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input old_net net old_app app fragment:B.bytes) (count:nat)
  : Lemma (requires DR.network before after response input old_net net old_app app /\
      DW.buffered_plaintext before.cs_model.model_record.record_read input ==
        Some (count,true,{M.content_type=T.Handshake; M.fragment=fragment}) /\
      None? (W.parse_tls_message T.Handshake fragment) /\
      (match W.parse_handshake fragment with
       | Some (msg,n) -> ~(Client.protected_head_ready before msg n) | None -> True) /\
      Client.protected_buffer_ready before fragment /\
      before.cs_model.model_control <> CS.ControlHandshaking CS.HsServerFinishedVerified /\
      after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
    (ensures exists (middle:CS.connection_state) (fin:Fin.finished) (n:nat).
      middle.cs_model == CS.step_protected_handshake_buffer before.cs_model (Client.buffer_step fragment) /\
      Client.pending_prefix middle == Some (M.Finished fin,n) /\
      A.delivered middle.cs_model after.cs_model (Client.pending_step middle (M.Finished fin) n) (M.Finished fin) /\
      after.cs_model.model_handshake.hs_transcript == B.append before.cs_model.model_handshake.hs_transcript
        (W.serialize_handshake (M.Finished fin)) /\
      (match before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
       | None -> False | Some hs -> H.verify_finished hs.CS.traffic_secret
           (C.sha256 before.cs_model.model_handshake.hs_transcript) fin)) =
  let middle = ID.indefinite_description_ghost CS.connection_state (fun mid ->
    Client.coalesced_execution before mid response input old_net net old_app app /\ DR.completed mid after) in
  (match W.parse_handshake fragment with | Some _ | None -> ());
  let s = Client.buffer_step fragment in
  assert (Client.coalesced_protected_response before middle response input old_net net old_app app count s);
  assert (middle.cs_model == CS.step_protected_handshake_buffer before.cs_model s);
  finished_tail middle after
