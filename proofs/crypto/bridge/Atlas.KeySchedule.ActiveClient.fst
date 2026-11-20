module Atlas.KeySchedule.ActiveClient

module A = Atlas.KeySchedule.ActivePrefix
module G = Atlas.KeySchedule.ActiveAgreement
module V = Atlas.KeySchedule.ClientSignature
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module X = TLS13.X509.Spec
module M = TLS13.Messages
module H = TLS13.Handshake.Spec
module K = TLS13.Keys
module T = TLS13.Types
module W = TLS13.Wire.Spec
module Sem = TLS13.Wire.Semantics
module CV = TLS13.Wire.Generated.CertificateVerify
module Fin = TLS13.Wire.Generated.Finished
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Keys = Atlas.KeySchedule.Reachable
module X25519 = Atlas.KeySchedule.SelectedX25519

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

// Setup premise on issuance/validation, never on a session transcript.
let binds_name (cfg:CS.connection_config) (protected_leaf:B.bytes) : prop =
  forall chain peer.
    X.validate_chain cfg.config_server_name cfg.config_validation_time
      cfg.config_trust_store chain == Some peer ==>
    C.certificate_raw_public_key peer.X.leaf_public_key == C.certificate_raw_public_key protected_leaf

let authorized (before checked:CS.connection_model) (peer:X.peer_identity) (protected_leaf:B.bytes)
  : Lemma
    (requires before.model_control == CS.ControlHandshaking CS.HsCertificateReceived /\
      binds_name before.model_config protected_leaf /\
      CS.legal_local_event before (CS.LocalValidateCertificate peer) /\
      CS.step_local_event before (CS.LocalValidateCertificate peer) == Some checked)
    (ensures checked.model_control == CS.ControlHandshaking CS.HsCertificateValidated /\
      checked.model_handshake.hs_validated_peer == Some peer /\
      C.certificate_raw_public_key peer.X.leaf_public_key == C.certificate_raw_public_key protected_leaf)
  = match before.model_handshake.hs_certificate with | None -> () | Some _ -> ()

// No server flight parameter. Read the transcript before appending the
// adversarial CV; the local verification guard uses the saved input.
let verified_prefix (limit:nat) (input:A.cv_input limit{forall t. input t == A.input_spec t})
  (protected_leaf:B.bytes) (verify:V.verifier{V.realizes (B.length protected_leaf) 130 M.signature_max_len verify})
  (before received:CS.connection_model) (peer:X.peer_identity)
  (cv:CV.certificateVerify) (t:A.transcript limit) (sigbytes:A.sig_bytes)
  : Lemma
    (requires before.model_control == CS.ControlHandshaking CS.HsCertificateValidated /\
      before.model_handshake.hs_transcript == t /\ before.model_handshake.hs_validated_peer == Some peer /\
      C.certificate_raw_public_key peer.X.leaf_public_key == C.certificate_raw_public_key protected_leaf /\
      CS.step_handshake_message before CL.Received (M.CertificateVerify cv) == Some received /\
      CS.legal_local_event received (CS.LocalVerifyCertificateSignature cv) /\
      Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 /\
      Sem.certificateVerify_signature_bytes cv == sigbytes)
    (ensures A.valid input protected_leaf verify (t,sigbytes) /\
      received.model_handshake.hs_transcript == B.append t (W.serialize_handshake (M.CertificateVerify cv))) =
  let msg = input t in
  assert (received.model_handshake.hs_buffers.hb_certificate_verify_input == Some msg);
  assert (C.verify_signature T.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key msg sigbytes);
  C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key msg sigbytes;
  C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 protected_leaf msg sigbytes;
  V.correspondence (B.length protected_leaf) 130 M.signature_max_len verify protected_leaf msg sigbytes

let accepts_finished (before after:CS.connection_model) (fin:Fin.finished)
  : Lemma
    (requires before.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified /\
      CS.legal_handshake_message before CL.Received (M.Finished fin) /\
      CS.step_handshake_message before CL.Received (M.Finished fin) == Some after)
    (ensures after.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      after.model_handshake.hs_server_finished_verified /\
      after.model_handshake.hs_transcript ==
        B.append before.model_handshake.hs_transcript (W.serialize_handshake (M.Finished fin)) /\
      (match before.model_handshake.hs_keys.ks_server_handshake_traffic,
             before.model_handshake.hs_keys.ks_master_secret,
             after.model_handshake.hs_keys.ks_server_application_traffic with
       | Some hs, Some ms, Some app ->
         H.verify_finished hs.CS.traffic_secret (C.sha256 before.model_handshake.hs_transcript) fin /\
         app.CS.traffic_secret == K.server_application_traffic_secret ms (C.sha256 after.model_handshake.hs_transcript)
       | _,_,_ -> False)) =
  match before.model_handshake.hs_keys.ks_server_handshake_traffic,
        before.model_handshake.hs_keys.ks_master_secret with
  | Some _, Some _ -> ()
  | _,_ -> ()

// Project precisely the fields used for authentication. Fragment reassembly
// may change pending bytes, parse offsets and record sequence numbers.
let auth_view (m:CS.connection_model) =
  let h = m.model_handshake in
  (m.model_control, h.hs_transcript, h.hs_validated_peer, h.hs_certificate_verify,
   h.hs_buffers.hb_certificate_verify_input, h.hs_keys, h.hs_server_finished_verified)

let rec buffered (m:CS.connection_model) (steps:list CS.protected_handshake_step)
  : GTot CS.connection_model (decreases steps) =
  match steps with
  | [] -> m
  | s::rest -> buffered (CS.step_protected_handshake_buffer m s) rest

let rec buffering_frames (m:CS.connection_model) (steps:list CS.protected_handshake_step)
  : Lemma (auth_view (buffered m steps) == auth_view m) (decreases steps) =
  match steps with
  | [] -> ()
  | s::rest -> buffering_frames (CS.step_protected_handshake_buffer m s) rest

let delivered (m after:CS.connection_model) (s:CS.protected_handshake_step) (msg:M.handshake_msg) : prop =
  not s.protected_handshake_buffering /\ s.protected_handshake_message == msg /\
  CS.legal_protected_handshake_step m s /\ CS.step_protected_handshake m s == Some after

private let project_delivery (m after:CS.connection_model) (s:CS.protected_handshake_step) (msg:M.handshake_msg)
  : Ghost CS.connection_model
    (requires delivered m after s msg)
    (ensures fun plain ->
      CS.legal_handshake_message m CL.Received msg /\
      CS.step_handshake_message m CL.Received msg == Some plain /\ auth_view plain == auth_view after) =
  match CS.step_handshake_message m CL.Received msg with
  | None -> false_elim ()
  | Some plain ->
    if s.protected_handshake_head then plain
    else (match msg with | M.Finished _ -> plain | _ -> plain)

// Neither peer delivery, successful writes nor a matching server is required.
let handshake (leaf:B.bytes) (c:G.local) (prior:list G.production)
  (cert validated cvread accepted:CS.connection_model) (st:CS.connection_state)
  (start:CS.handshake_start) (peer:X.peer_identity)
  (cv:CV.certificateVerify) (fin:Fin.finished)
  (before_cv before_fin:list CS.protected_handshake_step)
  (rcv rfin:CS.protected_handshake_step)
  : Lemma (requires
    G.local_hellos c.messages /\ Reach.connection_state_consistent st /\
    X25519.client_snapshot st start c.messages.ch c.messages.sh c.seed c.shared /\
    Corr.transcript_checkpoint_bytes Id.TH_SH st.cs_model.model_handshake == Some (G.hellos c.messages) /\
    G.legitimate prior /\ binds_name cert.model_config leaf /\
    cert.model_control == CS.ControlHandshaking CS.HsCertificateReceived /\
    CS.legal_local_event cert (CS.LocalValidateCertificate peer) /\
    CS.step_local_event cert (CS.LocalValidateCertificate peer) == Some validated /\
    validated.model_handshake.hs_transcript == G.prefix c.messages /\
    c.messages.cv_wire == W.serialize_handshake (M.CertificateVerify cv) /\
    Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 /\
    delivered (buffered validated before_cv) cvread rcv (M.CertificateVerify cv) /\
    CS.legal_local_event cvread (CS.LocalVerifyCertificateSignature cv) /\
    CS.step_local_event cvread (CS.LocalVerifyCertificateSignature cv) == Some st.cs_model /\
    delivered (buffered st.cs_model before_fin) accepted rfin (M.Finished fin))
    (ensures
      accepted.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      accepted.model_handshake.hs_transcript == G.finished c.messages fin /\
      (match accepted.model_handshake.hs_keys.ks_server_application_traffic with
       | Some app -> app.CS.traffic_secret == snd (G.app c fin) | None -> False) /\
      G.evidence leaf (Sem.certificateVerify_signature_bytes cv) c fin prior) =
  let checked = st.cs_model in
  X25519.client st start c.messages.ch c.messages.sh c.seed c.messages.server_public c.shared;
  Keys.base_secrets st c.shared;
  authorized cert validated peer leaf;
  buffering_frames validated before_cv;
  let m = buffered validated before_cv in
  let plain = project_delivery m cvread rcv (M.CertificateVerify cv) in
  let t = G.prefix c.messages in
  let sigbytes = Sem.certificateVerify_signature_bytes cv in
  assert (cvread.model_handshake.hs_buffers.hb_certificate_verify_input == Some (A.input_spec t));
  assert (C.verify_signature T.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key (A.input_spec t) sigbytes);
  C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key (A.input_spec t) sigbytes;
  C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 leaf (A.input_spec t) sigbytes;
  assert (checked.model_handshake.hs_transcript == G.pre_finished c.messages);
  buffering_frames checked before_fin;
  let m' = buffered checked before_fin in
  let plain' = project_delivery m' accepted rfin (M.Finished fin) in
  accepts_finished m' plain' fin;
  match checked.model_handshake.hs_keys.ks_server_handshake_traffic with
  | None -> false_elim ()
  | Some traffic ->
    Keys.server_handshake_material st c.shared (G.hellos c.messages) traffic;
    G.authentication leaf sigbytes c fin prior
