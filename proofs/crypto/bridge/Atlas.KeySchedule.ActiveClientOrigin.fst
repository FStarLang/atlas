module Atlas.KeySchedule.ActiveClientOrigin

open TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec
module A = Atlas.KeySchedule.ActivePrefix
module Reach = TLS13.Spec.StateMachine.Reachability
module RTC = FStar.ReflexiveTransitiveClosure
module ID = FStar.IndefiniteDescription
module CV = TLS13.Wire.Generated.CertificateVerify
module Fin = TLS13.Wire.Generated.Finished
module G = Atlas.KeySchedule.ActiveAgreement
module Keys = Atlas.KeySchedule.Reachable
module DH = Atlas.KeySchedule.SelectedX25519
module AC = Atlas.KeySchedule.ActiveClient
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Ledger = Atlas.KeySchedule.ActiveLedger

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let validated (cfg:connection_config) (peer:X.peer_identity) : prop =
  exists chain. X.validate_chain cfg.config_server_name cfg.config_validation_time
    cfg.config_trust_store chain == Some peer

let signature (peer:X.peer_identity) (t:B.bytes) (cv:CV.certificateVerify) : prop =
  C.verify_signature (Sem.certificateVerify_scheme cv) peer.X.leaf_public_key
    (A.input_spec t) (Sem.certificateVerify_signature_bytes cv)

let cv_transcript (t:B.bytes) (cv:CV.certificateVerify) : GTot B.bytes =
  B.append t (W.serialize_handshake (M.CertificateVerify cv))

let origin (m:connection_model) : prop =
  let h = m.model_handshake in
  match m.model_control with
  | ControlNew | ControlHandshaking HsStarted | ControlHandshaking HsClientHelloSent
  | ControlHandshaking HsServerHelloReceived | ControlHandshaking HsEncryptedExtensionsReceived ->
    h.hs_validated_peer == None /\ not h.hs_certificate_verify_verified
  | ControlHandshaking HsServerFinishedReceived -> False
  | ControlHandshaking HsCertificateReceived ->
    h.hs_validated_peer == None /\ not h.hs_certificate_verify_verified /\
    (match h.hs_certificate with
     | Some cert -> (match Sem.certificate_entries cert with
       | leaf::_ -> h.hs_buffers.hb_certificate_leaf_der == Some leaf | [] -> False)
     | None -> False)
  | ControlHandshaking HsCertificateValidated ->
    not h.hs_certificate_verify_verified /\ (exists p. h.hs_validated_peer == Some p /\ validated m.model_config p)
  | ControlHandshaking HsCertificateVerifyReceived ->
    not h.hs_certificate_verify_verified /\
    (exists p t cv. h.hs_validated_peer == Some p /\ validated m.model_config p /\
      h.hs_certificate_verify == Some cv /\ h.hs_transcript == cv_transcript t cv /\
      h.hs_buffers.hb_certificate_verify_input == Some (A.input_spec t <: B.bytes))
  | ControlHandshaking HsCertificateVerifyVerified ->
    exists p t cv. h.hs_validated_peer == Some p /\ validated m.model_config p /\
      h.hs_certificate_verify == Some cv /\ h.hs_transcript == cv_transcript t cv /\ signature p t cv
  | ControlHandshaking HsServerFinishedVerified ->
    exists p t cv fin (traffic:traffic_key_material). h.hs_validated_peer == Some p /\ validated m.model_config p /\
      h.hs_certificate_verify == Some cv /\ signature p t cv /\ h.hs_server_finished == Some fin /\
      h.hs_keys.ks_server_handshake_traffic == Some traffic /\
      Some? h.hs_keys.ks_master_secret /\
      TLS13.Handshake.Spec.verify_finished traffic.traffic_secret (C.sha256 (cv_transcript t cv)) fin /\
      h.hs_transcript == B.append (cv_transcript t cv) (W.serialize_handshake (M.Finished fin))
  | _ -> True

private let handshake (m after:connection_model) (d:direction) (msg:M.handshake_msg)
  : Lemma (requires origin m /\ legal_handshake_message m d msg /\
      step_handshake_message m d msg == Some after) (ensures origin after) =
  match d,msg,m.model_control with
  | CL.Received,M.CertificateVerify cv,ControlHandshaking HsCertificateValidated ->
    let t = m.model_handshake.hs_transcript in
    let _ = A.input_spec t in
    assert (after.model_handshake.hs_buffers.hb_certificate_verify_input == Some (A.input_spec t <: B.bytes));
    assert (after.model_handshake.hs_transcript == cv_transcript t cv);
    (match m.model_handshake.hs_validated_peer with
     | None -> false_elim () | Some p ->
       assert (validated after.model_config p);
       assert (after.model_handshake.hs_validated_peer == Some p /\ after.model_handshake.hs_certificate_verify == Some cv))
  | CL.Received,M.Finished fin,ControlHandshaking HsCertificateVerifyVerified ->
    (match m.model_handshake.hs_keys.ks_master_secret,m.model_handshake.hs_keys.ks_server_handshake_traffic with
     | Some _,Some traffic ->
       assert (TLS13.Handshake.Spec.verify_finished traffic.traffic_secret
         (C.sha256 m.model_handshake.hs_transcript) fin)
     | _ -> false_elim ())
  | CL.Received,M.Finished _,ControlHandshaking HsServerFinishedSent ->
    (match m.model_handshake.hs_keys.ks_master_secret with | None | Some _ -> ())
  | CL.Sent,M.ClientHello _,ControlHandshaking HsStarted
  | CL.Received,M.ClientHello _,ControlHandshaking HsAwaitingClientHello
  | CL.Received,M.ServerHello _,ControlHandshaking HsClientHelloSent
  | CL.Sent,M.ServerHello _,ControlHandshaking HsClientHelloReceived
  | CL.Sent,M.EncryptedExtensions _,ControlHandshaking HsServerHelloSent
  | CL.Sent,M.Certificate _,ControlHandshaking HsServerEncryptedFlightSent
  | CL.Sent,M.CertificateVerify _,ControlHandshaking HsServerEncryptedFlightSent
  | CL.Sent,M.Finished _,ControlHandshaking HsServerEncryptedFlightSent
  | CL.Received,M.EncryptedExtensions _,ControlHandshaking HsServerHelloReceived
  | CL.Sent,M.Finished _,ControlHandshaking HsServerFinishedVerified
  | CL.Received,M.HelloRetryRequest,ControlHandshaking HsClientHelloSent -> ()
  | CL.Received,M.Certificate cert,ControlHandshaking HsEncryptedExtensionsReceived ->
    (match Sem.certificate_entries cert with | [] -> false_elim () | _::_ -> ())
  | _ -> false_elim ()
private let local (m after:connection_model) (e:local_event)
  : Lemma (requires origin m /\ legal_local_event m e /\ step_local_event m e == Some after)
    (ensures origin after) =
  match e,m.model_control with
  | LocalValidateCertificate p,ControlHandshaking HsCertificateReceived ->
    (match m.model_handshake.hs_certificate with
     | None -> false_elim () | Some cert ->
       assert (X.validate_chain m.model_config.config_server_name m.model_config.config_validation_time
         m.model_config.config_trust_store (Sem.certificate_entries cert) == Some p))
  | LocalVerifyCertificateSignature cv,ControlHandshaking HsCertificateVerifyReceived ->
    (match m.model_handshake.hs_validated_peer,m.model_handshake.hs_buffers.hb_certificate_verify_input with
     | Some p,Some input ->
       assert (C.verify_signature (Sem.certificateVerify_scheme cv) p.X.leaf_public_key input
         (Sem.certificateVerify_signature_bytes cv));
       assert (m.model_handshake.hs_certificate_verify == Some cv);
       let t = ID.indefinite_description_ghost B.bytes (fun t ->
         m.model_handshake.hs_transcript == cv_transcript t cv /\ input == (A.input_spec t <: B.bytes)) in
       assert (signature p t cv /\ validated after.model_config p)
     | _ -> false_elim ())
  | LocalVerifyFinished _,ControlHandshaking HsServerFinishedReceived -> false_elim ()
  | LocalStartHandshake _,ControlNew | LocalStartServer,ControlNew
  | LocalDeriveSharedSecret _,ControlHandshaking HsClientHelloReceived
  | LocalDeriveSharedSecret _,ControlHandshaking HsServerHelloReceived
  | LocalSelectServerParameters _,ControlHandshaking HsClientHelloReceived
  | LocalSignCertificateVerify _,ControlHandshaking HsServerEncryptedFlightSent
  | LocalVerifyClientFinished _,ControlHandshaking HsClientFinishedReceived
  | LocalDeliverApplicationData _,ControlApplicationData | LocalFail _,_ -> ()
  | LocalInstallTrafficKeys _,ControlHandshaking stage
  | LocalInstallTrafficKeysForRole _,ControlHandshaking stage ->
    (match stage with
     | HsCertificateValidated | HsCertificateVerifyReceived | HsCertificateVerifyVerified
     | HsServerFinishedVerified | HsServerFinishedReceived | _ -> ())
  | _ -> false_elim ()

private let event (m after:connection_model) (e:conn_event)
  : Lemma (requires origin m /\ legal_event m e /\ step_model m e == Some after)
    (ensures origin after) =
  match e with
  | ConnLocalEvent l -> local m after l
  | ConnNetworkEvent msg -> (match msg.message_value,m.model_control with
    | M.TlsHandshake hs,_ -> handshake m after msg.message_direction hs
    | M.TlsAlert a,_ -> (match a with | TLS13.Types.Close_notify | _ -> ())
    | M.TlsKeyUpdate _,ControlApplicationData -> (match msg.message_direction with | CL.Sent | CL.Received -> ())
    | M.TlsChangeCipherSpec,ControlHandshaking _ | M.TlsIgnoredPostHandshake _,ControlApplicationData
    | M.TlsApplicationData _,ControlApplicationData -> ()
    | _ -> false_elim ())
  | ConnProtectedHandshake s ->
    if s.protected_handshake_buffering then (
      assert (after == step_protected_handshake_buffer m s))
    else (
      match step_handshake_message m CL.Received s.protected_handshake_message with
      | None -> false_elim ()
      | Some plain ->
        handshake m plain CL.Received s.protected_handshake_message;
        if s.protected_handshake_head then ()
        else (match s.protected_handshake_message with | M.Finished _ | _ -> ()))

let reachable (st:connection_state)
  : Lemma (requires Reach.connection_state_consistent st) (ensures origin st.cs_model) =
  let p (x:connection_state) = origin x.cs_model in
  let single (x y:connection_state) : Lemma
    (p x /\ Reach.connection_state_single_step x y ==> p y) =
    if Reach.connection_state_single_step x y /\ p x then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      event x.cs_model y.cs_model d.delta_event) in
  FStar.Classical.forall_intro_2 single;
  RTC.stable_on_closure Reach.connection_state_single_step p ()

private let cancel (a b suffix:B.bytes)
  : Lemma (requires B.append a suffix == B.append b suffix) (ensures a == b) =
  FStar.Seq.Properties.append_slices a suffix;
  FStar.Seq.Properties.append_slices b suffix

// Only the accepted endpoint's own local snapshot and wire fields enter this
// interface. No certificate-check, signature-check or Finished-check suffix.
let agreement (st:connection_state) (l:G.local) (start:handshake_start)
  (leaf:B.bytes) (cv:CV.certificateVerify) (fin:Fin.finished) (xs:Ledger.ledger)
  (point:Atlas.KeySchedule.ActiveHandshake.point)
  : Lemma (requires (
    let m = st.cs_model in let h = m.model_handshake in
    Reach.connection_state_consistent st /\ m.model_control == ControlHandshaking HsServerFinishedVerified /\
    AC.binds_name m.model_config leaf /\
    C.certificate_raw_public_key leaf == Some (TLS13.Crypto.RawKey.RawP256 point) /\
    G.local_hellos l.messages /\ DH.client_snapshot st start l.messages.ch l.messages.sh l.seed l.shared /\
    h.hs_certificate_verify == Some cv /\ Sem.certificateVerify_scheme cv == TLS13.Types.Ecdsa_secp256r1_sha256 /\
    h.hs_server_finished == Some fin /\ h.hs_transcript == G.finished l.messages fin /\
    l.messages.cv_wire == W.serialize_handshake (M.CertificateVerify cv) /\ Ledger.legitimate xs))
    (ensures (
      let prior = Ledger.project point xs in
      G.evidence leaf (Sem.certificateVerify_signature_bytes cv) l fin prior /\
      (G.Agreement? (G.classify l prior) ==>
       Atlas.KeySchedule.ActiveHandshake.found Atlas.KeySchedule.ActiveHandshake.Server
         (G.observation point l fin) (Ledger.productions xs)))) =
  let m = st.cs_model in let h = m.model_handshake in
  reachable st;
  match h.hs_validated_peer,h.hs_keys.ks_server_handshake_traffic with
  | Some peer,Some traffic ->
    let t = ID.indefinite_description_ghost B.bytes (fun t ->
      signature peer t cv /\
      TLS13.Handshake.Spec.verify_finished traffic.traffic_secret (C.sha256 (cv_transcript t cv)) fin /\
      h.hs_transcript == B.append (cv_transcript t cv) (W.serialize_handshake (M.Finished fin))) in
    cancel (cv_transcript t cv) (G.pre_finished l.messages) (W.serialize_handshake (M.Finished fin));
    cancel t (G.prefix l.messages) l.messages.cv_wire;
    assert (validated m.model_config peer);
    assert (C.certificate_raw_public_key peer.X.leaf_public_key == C.certificate_raw_public_key leaf);
    C.lemma_verify_signature_def TLS13.Types.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key (A.input_spec t)
      (Sem.certificateVerify_signature_bytes cv);
    C.lemma_verify_signature_def TLS13.Types.Ecdsa_secp256r1_sha256 leaf (A.input_spec t)
      (Sem.certificateVerify_signature_bytes cv);
    DH.client st start l.messages.ch l.messages.sh l.seed l.messages.server_public l.shared;
    assert (Corr.transcript_checkpoint_bytes Id.TH_SH h == Some (G.hellos l.messages));
    Keys.server_handshake_material st l.shared (G.hellos l.messages) traffic;
    Ledger.classify point xs leaf (Sem.certificateVerify_signature_bytes cv) l fin
  | _ -> false_elim ()

// Authenticate the prefix before specializing the negotiated group.
let signed_prefix (st:connection_state) (cred:Atlas.KeySchedule.ActiveHandshake.credential)
  : Ghost (B.bytes & CV.certificateVerify)
    (requires Reach.connection_state_consistent st /\ st.cs_model.model_config.config_role == ClientEndpoint /\
      st.cs_model.model_control == ControlHandshaking HsServerFinishedVerified /\
      AC.binds_name st.cs_model.model_config cred.identity)
    (ensures fun (t,cv) ->
      let h = st.cs_model.model_handshake in
      h.hs_certificate_verify == Some cv /\ Sem.certificateVerify_scheme cv == TLS13.Types.Ecdsa_secp256r1_sha256 /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV h == Some t /\
      C.verify_signature TLS13.Types.Ecdsa_secp256r1_sha256 cred.identity (A.input_spec t)
        (Sem.certificateVerify_signature_bytes cv)) =
  let m = st.cs_model in let h = m.model_handshake in
  reachable st;
  TLS13.ConnectionState.Lemmas.lemma_accepted_client_checkpoint st;
  match h.hs_validated_peer,h.hs_certificate_verify,h.hs_server_finished with
  | Some peer,Some cv,Some fin ->
    let t = ID.indefinite_description_ghost B.bytes (fun t ->
      signature peer t cv /\
      h.hs_transcript == B.append (cv_transcript t cv) (W.serialize_handshake (M.Finished fin))) in
    let scheme = Sem.certificateVerify_scheme cv in
    let sigbytes = Sem.certificateVerify_signature_bytes cv in
    C.lemma_verify_signature_def scheme peer.X.leaf_public_key (A.input_spec t) sigbytes;
    C.lemma_verify_signature_def scheme cred.identity (A.input_spec t) sigbytes;
    assert (C.certificate_raw_public_key peer.X.leaf_public_key == C.certificate_raw_public_key cred.identity);
    (match scheme with | TLS13.Types.Ecdsa_secp256r1_sha256 -> () | _ -> false_elim ());
    let pre = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_before_CV h) in
    cancel (cv_transcript t cv) (cv_transcript pre cv) (W.serialize_handshake (M.Finished fin));
    cancel t pre (W.serialize_handshake (M.CertificateVerify cv));
    t,cv
  | _ -> false_elim ()

// Parse the authenticated checkpoint without assuming either endpoint's group.
let checkpoint_hellos (st:connection_state) (t:B.bytes)
  (ch:TLS13.Wire.Generated.ClientHello.clientHello)
  (sh:TLS13.Wire.Generated.ServerHello.serverHello)
  : Lemma (requires (
      let h = st.cs_model.model_handshake in
      h.hs_client_hello == Some ch /\ h.hs_server_hello == Some sh /\
      Atlas.KeySchedule.Checkpoints.parseback (M.ClientHello ch) /\
      Atlas.KeySchedule.Checkpoints.parseback (M.ServerHello sh) /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV h == Some t))
    (ensures Atlas.KeySchedule.Transcript.hellos t == Some (ch,sh)) =
  let h = st.cs_model.model_handshake in
  match h.hs_encrypted_extensions,h.hs_certificate with
  | Some ee, Some cert ->
    let hello = B.append (W.serialize_handshake (M.ClientHello ch)) (W.serialize_handshake (M.ServerHello sh)) in
    let e = W.serialize_handshake (M.EncryptedExtensions ee) in
    let c = W.serialize_handshake (M.Certificate cert) in
    FStar.Seq.append_assoc hello e c;
    Atlas.KeySchedule.Checkpoints.hello_prefix ch sh (B.append e c)
  | _ -> false_elim ()

// The certificate flight and its byte boundaries are recovered, not supplied.
let accepted_flight (st:connection_state) (start:handshake_start)
  (ch:TLS13.Wire.Generated.ClientHello.clientHello)
  (sh:TLS13.Wire.Generated.ServerHello.serverHello)
  (seed:C.x25519_private) (shared:C.secret) (server_public:C.x25519_public)
  (suite:TLS13.Types.cipher_suite) (cred:Atlas.KeySchedule.ActiveHandshake.credential)
  (xs:Ledger.ledger)
  : Ghost (G.local & Fin.finished)
    (requires (
      let m = st.cs_model in let h = m.model_handshake in
      Reach.connection_state_consistent st /\ m.model_control == ControlHandshaking HsServerFinishedVerified /\
      DH.client_snapshot st start ch sh seed shared /\
      Atlas.KeySchedule.Checkpoints.parseback (M.ClientHello ch) /\
      Atlas.KeySchedule.Transcript.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      Sem.serverHello_cipher_suite sh == Some suite /\ server_hello_kex sh == Some (| C.KexX25519,server_public |) /\
      AC.binds_name m.model_config cred.identity /\ Ledger.legitimate xs))
    (ensures fun (l,fin) ->
      let h = st.cs_model.model_handshake in
      l.messages.ch == ch /\ l.messages.sh == sh /\ l.messages.suite == suite /\
      l.seed == seed /\ l.shared == shared /\ G.client l /\
      h.hs_server_finished == Some fin /\ h.hs_transcript == G.finished l.messages fin /\
      (exists cv. h.hs_certificate_verify == Some cv /\
        G.evidence cred.identity (Sem.certificateVerify_signature_bytes cv) l fin
          (Ledger.project cred.verification_point xs)) /\
      (G.Agreement? (G.classify l (Ledger.project cred.verification_point xs)) ==>
        Atlas.KeySchedule.ActiveHandshake.found Atlas.KeySchedule.ActiveHandshake.Server
          (G.observation cred.verification_point l fin) (Ledger.productions xs))) =
  let h = st.cs_model.model_handshake in
  TLS13.ConnectionState.Lemmas.lemma_accepted_client_checkpoint st;
  let _ = signed_prefix st cred in
  DH.client st start ch sh seed server_public shared;
  Atlas.KeySchedule.Checkpoints.supported_server sh server_public;
  match h.hs_encrypted_extensions,h.hs_certificate,h.hs_certificate_verify,h.hs_server_finished with
  | Some ee, Some cert, Some cv, Some fin ->
    let e = W.serialize_handshake (M.EncryptedExtensions ee) in
    let c = W.serialize_handshake (M.Certificate cert) in
    let f = {G.ch=ch; sh=sh; suite=suite; through_cert_suffix=B.append e c;
      cv_wire=W.serialize_handshake (M.CertificateVerify cv);
      client_public=C.x25519_public_from_private seed; server_public=server_public} in
    let l = {G.messages=f; seed=seed; shared=shared} in
    FStar.Seq.append_assoc (G.hellos f) e c;
    agreement st l start cred.identity cv fin xs cred.verification_point;
    l,fin
  | _ -> false_elim ()
