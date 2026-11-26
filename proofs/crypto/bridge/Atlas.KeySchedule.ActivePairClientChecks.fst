module Atlas.KeySchedule.ActivePairClientChecks

module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Cert = Atlas.KeySchedule.ClientCertificate
module Sig = Atlas.KeySchedule.ClientSignature
module Chain = Atlas.KeySchedule.ActiveClientChainStep
module CV = Atlas.KeySchedule.ActiveClientCVStep
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module Enc = Atlas.KeySchedule.Encoding
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module X = TLS13.X509.Spec
module Sem = TLS13.Wire.Semantics
module T = TLS13.Types
module View = Atlas.KeySchedule.ActivePairReceiveState

#set-options "--z3rlimit 10"

let chain (st:CS.connection_state{st.cs_model.model_config.config_role == CS.ClientEndpoint})
  (capacity:nat) (a:Auth.state{a == Auth.project st /\ Auth.certificate_consistent a})
  (verify:Cert.verifier{let cfg = st.cs_model.model_config in
    Cert.realizes Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
      cfg.config_validation_time.seconds_since_epoch capacity verify}) :
  Lemma (Auth.certificate_decision verify a <==> Chain.checked st capacity) =
  let cfg = st.cs_model.model_config in let hs = st.cs_model.model_handshake in
  match hs.hs_certificate with
  | None -> (match hs.hs_buffers.hb_certificate_leaf_der with | None | Some _ -> ())
  | Some cert ->
    Cert.bounds cert;
    let entries = Sem.certificate_entries cert in
    Cert.correspondence Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
      cfg.config_validation_time.seconds_since_epoch capacity verify entries;
    match entries,hs.hs_buffers.hb_certificate_leaf_der with
    | first::_,Some leaf -> Enc.bytes_inverse first; Enc.bytes_inverse leaf
    | _,_ -> ()

type local = x:EP.local{EP.synchronized x /\ Reach.connection_state_consistent x.conn /\
  (match x.pc with | EP.Client (K.Tick _) -> True | _ -> False)}

let validated_view (pre:View.projection) (ok:bool) =
  if ok then {pre with meta={pre.meta with control=CS.ControlHandshaking CS.HsCertificateValidated;peer_validated=true}} else pre

let verified_view (pre:View.projection) (ok:bool) =
  if ok then {pre with meta={pre.meta with control=CS.ControlHandshaking CS.HsCertificateVerifyVerified}} else pre

let validate (x:local) (hist:RT.trace)
  (network:B.bytes{Client.local_action_enabled x.conn (B.length network) 0 CT.LocalValidateCertificate})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) (available cap:nat)
  (a:Auth.state{a == Auth.project x.conn /\ Auth.certificate_consistent a})
  (verify:Cert.verifier{let cfg = x.conn.cs_model.model_config in
    Cert.realizes Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
      cfg.config_validation_time.seconds_since_epoch capacity verify}) :
  Lemma (let q = EP.client_chain x hist network capacity available cap in let ok = Auth.certificate_decision verify a in
    q.outcome == (if ok then N.Running else N.Failure) /\
    View.view q.local'.conn == validated_view (View.view x.conn) ok /\
    Auth.project q.local'.conn == Auth.certificate_advance x.conn.cs_model.model_config.config_server_name a ok) =
  chain x.conn capacity a verify;
  if Auth.certificate_decision verify a then (
    let cfg = x.conn.cs_model.model_config in let hs = x.conn.cs_model.model_handshake in
    let chain = Sem.certificate_entries (Some?.v hs.hs_certificate) in
    TLS13.X509.Spec.Def.validate_chain_def cfg.config_server_name cfg.config_validation_time cfg.config_trust_store chain;
    match chain with | [] -> false_elim () | leaf::_ -> Enc.bytes_inverse leaf; Enc.bytes_inverse (Some?.v hs.hs_buffers.hb_certificate_leaf_der))

module Origin = Atlas.KeySchedule.ActiveClientOrigin
module Prefix = Atlas.KeySchedule.ActivePrefix
module Raw = TLS13.Crypto.RawKey

let pinned (leaf:B.bytes) (verify:Sig.verifier) (a:Auth.state) =
  match a.signature,a.verify_input with
  | Some v,Some input -> Sem.certificateVerify_scheme v = T.Ecdsa_secp256r1_sha256 &&
      verify (Enc.from_bytes leaf) input (Enc.from_bytes (Sem.certificateVerify_signature_bytes v))
  | _,_ -> false

let protected_cv (x:local) (hist:RT.trace)
  (network:B.bytes{Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyCertificateSignature})
  (available cap:nat) (a:Auth.state{a == Auth.project x.conn}) (point:N.point)
  (leaf:B.bytes{C.certificate_raw_public_key leaf == Some (Raw.RawP256 point)})
  (verify:Sig.verifier{Sig.realizes (B.length leaf) 130 Prefix.signature_limit verify}) :
  Lemma (requires forall peer. Origin.validated x.conn.cs_model.model_config peer ==>
      C.certificate_raw_public_key peer.X.leaf_public_key == Some (Raw.RawP256 point))
    (ensures (let hs = x.conn.cs_model.model_handshake in
      C.credential_signature_scheme (Some?.v hs.hs_validated_peer).X.leaf_public_key == T.Ecdsa_secp256r1_sha256 /\
      (let q = EP.client_p256_cv x hist network available cap in let ok = pinned leaf verify a in
       q.outcome == (if ok then N.Running else N.Failure) /\
       View.view q.local'.conn == verified_view (View.view x.conn) ok /\
       Auth.project q.local'.conn == Auth.signature_advance a ok))) =
  let st = x.conn in let hs = st.cs_model.model_handshake in
  Origin.reachable st;
  let peer = Some?.v hs.hs_validated_peer in let v = Some?.v hs.hs_certificate_verify in
  let msg = Some?.v hs.hs_buffers.hb_certificate_verify_input in let sigbytes = Sem.certificateVerify_signature_bytes v in
  assert (Origin.validated st.cs_model.model_config peer);
  C.lemma_credential_signature_scheme_def peer.leaf_public_key;
  if Sem.certificateVerify_scheme v = T.Ecdsa_secp256r1_sha256 then (
    assert (B.length msg == 130);
    Sig.correspondence (B.length leaf) 130 Prefix.signature_limit verify leaf msg sigbytes;
    C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 peer.leaf_public_key msg sigbytes;
    C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 leaf msg sigbytes)

let check_chain (verify:Cert.verifier) (pre:View.projection) =
  match pre.evidence.certificate with
  | None -> false
  | Some cert -> verify (Cert.encode_chain (Sem.certificate_entries cert))

let chain_exact (x:local) (hist:RT.trace)
  (network:B.bytes{Client.local_action_enabled x.conn (B.length network) 0 CT.LocalValidateCertificate})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) (available cap:nat)
  (verify:Cert.verifier{let cfg = x.conn.cs_model.model_config in
    Cert.realizes Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
      cfg.config_validation_time.seconds_since_epoch capacity verify}) :
  Lemma (let pre = View.view x.conn in let ok = check_chain verify pre in
    let q = EP.client_chain x hist network capacity available cap in
    q.outcome == (if ok then N.Running else N.Failure) /\ View.view q.local'.conn == validated_view pre ok) =
  Origin.reachable x.conn;
  let a = Auth.project x.conn in let cert = Some?.v a.certificate in
  (match Sem.certificate_entries cert with | [] -> false_elim () | _::_ -> ());
  validate x hist network capacity available cap a verify

module TB = Atlas.KeySchedule.ActiveTranscriptBounds

let check_cv (leaf:B.bytes) (build:Prefix.cv_input TB.limit) (verify:Sig.verifier)
  (pre:View.projection{B.length pre.transcript <= TB.limit}) =
  match pre.evidence.signature with
  | None -> false
  | Some cv ->
    let signature = Sem.certificateVerify_signature_bytes cv in
    let n = 8 + B.length signature in
    Sem.certificateVerify_scheme cv = T.Ecdsa_secp256r1_sha256 && n <= B.length pre.transcript &&
    verify (Enc.from_bytes leaf) (Enc.from_bytes (build (B.take (B.length pre.transcript - n) pre.transcript)))
      (Enc.from_bytes signature)

let cv_exact (x:local) (hist:RT.trace)
  (network:B.bytes{Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyCertificateSignature})
  (available cap:nat) (point:N.point)
  (leaf:B.bytes{C.certificate_raw_public_key leaf == Some (Raw.RawP256 point)})
  (build:Prefix.cv_input TB.limit{forall t. build t == Prefix.input_spec t})
  (verify:Sig.verifier{Sig.realizes (B.length leaf) 130 Prefix.signature_limit verify}) :
  Lemma (requires B.length (View.view x.conn).transcript <= TB.limit /\
    (forall peer. Origin.validated x.conn.cs_model.model_config peer ==>
      C.certificate_raw_public_key peer.X.leaf_public_key == Some (Raw.RawP256 point)))
    (ensures (let hs = x.conn.cs_model.model_handshake in
      C.credential_signature_scheme (Some?.v hs.hs_validated_peer).X.leaf_public_key == T.Ecdsa_secp256r1_sha256 /\
      (let pre = View.view x.conn in let ok = check_cv leaf build verify pre in
       let q = EP.client_p256_cv x hist network available cap in
       q.outcome == (if ok then N.Running else N.Failure) /\ View.view q.local'.conn == verified_view pre ok))) =
  let st = x.conn in let hs = st.cs_model.model_handshake in
  Origin.reachable st;
  let cv = Some?.v hs.hs_certificate_verify in
  eliminate exists t. hs.hs_transcript == Origin.cv_transcript t cv /\
    hs.hs_buffers.hb_certificate_verify_input == Some (Prefix.input_spec t <: B.bytes) with (
    let wire = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.CertificateVerify cv) in
    TLS13.Impl.Server.Send.lemma_serialize_handshake_certificate_verify_len cv;
    FStar.Seq.Properties.append_slices t wire;
    assert (build t == Prefix.input_spec t);
    protected_cv x hist network available cap (Auth.project st) point leaf verify)

noeq type checks = {
  chain_verifier:Cert.verifier;
  credential:B.bytes;
  cv_input:Prefix.cv_input TB.limit;
  signature_verifier:Sig.verifier
}
