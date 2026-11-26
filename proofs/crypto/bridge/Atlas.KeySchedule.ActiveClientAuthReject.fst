module Atlas.KeySchedule.ActiveClientAuthReject

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module DS = TLS13.Impl.Client.Driver.State
module K = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module T = TLS13.Types
module Crypto = TLS13.Crypto.Spec
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec

type check = | Chain | Signature
let kind = function Chain -> CT.LocalValidateCertificate | Signature -> CT.LocalVerifyCertificateSignature
let action (c:check) = {CT.next_local_ready=true; next_local_kind=kind c;
  next_local_payload=(if Chain? c then CT.LocalPayloadCertificatePublicKey else CT.LocalPayloadNone)}

let rejected (c:check) (st:CS.connection_state) (capacity:nat) : prop =
  let hs = st.cs_model.model_handshake in
  match c with
  | Chain -> (match hs.hs_buffers.hb_certificate_leaf_der with | None -> False
    | Some leaf -> B.length leaf > capacity \/ not (AT.certificate_decision st (B.length leaf)))
  | Signature -> (match hs.hs_validated_peer, hs.hs_certificate_verify, hs.hs_buffers.hb_certificate_verify_input with
    | Some peer, Some cv, Some input ->
      Crypto.credential_signature_scheme peer.X.leaf_public_key == T.Ecdsa_secp256r1_sha256 /\
      not (Crypto.verify_signature (Sem.certificateVerify_scheme cv) peer.X.leaf_public_key input
        (Sem.certificateVerify_signature_bytes cv))
    | _,_,_ -> False)

let wrong_scheme (key input signature:B.bytes) (scheme:T.signature_scheme) :
  Lemma (requires Crypto.credential_signature_scheme key == T.Ecdsa_secp256r1_sha256 /\
    scheme <> T.Ecdsa_secp256r1_sha256)
    (ensures not (Crypto.verify_signature scheme key input signature)) =
  Crypto.lemma_credential_signature_scheme_def key;
  Crypto.lemma_verify_signature_def scheme key input signature;
  match Crypto.certificate_raw_public_key key with
  | Some (TLS13.Crypto.RawKey.RawP256 _) -> (match scheme with | T.Ecdsa_secp256r1_sha256 -> false_elim () | _ -> ())
  | _ -> false_elim ()

let step (c:check) (st:CS.connection_state) (h:RT.trace) (network:B.bytes) : H.step =
  let resp = {CT.status=CT.NeedMoreInput; network_out_len=0sz; app_out_len=0sz} in
  let local = {DS.ready_local_action=action c; ready_local_processed=false; ready_local_resp=resp; ready_local_written=0sz} in
  {H.before=st;after=st;history=h;final_history=h;action=H.Local local network B.empty}

let selected (c:check) (st:CS.connection_state) (network:B.bytes)
  : Lemma (requires C.local_action_enabled st (B.length network) 0 (kind c))
    (ensures C.next_local_action_exact st (B.length network) 0 (action c)) =
  let one (k:CT.local_event_kind) : Lemma
    (C.local_action_enabled st (B.length network) 0 k ==> k == kind c) =
    match k with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
      | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
      | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
      | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
      | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
      | CT.LocalFail | CT.LocalProcessPendingHandshake -> (match c with | Chain | Signature -> ()) in
  FStar.Classical.forall_intro one;
  match c with | Chain | Signature -> ()

let generates (c:check) (st:CS.connection_state) (h:RT.trace) (network:B.bytes) (capacity:nat) (fuel:pos)
  : Lemma (requires C.local_action_enabled st (B.length network) 0 (kind c) /\ rejected c st capacity)
    (ensures (let s = step c st h network in H.valid s /\ H.certificate_checks capacity [s] /\
      K.advance (K.Tick fuel) s == Some (K.Stop DS.DriverWorkflowStepFailed))) =
  selected c st network;
  reveal_opaque (`%AT.certificate_checked) AT.certificate_checked;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  match c with | Chain | Signature -> ()

let actual (c:check) (s:H.step{H.valid s /\ J.exact s.before}) (capacity:nat) (fuel:pos)
  : Lemma (requires H.certificate_checks capacity [s] /\ rejected c s.before capacity /\
    (match s.action with | H.Local _ network _ -> C.local_action_enabled s.before (B.length network) 0 (kind c)
     | _ -> False))
    (ensures s.after == s.before /\ s.final_history == s.history /\ Q.new_milestones s == [] /\
      H.step_sent B.empty s.action == B.empty /\ H.step_received B.empty s.action == B.empty /\
      K.advance (K.Tick fuel) s == Some (K.Stop DS.DriverWorkflowStepFailed)) =
  reveal_opaque (`%AT.certificate_checked) AT.certificate_checked;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  match s.action with | H.Local r network app ->
    assert (r.ready_local_action.next_local_ready /\ r.ready_local_action.next_local_kind == kind c);
    (if Signature? c && r.ready_local_processed then (
      eliminate exists payload. CT.local_event_end_to_end_correct s.before s.after r.ready_local_resp
        CT.LocalVerifyCertificateSignature payload network app with (
        assert (CT.local_auth_tcb_projection s.before CT.LocalVerifyCertificateSignature payload);
        false_elim ())));
    (match c with | Chain | Signature -> assert (not r.ready_local_processed));
    (match J.journal s.before with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ())
  | _ -> false_elim ()
