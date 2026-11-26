module Atlas.KeySchedule.ActiveClientPeerBound

open TLS13.Spec.StateMachine
module Cert = Atlas.KeySchedule.ClientCertificate
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec
module B = TLS13.Bytes
module M = TLS13.Messages
module Reach = TLS13.Spec.StateMachine.Reachability

let bounded (m:connection_model) : prop =
  match m.model_handshake.hs_validated_peer with | None -> True
  | Some peer -> B.length peer.X.leaf_public_key <= Cert.wire_bound

private let check (m:connection_model) (p:X.peer_identity{legal_local_event m (LocalValidateCertificate p)}) :
  Lemma (B.length p.X.leaf_public_key <= Cert.wire_bound) =
  let Some cert = m.model_handshake.hs_certificate in
  let chain = Sem.certificate_entries cert in Cert.bounds cert;
  let cfg = m.model_config in
  TLS13.X509.Spec.Def.validate_chain_def cfg.config_server_name cfg.config_validation_time cfg.config_trust_store chain;
  match chain with | [] -> false_elim () | _::_ -> ()

private let event (m n:connection_model) (e:conn_event{legal_event m e /\ step_model m e == Some n}) :
  Lemma (bounded m ==> bounded n) =
  match e with
  | ConnLocalEvent l ->
    (match l with | LocalValidateCertificate p -> check m p
     | LocalStartHandshake _ | LocalStartServer | LocalSelectServerParameters _ | LocalDeriveSharedSecret _
     | LocalInstallTrafficKeys _ | LocalInstallTrafficKeysForRole _ | LocalSignCertificateVerify _
     | LocalVerifyCertificateSignature _ | LocalVerifyFinished _ | LocalVerifyClientFinished _
     | LocalDeliverApplicationData _ | LocalFail _ -> ())
  | ConnNetworkEvent v ->
    (match v.message_value with | M.TlsHandshake msg ->
       (match msg with | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest | M.EncryptedExtensions _
        | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ())
     | M.TlsAlert _ | M.TlsChangeCipherSpec | M.TlsKeyUpdate _ | M.TlsIgnoredPostHandshake _ | M.TlsApplicationData _ -> ())
  | ConnProtectedHandshake op ->
    if op.protected_handshake_buffering then () else
    (match op.protected_handshake_message with | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest
     | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ())

let reachable (st:connection_state{Reach.connection_state_consistent st}) : Lemma (bounded st.cs_model) =
  let pred (s:connection_state) = bounded s.cs_model in
  let one (a b:connection_state) : Lemma (pred a /\ Reach.connection_state_single_step a b ==> pred b) =
    if pred a /\ Reach.connection_state_single_step a b then
      eliminate exists d. legal_connection_delta a d b with (event a.cs_model b.cs_model d.delta_event) in
  FStar.Classical.forall_intro_2 one;
  FStar.ReflexiveTransitiveClosure.stable_on_closure Reach.connection_state_single_step pred ()
