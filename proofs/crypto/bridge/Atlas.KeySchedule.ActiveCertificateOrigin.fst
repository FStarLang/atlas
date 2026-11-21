module Atlas.KeySchedule.ActiveCertificateOrigin

open TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module X = TLS13.X509.Spec
module XD = TLS13.X509.Spec.Def
module Sem = TLS13.Wire.Semantics
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module RTC = FStar.ReflexiveTransitiveClosure
module ID = FStar.IndefiniteDescription

let bound (m:connection_model) =
  let h = m.model_handshake in let cfg = m.model_config in
  match m.model_control with
  | ControlHandshaking HsServerFinishedReceived -> False
  | ControlHandshaking HsCertificateValidated | ControlHandshaking HsCertificateVerifyReceived
  | ControlHandshaking HsCertificateVerifyVerified | ControlHandshaking HsServerFinishedVerified ->
    (match h.hs_certificate,h.hs_validated_peer with | Some c,Some p ->
      X.validate_chain cfg.config_server_name cfg.config_validation_time cfg.config_trust_store
        (Sem.certificate_entries c) == Some p | _ -> False)
  | _ -> True

private let local (m a:connection_model) (e:local_event)
  : Lemma (requires bound m /\ legal_local_event m e /\ step_local_event m e == Some a) (ensures bound a) =
  match e with
  | LocalValidateCertificate _ -> (match m.model_handshake.hs_certificate with | None -> false_elim () | Some _ -> ())
  | LocalInstallTrafficKeys _ | LocalInstallTrafficKeysForRole _ -> (match m.model_control with
    | ControlHandshaking stage -> (match stage with | HsCertificateValidated | HsServerFinishedVerified | _ -> ())
    | _ -> ())
  | LocalVerifyFinished _ -> false_elim ()
  | _ -> ()

private let message (m a:connection_model) (d:direction) (msg:M.handshake_msg)
  : Lemma (requires bound m /\ legal_handshake_message m d msg /\ step_handshake_message m d msg == Some a)
    (ensures bound a) =
  match msg,d with
  | M.Finished _, CL.Received -> (match m.model_control with
    | ControlHandshaking HsCertificateVerifyVerified | ControlHandshaking HsServerFinishedSent -> () | _ -> false_elim ())
  | M.CertificateVerify _,CL.Received -> ()
  | _,_ -> ()

private let step (m a:connection_model) (e:conn_event)
  : Lemma (requires bound m /\ legal_event m e /\ step_model m e == Some a) (ensures bound a) =
  match e with
  | ConnLocalEvent l -> local m a l
  | ConnNetworkEvent n -> (match n.message_value with
    | M.TlsHandshake hs -> message m a n.message_direction hs
    | M.TlsAlert v -> (match v with | TLS13.Types.Close_notify | _ -> ())
    | _ -> ())
  | ConnProtectedHandshake p ->
    if not p.protected_handshake_buffering then (
      match step_handshake_message m CL.Received p.protected_handshake_message with
      | None -> false_elim ()
      | Some mid -> message m mid CL.Received p.protected_handshake_message;
        if p.protected_handshake_head then () else (match p.protected_handshake_message with | M.Finished _ | _ -> ()))

let reachable (st:connection_state) : Lemma (requires R.connection_state_consistent st) (ensures bound st.cs_model) =
  let inv (s:connection_state) = bound s.cs_model in
  let one (x y:connection_state) : Lemma (inv x /\ R.connection_state_single_step x y ==> inv y) =
    if inv x /\ R.connection_state_single_step x y then
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      step x.cs_model y.cs_model d.delta_event in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step inv ()

let leaf (st:connection_state) : Lemma
  (requires R.connection_state_consistent st /\ st.cs_model.model_control == ControlHandshaking HsServerFinishedVerified)
  (ensures (match st.cs_model.model_handshake.hs_certificate,st.cs_model.model_handshake.hs_validated_peer with
    | Some cert,Some peer -> (match Sem.certificate_entries cert with | hd::_ -> peer.X.leaf_public_key == hd | [] -> False)
    | _ -> False)) =
  reachable st;
  let cfg = st.cs_model.model_config in let h = st.cs_model.model_handshake in
  let cert = Some?.v h.hs_certificate in
  XD.validate_chain_def cfg.config_server_name cfg.config_validation_time cfg.config_trust_store (Sem.certificate_entries cert);
  match Sem.certificate_entries cert with | [] | _::_ -> ()

let configured (m:connection_model) =
  m.model_config.config_role == ServerEndpoint ==>
    (match m.model_handshake.hs_certificate with | None -> True | Some c ->
     (match m.model_config.config_server with | Some cfg -> certificate_msg_matches_server_config cfg c | None -> False))

private let server_event (m a:connection_model) (e:conn_event)
  : Lemma (requires configured m /\ legal_event m e /\ step_model m e == Some a) (ensures configured a) =
  TLS13.ConnectionState.Lemmas.lemma_step_model_preserves_config m e a;
  if m.model_config.config_role = ServerEndpoint then match e with
  | ConnLocalEvent l -> (match l with | LocalStartHandshake _ | LocalStartServer | _ -> ())
  | ConnNetworkEvent n -> (match n.message_direction,n.message_value with
    | CL.Sent,M.TlsHandshake (M.Certificate _) -> ()
    | CL.Received,M.TlsHandshake (M.Certificate _) -> false_elim ()
    | _,_ -> assert (a.model_handshake.hs_certificate == m.model_handshake.hs_certificate))
  | ConnProtectedHandshake s -> if not s.protected_handshake_buffering then (
    match s.protected_handshake_message with | M.Certificate _ -> false_elim () | _ -> ())

let server (st:connection_state) : Lemma (requires R.connection_state_consistent st) (ensures configured st.cs_model) =
  let inv (s:connection_state) = configured s.cs_model in
  let one (x y:connection_state) : Lemma (inv x /\ R.connection_state_single_step x y ==> inv y) =
    if inv x /\ R.connection_state_single_step x y then
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      server_event x.cs_model y.cs_model d.delta_event in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step inv ()

module Cert = TLS13.Wire.Generated.Certificate
module CLs = TLS13.Wire.Generated.Certificate_certificate_list
module Entry = TLS13.Wire.Generated.CertificateEntry
module Bounds = TLS13.Impl.ConnectionState.Bounds

let encodable (c:Cert.certificate) (der:TLS13.Bytes.bytes)
  : Lemma (requires Sem.certificate_entries c == [der] /\ TLS13.Bytes.length der <= Bounds.max_server_certificate_chain_len)
    (ensures Cert.certificate_bytesize c <= 16777215) =
  match c.certificate_list with
  | [e] ->
    assert (e.Entry.cert_data == der);
    CLs.certificate_certificate_list_list_bytesize_nil;
    CLs.certificate_certificate_list_list_bytesize_cons e [];
    Cert.certificate_bytesize_eqn c;
    Entry.certificateEntry_bytesize_eqn e
  | [] | _::_::_ -> false_elim ()
