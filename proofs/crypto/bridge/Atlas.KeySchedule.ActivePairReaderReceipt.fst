module Atlas.KeySchedule.ActivePairReaderReceipt

module J = Atlas.KeySchedule.ActiveClientJournal
module R = TLS13.Spec.StateMachine.Reachability
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module Room = Atlas.KeySchedule.ActivePairReaderRoom
module CSL = TLS13.ConnectionState.Lemmas
module ID = FStar.IndefiniteDescription

private let past_finished (c:CS.connection_control_state) =
  match c with
  | CS.ControlHandshaking CS.HsServerFinishedVerified | CS.ControlHandshaking CS.HsClientFinishedSent
  | CS.ControlApplicationData | CS.ControlClosing | CS.ControlClosed | CS.ControlFailed _ -> true
  | _ -> false

private let step (m n:CS.connection_model) (e:CS.conn_event) :
  Lemma (requires past_finished m.model_control /\ m.model_config.config_role == CS.ClientEndpoint /\
    CS.legal_event m e /\ CS.step_model m e == Some n) (ensures past_finished n.model_control) =
  match e with
  | CS.ConnNetworkEvent v ->
    (match v.message_value with
    | M.TlsHandshake msg ->
      (match v.message_direction,msg,m.model_control with
       | CL.Sent,M.Finished _,CS.ControlHandshaking CS.HsServerFinishedVerified -> ()
       | _ -> false_elim ())
    | M.TlsAlert a -> (match a with | TLS13.Types.Close_notify | _ -> ())
    | M.TlsChangeCipherSpec | M.TlsKeyUpdate _ | M.TlsApplicationData _ | M.TlsIgnoredPostHandshake _ -> ())
  | CS.ConnProtectedHandshake op ->
    if op.protected_handshake_buffering then ()
    else (match CS.step_handshake_message m CL.Received op.protected_handshake_message with
      | Some _ -> (match op.protected_handshake_message with | M.Finished _ | _ -> false_elim ())
      | None -> false_elim ())
  | CS.ConnLocalEvent l ->
    (match l with
     | CS.LocalInstallTrafficKeys _ | CS.LocalInstallTrafficKeysForRole _ | CS.LocalDeliverApplicationData _
     | CS.LocalFail _ | CS.LocalStartHandshake _ | CS.LocalStartServer | CS.LocalDeriveSharedSecret _
     | CS.LocalSelectServerParameters _ | CS.LocalValidateCertificate _ | CS.LocalSignCertificateVerify _
     | CS.LocalVerifyCertificateSignature _ | CS.LocalVerifyFinished _ | CS.LocalVerifyClientFinished _ -> ())

private let invariant (st:CS.connection_state) =
  match J.journal st with
  | Some (m,r) -> st.cs_model == m /\ (Some? r ==> m.model_config.config_role == CS.ClientEndpoint /\
      past_finished m.model_control)
  | None -> False

let unread (st:CS.connection_state{R.connection_state_consistent st /\ (Room.reading st.cs_model.model_control \/
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedReceived)}) :
  Lemma (J.journal st == Some (st.cs_model,None)) =
  let one (a b:CS.connection_state) : Lemma (invariant a /\ R.connection_state_single_step a b ==> invariant b) =
    if invariant a /\ R.connection_state_single_step a b then (
      let d = ID.indefinite_description_ghost CS.connection_delta (fun d -> CS.legal_connection_delta a d b) in
      CSL.lemma_step_model_preserves_config a.cs_model d.delta_event b.cs_model;
      J.append_event a b d.delta_event;
      match J.journal a with | Some (_,Some _) -> step a.cs_model b.cs_model d.delta_event
      | Some (_,None) -> () | None -> false_elim ()) in
  FStar.Classical.forall_intro_2 one;
  FStar.ReflexiveTransitiveClosure.stable_on_closure R.connection_state_single_step invariant ();
  match J.journal st with | Some (_,None) -> () | _ -> false_elim ()

module N = Atlas.KeySchedule.ActiveHandshake
module H = TLS13.Impl.Client.HandshakeTrace
module Q = Atlas.KeySchedule.ActiveClientQuantum
module A = Atlas.KeySchedule.ActiveClientSession

let quiet (st:CS.connection_state{R.connection_state_consistent st /\ Room.reading st.cs_model.model_control /\
  st.cs_model.model_config.config_role == CS.ClientEndpoint})
  (#n #cap:nat) (q:N.quantum CS.connection_state N.Client n cap{A.action st q /\ q.milestones == []}) :
  Lemma (J.journal q.local' == Some (q.local'.cs_model,None) /\
    q.local'.cs_model.model_control <> CS.ControlHandshaking CS.HsServerFinishedVerified) =
  unread st;
  if st <> q.local' then
    eliminate exists (s:H.step). H.valid s /\ J.exact s.before /\ J.exact s.after /\
      s.before == st /\ s.after == q.local' /\ Q.new_milestones s == q.milestones with (
      Atlas.KeySchedule.ActiveClientProvisioning.config s;
      match J.journal s.after with | Some (_,None) -> () | Some (_,Some (_,_)) | None -> false_elim ())
