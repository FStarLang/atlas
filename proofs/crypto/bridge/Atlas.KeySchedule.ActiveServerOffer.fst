module Atlas.KeySchedule.ActiveServerOffer

open TLS13.Spec.StateMachine
module B = TLS13.Bytes
module CP = Atlas.KeySchedule.Checkpoints
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module R = TLS13.Spec.StateMachine.Reachability
module Lem = TLS13.ConnectionState.Lemmas
module ID = FStar.IndefiniteDescription
module RTC = FStar.ReflexiveTransitiveClosure
module W = TLS13.Wire.Spec

let shape (m:connection_model) : prop =
  let h = m.model_handshake in
  m.model_config.config_role == ServerEndpoint ==>
  ((match h.hs_client_hello with | None -> True | Some ch -> CP.parseback (M.ClientHello ch) /\
      B.length (W.serialize_handshake (M.ClientHello ch)) <= 16640) /\
   (match h.hs_server_selection with | None -> True | Some sel ->
     h.hs_client_hello == Some sel.server_selected_client_hello /\ server_selection_key_share_consistent sel) /\
   (match m.model_control with
    | ControlNew | ControlHandshaking HsAwaitingClientHello -> h.hs_server_selection == None
    | _ -> True))

private let delta (st next:connection_state) (d:connection_delta)
  : Lemma (requires legal_connection_delta st d next /\ shape st.cs_model)
    (ensures shape next.cs_model) =
  let m = st.cs_model in
  Lem.lemma_step_model_preserves_config m d.delta_event next.cs_model;
  if m.model_config.config_role = ServerEndpoint then
    match d.delta_event with
    | ConnProtectedHandshake _ -> false_elim ()
    | ConnLocalEvent e ->
      (match e,m.model_control with
       | LocalStartServer,ControlNew -> ()
       | LocalSelectServerParameters sel,ControlHandshaking HsClientHelloReceived ->
         assert (m.model_handshake.hs_client_hello == Some sel.server_selected_client_hello)
       | LocalFail _,_ -> ()
       | _,_ ->
         assert (next.cs_model.model_handshake.hs_client_hello == m.model_handshake.hs_client_hello);
         assert (next.cs_model.model_handshake.hs_server_selection == m.model_handshake.hs_server_selection))
    | ConnNetworkEvent msg ->
      (match msg.message_direction,msg.message_value,m.model_control with
       | CL.Received,M.TlsHandshake (M.ClientHello ch),ControlHandshaking HsAwaitingClientHello ->
         let raw = d.delta_raw_received in
         CP.received_client raw ch;
         eliminate exists (fragment:B.bytes).
           W.parse_record_wire raw == Some (TLS13.Types.Handshake,fragment,B.length raw) /\
           W.parse_tls_message TLS13.Types.Handshake fragment == Some (M.TlsHandshake (M.ClientHello ch))
         with (W.lemma_parse_record_wire_fragment_bound raw;
           W.lemma_parse_tls_message_round_trip TLS13.Types.Handshake fragment;
           FStar.Seq.lemma_eq_elim fragment (W.serialize_handshake (M.ClientHello ch)))
       | CL.Sent,M.TlsHandshake (M.ClientHello _),ControlHandshaking HsStarted -> false_elim ()
       | _,_,_ ->
         assert (next.cs_model.model_handshake.hs_client_hello == m.model_handshake.hs_client_hello);
         assert (next.cs_model.model_handshake.hs_server_selection == m.model_handshake.hs_server_selection))

let reachable (st:connection_state) : Lemma (requires R.connection_state_consistent st) (ensures shape st.cs_model) =
  let p (x:connection_state) = shape x.cs_model in
  let one (x y:connection_state) : Lemma (p x /\ R.connection_state_single_step x y ==> p y) =
    if p x /\ R.connection_state_single_step x y then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      delta x y d) in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step p ()

module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Tr = Atlas.KeySchedule.Transcript
module Link = TLS13.ConnectionState.ServerHelloSelectionLink

// Parse both messages from the actual signing checkpoint before specializing
// the key exchange. In particular this does not drop non-X25519 signatures.
let checkpoint (st:connection_state) (sel:server_handshake_selection) (t:B.bytes)
  : Lemma (requires R.connection_state_consistent st /\
      st.cs_model.model_config.config_role == ServerEndpoint /\
      st.cs_model.model_handshake.hs_server_selection == Some sel /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV st.cs_model.model_handshake == Some t)
    (ensures exists sh.
      st.cs_model.model_handshake.hs_server_hello == Some sh /\
      Tr.hellos t == Some (sel.server_selected_client_hello,sh) /\
      server_hello_matches_selection sel sh) =
  reachable st;
  Link.lemma_consistent_server_hello_selection_link st;
  let h = st.cs_model.model_handshake in
  match h.hs_server_hello with
  | None -> false_elim ()
  | Some sh ->
    W.lemma_serverHello_representable sh;
    (match server_hello_kex sh with | Some _ -> () | None -> ());
    assert (W.serverHello_representable sh);
    CP.representable_server sh;
    Atlas.KeySchedule.ActiveClientOrigin.checkpoint_hellos st t sel.server_selected_client_hello sh
