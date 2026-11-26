module Atlas.KeySchedule.ActivePairReaderRoom

friend Atlas.KeySchedule.ActiveTranscriptBounds
friend TLS13.ConnectionState.Lemmas
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Lem = TLS13.ConnectionState.Lemmas
module R = TLS13.Spec.StateMachine.Reachability
module CS = TLS13.Spec.StateMachine
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module M = TLS13.Messages
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes
module K = Atlas.KeySchedule.ActiveClientClock

let room (st:CS.connection_state{R.connection_state_consistent st /\
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\ reading st.cs_model.model_control}) :
  Lemma (B.length st.cs_model.model_handshake.hs_transcript <= TB.limit) =
  Lem.lemma_initial_handshake_slots_match_shape st.cs_model.model_config;
  Lem.lemma_single_step_handshake_slots_match_shape ();
  FStar.ReflexiveTransitiveClosure.stable_on_closure R.connection_state_single_step Lem.handshake_slots_match_shape ();
  let hs = st.cs_model.model_handshake in
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived ->
    let Some ch = hs.hs_client_hello in let Some sh = hs.hs_server_hello in
    TB.message (M.ClientHello ch); TB.message (M.ServerHello sh);
    (match hs.hs_encrypted_extensions with | Some ee -> TB.message (M.EncryptedExtensions ee) | None -> ())
  | CS.ControlHandshaking CS.HsCertificateReceived | CS.ControlHandshaking CS.HsCertificateValidated ->
    TB.checkpoint hs Id.TH_before_CV
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived | CS.ControlHandshaking CS.HsCertificateVerifyVerified ->
    TB.checkpoint hs Id.TH_before_SF
  | _ -> false_elim ()

let prepare (ep:E.local{R.connection_state_consistent ep.conn /\
  ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\ reading ep.conn.cs_model.model_control})
  (post:V.result{ep.pc == E.Client post.pc /\ post.projection == Some (View.view ep.conn) /\
    post.physical' == ep.physical /\ post.ahead' == ep.ahead})
  (op:V.operation) (ticks:pos{V.select_operation post.pc (View.view ep.conn) == Some (op,ticks)}) :
  Lemma (match V.prepare post.pc (View.view ep.conn) post.physical' post.ahead' with
    | None -> False | Some r -> r.operation == op /\ r.ticks == ticks /\ r.pre == View.view ep.conn /\
      r.physical == ep.physical /\ r.ahead == ep.ahead) =
  room ep.conn
