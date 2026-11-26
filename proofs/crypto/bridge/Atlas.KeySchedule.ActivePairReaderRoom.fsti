module Atlas.KeySchedule.ActivePairReaderRoom

module R = TLS13.Spec.StateMachine.Reachability
module CS = TLS13.Spec.StateMachine
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint

let reading (control:CS.connection_control_state) =
  match control with
  | CS.ControlHandshaking CS.HsServerHelloReceived
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> true
  | _ -> false

val room (st:CS.connection_state{R.connection_state_consistent st /\
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\ reading st.cs_model.model_control}) :
  Lemma (TLS13.Bytes.length st.cs_model.model_handshake.hs_transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit)

val prepare (ep:E.local{R.connection_state_consistent ep.conn /\
  ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\ reading ep.conn.cs_model.model_control})
  (post:V.result{ep.pc == E.Client post.pc /\ post.projection == Some (View.view ep.conn) /\
    post.physical' == ep.physical /\ post.ahead' == ep.ahead})
  (op:V.operation) (ticks:pos{V.select_operation post.pc (View.view ep.conn) == Some (op,ticks)}) :
  Lemma (match V.prepare post.pc (View.view ep.conn) post.physical' post.ahead' with
    | None -> False | Some r -> r.operation == op /\ r.ticks == ticks /\ r.pre == View.view ep.conn /\
      r.physical == ep.physical /\ r.ahead == ep.ahead)
