module Atlas.KeySchedule.ActivePairCheckpoint

module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module H = Atlas.KeySchedule.ActivePairHello
module Write = Atlas.KeySchedule.ActiveServerHelloWrite
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Plan = Atlas.KeySchedule.NoPSKExecution
module T = Atlas.KeySchedule.Transcript
module Bound = TLS13.Impl.ConnectionState.Bounds
module R = TLS13.Spec.StateMachine.Reachability

val fresh_server_hello (st:CS.connection_state) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent)
    (ensures st.cs_model.model_handshake.hs_client_finished == None)

val before (st:CS.connection_state) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived)
    (ensures TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes
      TLS13.Spec.StateMachine.KeyIdentifiers.TH_CH st.cs_model.model_handshake == Some (H.header_of st).prior)

val hello_bound (st:CS.connection_state) (r pk:C.secret) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    r <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst)
    (ensures TLS13.Bytes.length (H.produce (H.header_of st) r pk).transcript <= 16762)

val authorizes (st:CS.connection_state) (x:C.x25519_private) (r pk:C.secret)
  (parse:TLS.Check.transcript{T.agrees Bound.max_transcript_len parse}) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\ H.classical st x /\
    Write.ready st /\ Write.send_room st /\ r <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst)
    (ensures (let raw = (H.produce (H.header_of st) r pk).transcript in
      let bytes = Enc.from_bytes raw in TLS13.Bytes.length raw <= Bound.max_transcript_len /\
      Plan.compatible parse (DH.encode (C.x25519_public_from_private x)) (DH.encode pk) bytes bytes))
