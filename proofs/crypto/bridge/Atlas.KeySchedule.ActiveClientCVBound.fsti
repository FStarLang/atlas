module Atlas.KeySchedule.ActiveClientCVBound

// At a reachable client state that has received the server's
// CertificateVerify, the transcript fits the transcript bound and ends with
// the serialized CertificateVerify (8 header bytes plus the signature).

module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Sem = TLS13.Wire.Semantics
module B = TLS13.Bytes

val received (st:CS.connection_state) : Lemma
  (requires Reach.connection_state_consistent st /\ st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
    st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived)
  (ensures (let hs = st.CS.cs_model.CS.model_handshake in
    B.length hs.CS.hs_transcript <= TB.limit /\
    (match hs.CS.hs_certificate_verify with
     | Some cv -> let sg = Sem.certificateVerify_signature_bytes cv in
       B.length sg <= 65535 /\ 8 + B.length sg <= B.length hs.CS.hs_transcript
     | None -> False)))
