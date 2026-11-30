module Atlas.KeySchedule.ActiveClientCVBound

// At a reachable client state that has received the server's
// CertificateVerify, the transcript fits the transcript bound and ends with
// the serialized CertificateVerify (8 header bytes plus the signature).

friend TLS13.ConnectionState.Lemmas
module Lem = TLS13.ConnectionState.Lemmas
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Sem = TLS13.Wire.Semantics
module B = TLS13.Bytes

let received (st:CS.connection_state) : Lemma
  (requires Reach.connection_state_consistent st /\ st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
    st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived)
  (ensures (let hs = st.CS.cs_model.CS.model_handshake in
    B.length hs.CS.hs_transcript <= TB.limit /\
    (match hs.CS.hs_certificate_verify with
     | Some cv -> let sg = Sem.certificateVerify_signature_bytes cv in
       B.length sg <= 65535 /\ 8 + B.length sg <= B.length hs.CS.hs_transcript
     | None -> False))) =
  let hs = st.CS.cs_model.CS.model_handshake in
  Lem.lemma_initial_handshake_slots_match_shape st.CS.cs_model.CS.model_config;
  Lem.lemma_single_step_handshake_slots_match_shape ();
  FStar.ReflexiveTransitiveClosure.stable_on_closure Reach.connection_state_single_step Lem.handshake_slots_match_shape ();
  TB.checkpoint hs Id.TH_before_SF;
  Origin.reachable st;
  let Some cv = hs.CS.hs_certificate_verify in
  TLS13.Impl.Server.Send.lemma_serialize_handshake_certificate_verify_len cv
