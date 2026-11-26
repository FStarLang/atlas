module Atlas.KeySchedule.ActivePairCheckpoint

friend TLS13.ConnectionState.Lemmas
module Lem = TLS13.ConnectionState.Lemmas
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module H = Atlas.KeySchedule.ActivePairHello
module SH = Atlas.KeySchedule.ServerHello
module CP = Atlas.KeySchedule.Checkpoints
module T = Atlas.KeySchedule.Transcript
module Plan = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Write = Atlas.KeySchedule.ActiveServerHelloWrite
module Bound = TLS13.Impl.ConnectionState.Bounds

let fresh_server_hello (st:CS.connection_state) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent)
    (ensures st.cs_model.model_handshake.hs_client_finished == None) =
  Lem.lemma_initial_handshake_slots_match_shape st.cs_model.model_config;
  Lem.lemma_single_step_handshake_slots_match_shape ();
  FStar.ReflexiveTransitiveClosure.stable_on_closure R.connection_state_single_step Lem.handshake_slots_match_shape ()

let before (st:CS.connection_state) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived)
    (ensures Corr.transcript_checkpoint_bytes Id.TH_CH st.cs_model.model_handshake == Some (H.header_of st).prior) =
  Lem.lemma_initial_handshake_slots_match_shape st.cs_model.model_config;
  Lem.lemma_single_step_handshake_slots_match_shape ();
  FStar.ReflexiveTransitiveClosure.stable_on_closure R.connection_state_single_step Lem.handshake_slots_match_shape ()

let hello_bound (st:CS.connection_state) (r pk:C.secret) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    r <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst)
    (ensures B.length (H.produce (H.header_of st) r pk).transcript <= 16762) =
  before st; Atlas.KeySchedule.ActiveServerOffer.reachable st;
  let hdr = H.header_of st in let Some ch = st.cs_model.model_handshake.hs_client_hello in
  assert (hdr.prior == W.serialize_handshake (M.ClientHello ch));
  TLS13.Impl.ConnectionState.Model.lemma_server_selected_suite_supported st;
  SH.length r pk hdr.session_id hdr.suite

let authorizes (st:CS.connection_state) (x:C.x25519_private) (r pk:C.secret)
  (parse:TLS.Check.transcript{T.agrees Bound.max_transcript_len parse}) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\ H.classical st x /\
    Write.ready st /\ Write.send_room st /\ r <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst)
    (ensures (let raw = (H.produce (H.header_of st) r pk).transcript in
      let bytes = Enc.from_bytes raw in B.length raw <= Bound.max_transcript_len /\
      Plan.compatible parse (DH.encode (C.x25519_public_from_private x)) (DH.encode pk) bytes bytes)) =
  before st;
  Atlas.KeySchedule.ActiveServerOffer.reachable st;
  let hdr = H.header_of st in let ch = Some?.v st.cs_model.model_handshake.hs_client_hello in
  let sh = SH.message r pk hdr.session_id hdr.suite in
  TLS13.Impl.ConnectionState.Model.lemma_server_selected_suite_supported st;
  SH.constructed r pk hdr.session_id hdr.suite; SH.length r pk hdr.session_id hdr.suite;
  let raw = (H.produce hdr r pk).transcript in
  assert (hdr.prior == W.serialize_handshake (M.ClientHello ch));
  assert (raw == B.append hdr.prior (W.serialize_handshake (M.ServerHello sh)));
  CP.hello_prefix ch sh B.empty; FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty; FStar.Seq.append_empty_r raw;
  assert (B.append raw B.empty == raw);
  assert (T.hellos raw == Some (ch,sh));
  Enc.bytes_inverse raw;
  assert (B.length raw <= Bound.max_transcript_len);
  assert (T.shares raw == Some (TLS.Handles.dh_handle (DH.encode (C.x25519_public_from_private x)) (DH.encode pk)))
