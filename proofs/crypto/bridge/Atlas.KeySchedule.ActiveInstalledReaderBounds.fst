module Atlas.KeySchedule.ActiveInstalledReaderBounds

friend TLS13.ConnectionState.Lemmas
friend Atlas.KeySchedule.ActiveTranscriptBounds
module Lem = TLS13.ConnectionState.Lemmas
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module J = Atlas.KeySchedule.ActivePairJointState
module R = Atlas.KeySchedule.ActivePairReaderState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cert = Atlas.KeySchedule.ClientCertificate
module Bound = Atlas.KeySchedule.ActiveClientPeerBound
module Drain = Atlas.KeySchedule.ActiveClientProtectedDrain
module P = Atlas.KeySchedule.ActiveProductionLaw
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module M = TLS13.Messages
module B = TLS13.Bytes
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Corr = TLS13.Spec.StateMachine.Correspondence

private let checkpoint (hs:CS.handshake_state) (cp:Id.transcript_checkpoint{cp == Id.TH_before_CV \/ cp == Id.TH_before_SF}) :
  Lemma (match Corr.transcript_checkpoint_bytes cp hs with | None -> True | Some t -> B.length t <= 5 * TB.frame) =
  match hs.hs_client_hello,hs.hs_server_hello,hs.hs_encrypted_extensions,hs.hs_certificate with
  | Some ch,Some sh,Some ee,Some cert ->
    TB.message (M.ClientHello ch); TB.message (M.ServerHello sh); TB.message (M.EncryptedExtensions ee); TB.message (M.Certificate cert);
    (match hs.hs_certificate_verify with | Some cv -> TB.message (M.CertificateVerify cv) | None -> ())
  | _ -> ()

let selected_at (g:J.reading) (rd:R.result) (ep:E.local{J.installed_at g rd ep}) (leaf:nat{Cert.wire_bound <= leaf}) :
  Lemma (Drain.selected TB.limit leaf ep.conn) =
  let st = ep.conn in let hs = st.cs_model.model_handshake in
  Lem.lemma_initial_handshake_slots_match_shape st.cs_model.model_config;
  Lem.lemma_single_step_handshake_slots_match_shape ();
  FStar.ReflexiveTransitiveClosure.stable_on_closure Reach.connection_state_single_step Lem.handshake_slots_match_shape ();
  assert (Some? hs.hs_keys.ks_shared_secret);
  Lem.lemma_connection_state_consistent_shared_secret_supported_profile_key_schedule_lineage st;
  assert (Some? hs.hs_keys.ks_master_secret);
  Bound.reachable st;
  Atlas.KeySchedule.ActiveHelloBuffers.reachable st;
  let Some ch = hs.hs_client_hello in let Some sh = hs.hs_server_hello in
  TB.message (M.ClientHello ch); TB.message (M.ServerHello sh);
  assert (B.length (P.hello hs) <= 2 * TB.frame);
  (match hs.hs_encrypted_extensions with | Some ee -> TB.message (M.EncryptedExtensions ee) | None -> ());
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived ->
    assert (B.length hs.hs_transcript <= 3 * TB.frame)
  | CS.ControlHandshaking CS.HsCertificateReceived | CS.ControlHandshaking CS.HsCertificateValidated ->
    checkpoint hs Id.TH_before_CV
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived | CS.ControlHandshaking CS.HsCertificateVerifyVerified ->
    checkpoint hs Id.TH_before_SF
  | _ -> false_elim ()

let selected (g:J.issued) (rd:R.result) (ep:E.local{J.installed g rd ep}) (leaf:nat{Cert.wire_bound <= leaf}) :
  Lemma (Drain.selected TB.limit leaf ep.conn) = selected_at (J.reader g) rd ep leaf
