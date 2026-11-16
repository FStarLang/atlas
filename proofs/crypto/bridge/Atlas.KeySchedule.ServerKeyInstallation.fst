module Atlas.KeySchedule.ServerKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module Output = TLS13.Impl.Server.Driver.LocalOutput
module Schedule = TLS13.Impl.Server.Schedule
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module C = TLS13.Crypto.Spec
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module Reach = TLS13.Spec.StateMachine.Reachability
module Lemmas = TLS13.ConnectionState.Lemmas
module RTC = FStar.ReflexiveTransitiveClosure
module Replay = Atlas.KeySchedule.ServerFlightReplay
module K = TLS13.Keys

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let recorded identity secret step =
  let ev = ID.indefinite_description_ghost CS.conn_event
    (fun ev -> exists sent received.
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application) in
  let sent = ID.indefinite_description_ghost B.bytes
    (fun sent -> exists received.
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application) in
  let received = ID.indefinite_description_ghost B.bytes
    (fun received ->
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application) in
  assert (ST.local_event_kind_matches step.kind B.empty ev);
  match ev with
  | CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole install) ->
    assert (CS.event_raw_delta_legal step.before.cs_model ev sent received);
    Seq.lemma_eq_elim sent B.empty;
    Seq.lemma_eq_elim received B.empty;
    CM.lemma_installed_traffic_keys_for_role_state_evolves step.before install;
    install
  | _ -> false_elim ()

let next_kind identity secret step =
  match step.before.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloSent -> ()
  | CS.ControlHandshaking CS.HsServerFinishedSent -> ()
  | CS.ControlHandshaking CS.HsClientFinishedReceived -> ()
  | _ -> ()

let succeeds identity secret step = ()

let silent identity secret step =
  Output.lemma_empty step.before step.after step.response step.kind B.empty step.network step.application

let frame identity secret step =
  let _ = recorded identity secret step in
  Seq.append_empty_r step.before.cs_wire_log.raw_sent;
  Seq.append_empty_r step.before.cs_wire_log.raw_received;
  silent identity secret step

let handshake_write identity secret step traffic =
  let install = recorded identity secret step in
  assert (CS.traffic_install_matches_key_schedule_for_role CS.ServerEndpoint
    step.before.cs_model.model_handshake install.install_payload)

let handshake_read identity secret step traffic =
  let install = recorded identity secret step in
  assert (CS.traffic_install_matches_key_schedule_for_role CS.ServerEndpoint
    step.before.cs_model.model_handshake install.install_payload)

let handshake_read_frame (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ step.kind == ST.LocalInstallClientHandshakeTrafficKeys /\
        step.response.status == ST.StepOk)
      (ensures
        step.after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          step.before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        step.after.cs_model.model_record.record_write == step.before.cs_model.model_record.record_write)
  =
  let _ = recorded identity secret step in
  ()

let handshake_pair identity secret first second traffic =
  next_kind identity secret first;
  succeeds identity secret first;
  let first_install = recorded identity secret first in
  frame identity secret first;
  handshake_write identity secret first traffic;
  assert (Some? (Schedule.installation_kind second.before));
  next_kind identity secret second;
  succeeds identity secret second;
  let second_install = recorded identity secret second in
  frame identity secret second;
  let client = K.client_handshake_traffic_secret
    (Some?.v first.before.cs_model.model_handshake.hs_keys.ks_handshake_secret)
    (C.sha256 first.before.cs_model.model_handshake.hs_transcript) in
  handshake_read identity secret second client;
  handshake_read_frame identity secret second

let application_write identity secret step traffic =
  next_kind identity secret step;
  succeeds identity secret step;
  let install = recorded identity secret step in
  assert (CS.traffic_install_matches_key_schedule_for_role CS.ServerEndpoint
    step.before.cs_model.model_handshake install.install_payload)

let completed_pending chain hello signature epoch alg sequence traffic before after =
  reveal_opaque (`%Replay.completed_state) Replay.completed_state

let selected_frame (before after:CS.connection_state) (payload:B.bytes)
  : Lemma
      (requires uninstalled before /\ BH.selection_from_payload_correct before after payload)
      (ensures uninstalled after /\ after.cs_model.model_config == before.cs_model.model_config)
  =
  match before.cs_model.model_handshake.hs_client_hello, before.cs_model.model_config.config_server with
  | Some _, Some _ -> ()
  | _ -> ()

let derived_frame (before after:CS.connection_state) (shared:C.x25519_shared_secret)
  : Lemma
      (requires uninstalled before /\ after == CM.derived_shared_secret_state before shared)
      (ensures uninstalled after /\ Some? after.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? after.cs_model.model_handshake.hs_keys.ks_master_secret /\
        after.cs_model.model_config == before.cs_model.model_config)
  = ()

let sent_frame (before after:CS.connection_state) (payload:B.bytes)
  : Lemma
      (requires uninstalled before /\
        before.cs_model.model_config.config_role == CS.ServerEndpoint /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_master_secret /\
        BH.server_hello_from_payload_correct before after payload)
      (ensures pending after /\ after.cs_model.model_config == before.cs_model.model_config)
  = ()

let early_control (control:CS.connection_control_state) : bool =
  match control with
  | CS.ControlNew
  | CS.ControlHandshaking CS.HsAwaitingClientHello
  | CS.ControlHandshaking CS.HsClientHelloReceived -> true
  | _ -> false

let early_model (model:CS.connection_model) : prop =
  model.model_config.config_role == CS.ServerEndpoint /\ early_control model.model_control ==>
    uninstalled { CS.cs_model=model; CS.cs_wire_log=CL.empty_raw_io_log; CS.cs_event_log=[] }

let local_early (before after:CS.connection_model) (event:CS.local_event)
  : Lemma
      (requires early_model before /\ CS.legal_local_event before event /\
        CS.step_local_event before event == Some after)
      (ensures early_model after)
  =
  match event, before.model_control with
  | CS.LocalStartHandshake _, CS.ControlNew
  | CS.LocalStartServer, CS.ControlNew
  | CS.LocalSelectServerParameters _, CS.ControlHandshaking CS.HsClientHelloReceived
  | CS.LocalDeriveSharedSecret _, CS.ControlHandshaking CS.HsClientHelloReceived
  | CS.LocalDeriveSharedSecret _, CS.ControlHandshaking CS.HsServerHelloReceived
  | CS.LocalValidateCertificate _, CS.ControlHandshaking CS.HsCertificateReceived
  | CS.LocalVerifyCertificateSignature _, CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.LocalSignCertificateVerify _, CS.ControlHandshaking CS.HsServerEncryptedFlightSent
  | CS.LocalVerifyFinished _, CS.ControlHandshaking CS.HsServerFinishedReceived
  | CS.LocalVerifyClientFinished _, CS.ControlHandshaking CS.HsClientFinishedReceived
  | CS.LocalDeliverApplicationData _, CS.ControlApplicationData
  | CS.LocalFail _, _ -> ()
  | CS.LocalInstallTrafficKeys _, CS.ControlHandshaking _ -> ()
  | CS.LocalInstallTrafficKeysForRole _, CS.ControlHandshaking _ -> ()
  | _ -> ()

let handshake_early (before after:CS.connection_model) (direction:CL.direction) (message:M.handshake_msg)
  : Lemma
      (requires early_model before /\ CS.legal_handshake_message before direction message /\
        CS.step_handshake_message before direction message == Some after)
      (ensures early_model after)
  =
  match direction, message, before.model_control with
  | CL.Sent, M.ClientHello _, CS.ControlHandshaking CS.HsStarted
  | CL.Received, M.ClientHello _, CS.ControlHandshaking CS.HsAwaitingClientHello
  | CL.Received, M.ServerHello _, CS.ControlHandshaking CS.HsClientHelloSent
  | CL.Sent, M.ServerHello _, CS.ControlHandshaking CS.HsClientHelloReceived
  | CL.Sent, M.EncryptedExtensions _, CS.ControlHandshaking CS.HsServerHelloSent
  | CL.Sent, M.Certificate _, CS.ControlHandshaking CS.HsServerEncryptedFlightSent
  | CL.Sent, M.CertificateVerify _, CS.ControlHandshaking CS.HsServerEncryptedFlightSent
  | CL.Sent, M.Finished _, CS.ControlHandshaking CS.HsServerEncryptedFlightSent
  | CL.Received, M.EncryptedExtensions _, CS.ControlHandshaking CS.HsServerHelloReceived
  | CL.Received, M.Certificate _, CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
  | CL.Received, M.CertificateVerify _, CS.ControlHandshaking CS.HsCertificateValidated
  | CL.Received, M.Finished _, CS.ControlHandshaking CS.HsCertificateVerifyVerified
  | CL.Received, M.Finished _, CS.ControlHandshaking CS.HsServerFinishedSent
  | CL.Sent, M.Finished _, CS.ControlHandshaking CS.HsServerFinishedVerified
  | CL.Received, M.HelloRetryRequest, CS.ControlHandshaking CS.HsClientHelloSent -> ()
  | _ -> ()

let message_early (before after:CS.connection_model) (direction:CL.direction) (message:M.tls_message)
  : Lemma
      (requires early_model before /\ CS.legal_tls_message before direction message /\
        CS.step_tls_message before direction message == Some after)
      (ensures early_model after)
  =
  match message with
  | M.TlsHandshake hs -> handshake_early before after direction hs
  | M.TlsKeyUpdate _ | M.TlsApplicationData _ | M.TlsIgnoredPostHandshake _ -> ()
  | M.TlsChangeCipherSpec -> ()
  | M.TlsAlert _ -> ()

let step_early (before after:CS.connection_model) (event:CS.conn_event)
  : Lemma
      (requires early_model before /\ CS.legal_event before event /\ CS.step_model before event == Some after)
      (ensures early_model after)
  =
  Lemmas.lemma_step_model_preserves_config before event after;
  match event with
  | CS.ConnLocalEvent local -> local_early before after local
  | CS.ConnNetworkEvent network -> message_early before after network.message_direction network.message_value
  | CS.ConnProtectedHandshake _ -> ()

let state_early (st:CS.connection_state) : prop = early_model st.cs_model

let delta_early (before after:CS.connection_state)
  : Lemma
      (requires state_early before /\ Reach.connection_state_single_step before after)
      (ensures state_early after)
  =
  let delta = ID.indefinite_description_ghost CS.connection_delta
    (fun delta -> CS.legal_connection_delta before delta after) in
  step_early before.cs_model after.cs_model delta.delta_event

let stable_early ()
  : Lemma
      (forall (before after:CS.connection_state).
        {:pattern (state_early after); (Reach.connection_state_single_step before after)}
        state_early before /\ Reach.connection_state_single_step before after ==> state_early after)
  =
  introduce forall before after.
    state_early before /\ Reach.connection_state_single_step before after ==> state_early after
  with introduce _ ==> _ with delta_early before after

let uninstalled_at_client_hello st =
  assert (state_early (CS.initial st.cs_model.model_config));
  stable_early ();
  let stable : squash (
    forall (before after:CS.connection_state).
      {:pattern (state_early after); (Reach.connection_state_single_step before after)}
      state_early before /\ Reach.connection_state_single_step before after ==> state_early after) = () in
  RTC.stable_on_closure Reach.connection_state_single_step state_early stable

let from_server_hello before after payload result =
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  uninstalled_at_client_hello before;
  assert (BH.classical_server_hello_produced before after payload);
  let selected = ID.indefinite_description_ghost CS.connection_state
    (fun selected -> exists (derived:CS.connection_state) (response:ST.server_response).
      BH.selection_from_payload_correct before selected payload /\
      response.status == ST.StepOk /\
      BH.derive_shared_secret_from_payload_correct selected derived response payload /\
      BH.server_hello_from_payload_correct derived after payload) in
  let derived = ID.indefinite_description_ghost CS.connection_state
    (fun derived -> exists (response:ST.server_response).
      BH.selection_from_payload_correct before selected payload /\
      response.status == ST.StepOk /\
      BH.derive_shared_secret_from_payload_correct selected derived response payload /\
      BH.server_hello_from_payload_correct derived after payload) in
  let response = ID.indefinite_description_ghost ST.server_response
    (fun response ->
      BH.selection_from_payload_correct before selected payload /\
      response.status == ST.StepOk /\
      BH.derive_shared_secret_from_payload_correct selected derived response payload /\
      BH.server_hello_from_payload_correct derived after payload) in
  let shared = ID.indefinite_description_ghost C.x25519_shared_secret
    (fun shared -> derived == CM.derived_shared_secret_state selected shared) in
  selected_frame before selected payload;
  derived_frame selected derived shared;
  sent_frame derived after payload
