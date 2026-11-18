module Atlas.KeySchedule.ServerHelloProduction

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CR = TLS13.Impl.ConnectionState.Repr
module CL = TLS13.ConnectionLog
module ST = TLS13.Impl.Server.Types
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module HT = TLS13.Impl.Server.HandshakeTrace
module Hello = Atlas.KeySchedule.ServerHello
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Install = Atlas.KeySchedule.ServerKeyInstallation
module History = Common.TCP.History
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module T = TLS13.Types
module CPI = Common.ProtocolImplementation
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription
module Selected = Atlas.KeySchedule.SelectedX25519
module K = TLS13.Keys
module X = Atlas.KeySchedule.X25519
module CLH = TLS13.Impl.ConnectionState.LocalHandshake

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let profile (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
  CM.stored_client_hello_kex_group st == C.KexX25519 /\
  ~(CR.client_hello_offers_hybrid st.cs_model.model_handshake.hs_client_hello)

let message (before:CS.connection_state) (payload:B.bytes_of_len 128)
  : GTot TLS13.Wire.Generated.ServerHello.serverHello =
  Hello.message (CL.raw_slice payload 0 32)
    (C.x25519_public_from_private (CL.raw_slice payload 32 64))
    (CM.stored_client_hello_session_id before) (CM.server_selected_suite before)

let snapshot (before after:CS.connection_state) (payload:B.bytes_of_len 128) : GTot prop =
  match before.cs_model.model_handshake.hs_client_hello,
        after.cs_model.model_handshake.hs_server_selection,
        after.cs_model.model_handshake.hs_keys.ks_shared_secret with
  | Some ch, Some selection, Some shared ->
    B.length shared == 32 /\
    Selected.server_snapshot after selection ch (message before payload)
      (CL.raw_slice payload 32 64) shared
  | _, _, _ -> False

let derived (before after:CS.connection_state) (payload:B.bytes_of_len 128) : GTot prop =
  match before.cs_model.model_handshake.hs_client_hello with
  | Some ch ->
    exists (shared:C.secret) (public:C.x25519_public).
    after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
    CS.client_hello_kex ch C.KexX25519 == Some public /\
    C.x25519_shared (CL.raw_slice payload 32 64) public == Some shared /\
    after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
      Some (K.handshake_secret (K.early_secret B.empty) shared) /\
    after.cs_model.model_handshake.hs_keys.ks_master_secret ==
      Some (K.master_secret (K.handshake_secret (K.early_secret B.empty) shared))
  | None -> False

let classical (before after:CS.connection_state) (payload:B.bytes) (result:BH.server_flight_result)
  : Lemma
      (requires BH.server_hello_produced before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        ~(CR.client_hello_offers_hybrid before.cs_model.model_handshake.hs_client_hello))
      (ensures BH.classical_server_hello_produced before after payload /\
        B.length payload == 128 /\
        CL.raw_slice payload 0 32 <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst)
  = reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced

let honest (x:X.functions{X.realizes x}) (identity secret:B.bytes)
  (step:HT.step{profile step.before}) (own:C.x25519_private)
  (material:B.bytes_of_len 128) (output:BH.flight_output) (result:BH.server_flight_result)
  : Lemma
      (requires HT.valid identity secret step /\ step.action == HT.Flight result material output /\
        step.before.cs_model.model_handshake.hs_server_hello == None /\
        B.length step.before.cs_model.model_handshake.hs_transcript <= 16640 /\
        (match step.before.cs_model.model_handshake.hs_client_hello with
         | Some ch -> CS.client_hello_kex ch C.KexX25519 == Some (x.public own)
         | None -> False))
      (ensures result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed)
  =
  let seed = CL.raw_slice material 32 64 in
  X.accepts x seed own;
  assert (x.shared seed (x.public own) == C.x25519_shared seed (x.public own));
  assert (CLH.server_x25519_derivable step.before seed);
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced

private let selection_wire_frame (before after:CS.connection_state) (payload:B.bytes)
  : Lemma
      (requires BH.selection_from_payload_correct before after payload)
      (ensures after.cs_wire_log == before.cs_wire_log)
  =
  match before.cs_model.model_handshake.hs_client_hello, before.cs_model.model_config.config_server with
  | Some _, Some _ ->
    Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
    Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
    Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
    Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received
  | _ -> false_elim ()

let state (before:CS.connection_state{profile before}) (after:CS.connection_state)
  (payload:B.bytes_of_len 128) (result:BH.server_flight_result)
  : Lemma
      (requires BH.server_hello_produced before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed))
      (ensures
        Wire.profile (message before payload) /\ snapshot before after payload /\ derived before after payload /\
        CS.server_hello_kex (message before payload) ==
          Some (| C.KexX25519, C.x25519_public_from_private (CL.raw_slice payload 32 64) |) /\
        Install.pending after /\ after.cs_model.model_config == before.cs_model.model_config /\
        after.cs_model.model_handshake.hs_server_hello == Some (message before payload) /\
        Some? after.cs_model.model_handshake.hs_server_selection /\
        (Some?.v after.cs_model.model_handshake.hs_server_selection).server_selected_group == T.X25519 /\
        after.cs_wire_log.raw_sent == B.append before.cs_wire_log.raw_sent (Wire.packet (message before payload)) /\
        after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
        after.cs_model.model_handshake.hs_transcript ==
          B.append before.cs_model.model_handshake.hs_transcript
            (W.serialize_handshake (M.ServerHello (message before payload))) /\
        B.length after.cs_model.model_handshake.hs_transcript <=
          B.length before.cs_model.model_handshake.hs_transcript + 122)
  =
  classical before after payload result;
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
  assert (selected.cs_model.model_handshake.hs_client_hello == before.cs_model.model_handshake.hs_client_hello);
  assert (derived.cs_model.model_handshake.hs_client_hello == before.cs_model.model_handshake.hs_client_hello);
  Seq.append_empty_r before.cs_wire_log.raw_sent;
  Seq.append_empty_r before.cs_wire_log.raw_received;
  Seq.append_empty_r selected.cs_wire_log.raw_sent;
  Seq.append_empty_r selected.cs_wire_log.raw_received;
  Seq.append_empty_r derived.cs_wire_log.raw_received;
  selection_wire_frame before selected payload;
  assert (derived.cs_wire_log == before.cs_wire_log);
  assert (CM.stored_client_hello_kex_group selected == C.KexX25519);
  assert (CM.stored_client_hello_kex_group derived == C.KexX25519);
  assert (CM.stored_client_hello_session_id derived == CM.stored_client_hello_session_id before);
  assert (CM.server_selected_suite derived == CM.server_selected_suite before);
  assert (after.cs_model.model_handshake.hs_server_hello == Some (message before payload));
  assert (Some? after.cs_model.model_handshake.hs_server_selection /\
    (Some?.v after.cs_model.model_handshake.hs_server_selection).server_selected_group == T.X25519);
  Install.from_server_hello before after payload result;
  CM.lemma_server_selected_suite_supported before;
  Hello.constructed (CL.raw_slice payload 0 32)
    (C.x25519_public_from_private (CL.raw_slice payload 32 64))
    (CM.stored_client_hello_session_id before) (CM.server_selected_suite before);
  Hello.length (CL.raw_slice payload 0 32)
    (C.x25519_public_from_private (CL.raw_slice payload 32 64))
    (CM.stored_client_hello_session_id before) (CM.server_selected_suite before);
  W.lemma_serialize_tls_message_handshake (M.ServerHello (message before payload));
  assert (after == CM.sent_server_hello_state derived (message before payload)
    (Wire.packet (message before payload)));
  assert (after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
    after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
      Some (K.handshake_secret (K.early_secret B.empty) shared) /\
    after.cs_model.model_handshake.hs_keys.ks_master_secret ==
      Some (K.master_secret (K.handshake_secret (K.early_secret B.empty) shared)));
  assert (exists (public:C.x25519_public).
    CS.client_hello_kex (Some?.v before.cs_model.model_handshake.hs_client_hello) C.KexX25519 == Some public /\
    C.x25519_shared (CL.raw_slice payload 32 64) public == Some shared)

let written (before:CS.connection_state{profile before}) (after:CS.connection_state)
  (payload:B.bytes_of_len 128) (result:BH.server_flight_result) (output:BH.flight_output)
  : Lemma
      (requires BH.server_hello_produced before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        BH.flight_output_correct before after result output)
      (ensures
        CPI.output_prefix output.network output.requested == Wire.packet (message before payload) /\
        SZ.v output.requested == B.length (Wire.packet (message before payload)) /\
        History.bytes_exact_prefix (CPI.output_prefix output.network output.written)
          (Wire.packet (message before payload)))
  =
  state before after payload result;
  Seq.lemma_eq_elim after.cs_wire_log.raw_sent
    (B.append before.cs_wire_log.raw_sent (CPI.output_prefix output.network output.requested));
  SP.lemma_append_inj before.cs_wire_log.raw_sent (Wire.packet (message before payload))
    before.cs_wire_log.raw_sent (CPI.output_prefix output.network output.requested);
  Seq.lemma_eq_intro (CPI.output_prefix output.network output.written)
    (Seq.slice (Wire.packet (message before payload)) 0 (SZ.v output.written))

let actual (identity secret:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid identity secret step /\ profile step.before /\ HT.Flight? step.action)
      (ensures
        (match step.action with
         | HT.Flight result payload output ->
           if result = BH.ServerFlightOk || result = BH.ServerFlightTransportFailed then
             Wire.profile (message step.before payload) /\ Install.pending step.after /\
             CPI.output_prefix output.network output.requested == Wire.packet (message step.before payload) /\
             History.bytes_exact_prefix (HT.step_sent step.before.cs_wire_log.raw_sent step.action)
               (B.append step.before.cs_wire_log.raw_sent (Wire.packet (message step.before payload)))
           else output.requested == 0sz /\ output.written == 0sz /\
             HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent
         | _ -> False))
  =
  match step.action with
  | HT.Flight result payload output ->
    if result = BH.ServerFlightOk || result = BH.ServerFlightTransportFailed then (
      state step.before step.after payload result;
      written step.before step.after payload result output;
      Atlas.KeySchedule.ClientFlightTransport.prefix_prepend step.before.cs_wire_log.raw_sent
        (CPI.output_prefix output.network output.written) (Wire.packet (message step.before payload))
    ) else (
      Seq.lemma_eq_intro (CPI.output_prefix output.network output.written) B.empty;
      Seq.append_empty_r step.before.cs_wire_log.raw_sent
    )
  | _ -> false_elim ()
