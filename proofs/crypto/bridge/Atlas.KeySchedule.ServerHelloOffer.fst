module Atlas.KeySchedule.ServerHelloOffer

#set-options "--z3rlimit_factor 4"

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

module Production = Atlas.KeySchedule.ServerHelloProduction
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module HybridFlight = Atlas.KeySchedule.ActiveHybridFlight
module Q = TLS13.Impl.ConnectionState.Queries
module CR0 = TLS13.Impl.ConnectionState.Repr
module GSH = TLS13.Wire.Generated.ServerHello_body


#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* Server ServerHello production for the generic client offer.

   [Production.profile] fixes the classical flight by excluding a hybrid
   client offer.  Here the client may offer X25519MLKEM768: the driver then
   runs the hybrid flight iff [BH.uses_hybrid_flight], and the classical flight
   otherwise (a server that does not prefer the hybrid group).  [offer_profile]
   drops the exclusion; [classical_profile] and [hybrid_profile] split it by
   the driver's choice.  Every generalized statement reduces to the original
   one under [Production.profile] (the [*_classical] lemmas). *)

let offer_profile (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
  CM.stored_client_hello_kex_group st == C.KexX25519

let classical_profile (st:CS.connection_state) : prop =
  offer_profile st /\ ~(BH.uses_hybrid_flight st)

let hybrid_profile (st:CS.connection_state) : prop =
  offer_profile st /\ BH.uses_hybrid_flight st

let profile_classical (st:CS.connection_state)
  : Lemma (requires Production.profile st) (ensures offer_profile st /\ classical_profile st) = ()

let classical_offer (before after:CS.connection_state) (payload:B.bytes) (result:BH.server_flight_result)
  : Lemma
      (requires BH.server_hello_produced before after payload result /\
        BH.classical_flight_correct before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed))
      (ensures BH.classical_server_hello_produced before after payload /\
        B.length payload == 128 /\
        CL.raw_slice payload 0 32 <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst)
  = reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced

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

let classical_state (before:CS.connection_state{classical_profile before}) (after:CS.connection_state)
  (payload:B.bytes_of_len 128) (result:BH.server_flight_result)
  : Lemma
      (requires BH.server_hello_produced before after payload result /\
        BH.classical_flight_correct before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed))
      (ensures
        Wire.profile (Production.message before payload) /\ Production.snapshot before after payload /\ Production.derived before after payload /\
        CS.server_hello_kex (Production.message before payload) ==
          Some (| C.KexX25519, C.x25519_public_from_private (CL.raw_slice payload 32 64) |) /\
        Install.pending after /\ after.cs_model.model_config == before.cs_model.model_config /\
        after.cs_model.model_handshake.hs_server_hello == Some (Production.message before payload) /\
        Some? after.cs_model.model_handshake.hs_server_selection /\
        (Some?.v after.cs_model.model_handshake.hs_server_selection).server_selected_group == T.X25519 /\
        after.cs_wire_log.raw_sent == B.append before.cs_wire_log.raw_sent (Wire.packet (Production.message before payload)) /\
        after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
        after.cs_model.model_handshake.hs_transcript ==
          B.append before.cs_model.model_handshake.hs_transcript
            (W.serialize_handshake (M.ServerHello (Production.message before payload))) /\
        B.length after.cs_model.model_handshake.hs_transcript <=
          B.length before.cs_model.model_handshake.hs_transcript + 122)
  =
  classical_offer before after payload result;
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
  assert (after.cs_model.model_handshake.hs_server_hello == Some (Production.message before payload));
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
  W.lemma_serialize_tls_message_handshake (M.ServerHello (Production.message before payload));
  assert (after == CM.sent_server_hello_state derived (Production.message before payload)
    (Wire.packet (Production.message before payload)));
  assert (after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
    after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
      Some (K.handshake_secret (K.early_secret B.empty) shared) /\
    after.cs_model.model_handshake.hs_keys.ks_master_secret ==
      Some (K.master_secret (K.handshake_secret (K.early_secret B.empty) shared)));
  assert (exists (public:C.x25519_public).
    CS.client_hello_kex (Some?.v before.cs_model.model_handshake.hs_client_hello) C.KexX25519 == Some public /\
    C.x25519_shared (CL.raw_slice payload 32 64) public == Some shared)

let classical_written (before:CS.connection_state{classical_profile before}) (after:CS.connection_state)
  (payload:B.bytes_of_len 128) (result:BH.server_flight_result) (output:BH.flight_output)
  : Lemma
      (requires BH.server_hello_produced before after payload result /\
        BH.classical_flight_correct before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        BH.flight_output_correct before after result output)
      (ensures
        CPI.output_prefix output.network output.requested == Wire.packet (Production.message before payload) /\
        SZ.v output.requested == B.length (Wire.packet (Production.message before payload)) /\
        History.bytes_exact_prefix (CPI.output_prefix output.network output.written)
          (Wire.packet (Production.message before payload)))
  =
  classical_state before after payload result;
  Seq.lemma_eq_elim after.cs_wire_log.raw_sent
    (B.append before.cs_wire_log.raw_sent (CPI.output_prefix output.network output.requested));
  SP.lemma_append_inj before.cs_wire_log.raw_sent (Wire.packet (Production.message before payload))
    before.cs_wire_log.raw_sent (CPI.output_prefix output.network output.requested);
  Seq.lemma_eq_intro (CPI.output_prefix output.network output.written)
    (Seq.slice (Wire.packet (Production.message before payload)) 0 (SZ.v output.written))

let classical_actual (identity secret:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid identity secret step /\ classical_profile step.before /\ HT.Flight? step.action)
      (ensures
        (match step.action with
         | HT.Flight result payload output ->
           if result = BH.ServerFlightOk || result = BH.ServerFlightTransportFailed then
             Wire.profile (Production.message step.before payload) /\ Install.pending step.after /\
             CPI.output_prefix output.network output.requested == Wire.packet (Production.message step.before payload) /\
             History.bytes_exact_prefix (HT.step_sent step.before.cs_wire_log.raw_sent step.action)
               (B.append step.before.cs_wire_log.raw_sent (Wire.packet (Production.message step.before payload)))
           else output.requested == 0sz /\ output.written == 0sz /\
             HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent
         | _ -> False))
  =
  match step.action with
  | HT.Flight result payload output ->
    if result = BH.ServerFlightOk || result = BH.ServerFlightTransportFailed then (
      classical_state step.before step.after payload result;
      classical_written step.before step.after payload result output;
      Atlas.KeySchedule.ClientFlightTransport.prefix_prepend step.before.cs_wire_log.raw_sent
        (CPI.output_prefix output.network output.written) (Wire.packet (Production.message step.before payload))
    ) else (
      Seq.lemma_eq_intro (CPI.output_prefix output.network output.written) B.empty;
      Seq.append_empty_r step.before.cs_wire_log.raw_sent
    )
  | _ -> false_elim ()

(* The hybrid ServerHello record the driver sends: the wire bytes of
   [HybridFlight.flight] (independent of the transport capacity). *)
let hybrid_raw (before:CS.connection_state) (payload:B.bytes_of_len 128) : GTot B.bytes =
  if ID.strong_excluded_middle (HybridFlight.enabled before) &&
     CL.raw_slice payload 0 32 <> GSH.serverHello_body_cst
  then (let _,_,raw = HybridFlight.flight before payload 0 in raw)
  else B.empty

let hybrid_produced (step:HT.step) : GTot prop =
  match step.action with
  | HT.Flight result payload output ->
    if result = BH.ServerFlightOk || result = BH.ServerFlightTransportFailed then
      CPI.output_prefix output.network output.requested == hybrid_raw step.before payload /\
      History.bytes_exact_prefix (HT.step_sent step.before.cs_wire_log.raw_sent step.action)
        (B.append step.before.cs_wire_log.raw_sent (hybrid_raw step.before payload))
    else output.requested == 0sz /\ output.written == 0sz /\
      HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent
  | _ -> False

private let flight_raw (before:CS.connection_state{HybridFlight.enabled before}) (p:HybridFlight.material) (cap:nat)
  : Lemma (let _,_,raw = HybridFlight.flight before p cap in raw == hybrid_raw before p) = ()

let hybrid_actual (identity secret:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid identity secret step /\ BH.uses_hybrid_flight step.before /\ HT.Flight? step.action)
      (ensures hybrid_produced step /\
        (match step.action with
         | HT.Flight result payload output ->
           HybridFlight.enabled step.before /\ CL.raw_slice payload 0 32 <> GSH.serverHello_body_cst /\
           (let r,t,raw = HybridFlight.flight step.before payload (SZ.v output.written) in
            step.after == t /\ result == r /\ raw == hybrid_raw step.before payload)
         | _ -> False))
  =
  match step.action with
  | HT.Flight status payload out ->
    let before = step.before in
    let cap = SZ.v out.written in
    HybridFlight.native identity secret step payload status out cap;
    HybridFlight.correct before payload cap;
    flight_raw before payload cap;
    let raw = hybrid_raw before payload in
    let requested = CPI.output_prefix out.network out.requested in
    Seq.lemma_eq_elim step.after.cs_wire_log.raw_sent (B.append before.cs_wire_log.raw_sent requested);
    SP.lemma_append_inj before.cs_wire_log.raw_sent raw before.cs_wire_log.raw_sent requested;
    Seq.lemma_eq_elim raw requested;
    if status = BH.ServerFlightOk || status = BH.ServerFlightTransportFailed then (
      Seq.lemma_eq_intro (CPI.output_prefix out.network out.written) (Seq.slice raw 0 cap);
      Atlas.KeySchedule.ClientFlightTransport.prefix_prepend before.cs_wire_log.raw_sent
        (CPI.output_prefix out.network out.written) raw
    ) else (
      Seq.lemma_eq_intro (CPI.output_prefix out.network out.written) B.empty;
      Seq.append_empty_r before.cs_wire_log.raw_sent
    )
  | _ -> false_elim ()

(* ServerHelloPrefix for the generic offer. *)
let offer_produced (step:HT.step) : GTot prop =
  if HT.Flight? step.action && BH.uses_hybrid_flight step.before then hybrid_produced step
  else Prefix.produced step

let offer_produced_classical (step:HT.step)
  : Lemma (requires ~(BH.uses_hybrid_flight step.before)) (ensures offer_produced step <==> Prefix.produced step) = ()

let offer_actual (identity secret:B.bytes) (step:HT.step)
  : Lemma (requires HT.valid identity secret step /\ offer_profile step.before /\
      (HT.Flight? step.action \/ HT.StoppedRefresh? step.action))
    (ensures offer_produced step)
  =
  match step.action with
  | HT.Flight _ _ _ ->
    if BH.uses_hybrid_flight step.before then hybrid_actual identity secret step
    else classical_actual identity secret step
  | HT.StoppedRefresh _ _ -> ()
  | _ -> false_elim ()

let offer_receipt (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status) : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ last == Workflow.HandshakeExhausted
  else match steps with
  | [] -> False
  | first::tail ->
    first.before == before /\ HT.valid identity secret first /\ offer_produced first /\
    (match first.action with
     | HT.Flight result _ _ ->
       if result = BH.ServerFlightOk then
         HT.follows identity secret first.after after tail /\
         (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False)
       else tail == [] /\ after == first.after /\
         last == (if result = BH.ServerFlightTransportFailed
                  then Workflow.HandshakeTransportFailed else Workflow.HandshakeStepFailed)
     | HT.StoppedRefresh reason _ ->
       tail == [] /\ after == before /\ last == Prefix.refresh_status reason
     | _ -> False)

let offer_extract (identity secret:B.bytes) (before:CS.connection_state{offer_profile before})
  (after:CS.connection_state) (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures offer_receipt identity secret before after steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | [] -> false_elim ()
  | first::tail ->
    assert (HT.follows identity secret first.after after tail);
    (match first.action with
     | HT.Flight result _ _ ->
       offer_actual identity secret first;
       if result = BH.ServerFlightOk then (
         assert (Workflow.replay_status (fuel-1) after tail == Some last)
       ) else (
         assert (tail == []);
         assert (after == first.after)
       )
     | HT.StoppedRefresh reason _ ->
       assert (tail == []);
       assert (after == first.after /\ first.after == before);
       (match reason with
        | HT.RefreshRandomFailed -> ()
        | HT.RefreshSelectionNotReady -> ()
        | HT.RefreshSentinelCollision -> ())
     | _ -> false_elim ());
    assert (offer_receipt identity secret before after (first::tail) fuel last)
      by (FStar.Tactics.norm [delta_only [`%offer_receipt]; iota; zeta]; FStar.Tactics.smt ())

let offer_reads_unchanged (identity secret received:B.bytes) (before:CS.connection_state{offer_profile before})
  (after:CS.connection_state) (steps:list HT.step) (fuel:pos) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.reads_from received steps)
      (ensures
        (match steps with
         | first::tail ->
           HT.step_received received first.action == received /\
           HT.reads_from received tail /\ HT.received received steps == HT.received received tail
         | _ -> False))
  =
  offer_extract identity secret before after steps fuel last;
  match steps with
  | first::_ ->
    (match first.action with
     | HT.Flight _ _ _ | HT.StoppedRefresh _ _ -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()


let offer_receipt_classical (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status)
  : Lemma (requires Production.profile before)
    (ensures offer_receipt identity secret before after steps fuel last <==>
      Prefix.receipt identity secret before after steps fuel last)
  =
  match steps with
  | first::_ -> FStar.Classical.move_requires offer_produced_classical first
  | [] -> ()
