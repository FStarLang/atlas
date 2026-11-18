module Atlas.KeySchedule.ClientStartup

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Q = TLS13.Impl.ConnectionState.Queries
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module HL = TLS13.Impl.Handle.Local
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module Seq = FStar.Seq
module KEX = TLS13.KEX
module SZ = FStar.SizeT
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module Flight = Atlas.KeySchedule.ClientFlight

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

[@@"opaque_to_smt"]
let selected (before after:CS.connection_state) (draws:RT.trace) : prop =
  CLH.successful_draws draws /\
  exists (start:CS.handshake_start) (own:C.x25519_private).
    after == CM.started_handshake_state before start /\
    CM.can_start_handshake before start /\
    start.start_client_key_share_private == Some own /\
    start.start_client_key_share_public == C.x25519_public_from_private own /\
    Some? start.start_client_hybrid_private == KEX.client_offers_hybrid /\
    draws == CLH.start_draws start

#push-options "--fuel 4"
let selected_seed (before:CS.connection_state) (start:CS.handshake_start)
  : Lemma
      (requires CM.can_start_handshake before start /\ CLH.successful_draws (CLH.start_draws start) /\
        Some? start.start_client_hybrid_private == KEX.client_offers_hybrid)
      (ensures selected before (CM.started_handshake_state before start) (CLH.start_draws start))
  =
  reveal_opaque (`%selected) selected;
  assert (Some? start.start_client_key_share_private);
  let own = Some?.v start.start_client_key_share_private in
  Seq.lemma_eq_elim start.start_client_key_share_public (C.x25519_public_from_private own)
#pop-options

private let zero_written (written requested:SZ.t)
  : Lemma
      (requires requested == 0sz /\ SZ.v written <= SZ.v requested)
      (ensures written == 0sz)
  =
  SZ.size_uint_to_t_inj 0;
  SZ.size_v_inj written

let actual (step:HT.step)
  : Ghost RT.trace
      (requires HT.valid step /\ HT.Local? step.action /\ Q.client_start_ready step.before)
      (ensures (fun draws ->
        step.final_history == L.append step.history draws /\ HT.write_complete step.action /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_processed /\ result.ready_local_action.next_local_kind == CT.LocalStartHandshake /\
           HL.startup_response step.before step.after result.ready_local_resp draws /\
           result.ready_local_resp.network_out_len == 0sz /\ result.ready_local_resp.app_out_len == 0sz /\
           (if result.ready_local_resp.status = CT.StepOk then
              selected step.before step.after draws /\ CLH.successful_draws draws
            else
              result.ready_local_resp.status == CT.IllegalTransition /\
              step.after == CM.local_fail_state step.before CM.tls_unexpected_message_error /\
              not (CLH.successful_draws draws) /\
              L.map (fun event -> event.RT.width) draws ==
                L.append [32;32;32] (if KEX.client_offers_hybrid then [96] else []))
         | _ -> False)))
  =
  match step.action with
  | HT.Local result network _ ->
    assert (Client.local_action_enabled step.before (B.length network) 0 CT.LocalStartHandshake);
    assert (result.ready_local_action.next_local_kind == CT.LocalStartHandshake /\ result.ready_local_processed);
    let draws = ID.indefinite_description_ghost RT.trace
      (fun draws -> step.final_history == L.append step.history draws /\
        HL.startup_response step.before step.after result.ready_local_resp draws) in
    assert (result.ready_local_resp.network_out_len == 0sz /\ result.ready_local_resp.app_out_len == 0sz);
    assert (SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.network_out_len);
    zero_written result.ready_local_written result.ready_local_resp.network_out_len;
    if result.ready_local_resp.status = CT.StepOk then (
      let start = ID.indefinite_description_ghost CS.handshake_start
        (fun start -> step.after == CM.started_handshake_state step.before start /\
          CM.can_start_handshake step.before start /\ draws == CLH.start_draws start /\
          Some? start.start_client_hybrid_private == KEX.client_offers_hybrid) in
      selected_seed step.before start
    );
    Seq.append_empty_r step.before.cs_wire_log.raw_sent;
    draws
  | _ -> false_elim ()

let selected_frame (before after:CS.connection_state) (draws:RT.trace)
  : Lemma
      (requires selected before after draws)
      (ensures after.cs_model.model_config == before.cs_model.model_config /\
        after.cs_model.model_control == CS.ControlHandshaking CS.HsStarted /\
        Some? after.cs_model.model_handshake.hs_start /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
        after.cs_model.model_handshake.hs_transcript == before.cs_model.model_handshake.hs_transcript /\
        after.cs_wire_log == before.cs_wire_log /\
        (CS.protected_handshake_buffer_empty before.cs_model ==> CS.protected_handshake_buffer_empty after.cs_model))
  =
  reveal_opaque (`%selected) selected;
  let start = ID.indefinite_description_ghost CS.handshake_start
    (fun start -> after == CM.started_handshake_state before start) in
  Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
  Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received

let outcome (before after:CS.connection_state) (history final_history:RT.trace)
  (first:HT.step) (rest:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) (draws:RT.trace) : GTot prop =
    first.final_history == L.append history draws /\
    (match first.action with
     | HT.Local result _ _ ->
       result.ready_local_processed /\ result.ready_local_action.next_local_kind == CT.LocalStartHandshake /\
         HL.startup_response before first.after result.ready_local_resp draws /\
         (if result.ready_local_resp.status = CT.StepOk then
            selected before first.after draws /\
            (match rest with
             | drained::tail ->
               HT.valid drained /\ HT.Drained? drained.action /\ drained.before == first.after /\
               drained.after == first.after /\ drained.history == first.final_history /\
               drained.final_history == first.final_history /\
               HT.follows first.after after first.final_history final_history tail /\
               (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False)
             | [] -> False)
          else rest == [] /\ after == first.after /\ final_history == first.final_history /\
            last == DS.DriverWorkflowStepFailed)
     | _ -> False)

let receipt (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted
  else match steps with
  | first::rest ->
    HT.valid first /\ first.before == before /\ first.history == history /\
    HT.write_complete first.action /\ HT.step_sent before.cs_wire_log.raw_sent first.action == before.cs_wire_log.raw_sent /\
    (exists draws. outcome before after history final_history first rest fuel last draws)
  | [] -> False

let successful_round (fuel:pos) (after:CS.connection_state) (first:HT.step)
  (rest:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::rest) == Some last /\ HT.write_complete first.action /\
        (match first.action with
         | HT.Local result _ _ -> result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk
         | _ -> False))
      (ensures
        (match rest with
         | drained::tail -> HT.Drained? drained.action /\ Workflow.replay_status (fuel-1) after tail == Some last
         | [] -> False))
  = match first.action with | HT.Local _ _ _ -> () | _ -> false_elim ()

let extract (before:CS.connection_state{Q.client_start_ready before})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\
        HT.follows before after history final_history steps /\ Workflow.replay_status fuel after steps == Some last)
      (ensures receipt before after history final_history steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | first::rest ->
    let remaining : nat = fuel-1 in
    let positive_fuel : pos = fuel in
    assert (HT.Local? first.action);
    assert (HT.follows first.after after first.final_history final_history rest);
    let draws = actual first in
    (match first.action with
     | HT.Local result _ _ ->
       if result.ready_local_resp.status = CT.StepOk then (
         successful_round positive_fuel after first rest last;
         selected_frame before first.after draws;
         match rest with
         | drained::tail ->
           assert (HT.Drained? drained.action);
           Flight.empty_drain drained.before drained.after;
           assert (HT.follows first.after after first.final_history final_history tail);
           assert (Workflow.replay_status remaining after tail == Some last)
         | [] -> false_elim ()
       ) else (
         assert (rest == []);
         assert (after == first.after /\ final_history == first.final_history)
       )
     | _ -> false_elim ());
    FStar.Classical.exists_intro (outcome before after history final_history first rest fuel last) draws;
    assert (receipt before after history final_history steps fuel last)
      by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ())
  | [] -> false_elim ()
