module Atlas.KeySchedule.ClientInitialPrefix

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Q = TLS13.Impl.ConnectionState.Queries
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module Connect = TLS13.Impl.Client.Driver.Connect
module Startup = Atlas.KeySchedule.ClientStartup
module Hello = Atlas.KeySchedule.ClientHelloPrefix
module Production = Atlas.KeySchedule.ClientHelloProduction
module KEX = TLS13.KEX
module ID = FStar.IndefiniteDescription
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (st:CS.connection_state) : prop =
  Q.client_start_ready st /\
  st.cs_model.model_handshake.hs_client_hello == None /\
  B.length st.cs_model.model_handshake.hs_transcript <= Bounds.max_transcript_len - Bounds.max_client_hello_len /\
  CS.protected_handshake_buffer_empty st.cs_model /\
  st.cs_model.model_handshake.hs_keys.ks_handshake_secret == None /\
  st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
  st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None

let initial (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  : Lemma (pending (CS.initial config))
  = ()

let selected_pending (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (draws:RT.trace) (capacity:nat{1766 <= capacity})
  : Lemma
      (requires Startup.selected before after draws)
      (ensures Hello.pending after capacity)
  =
  Startup.selected_frame before after draws;
  reveal_opaque (`%Startup.selected) Startup.selected;
  let start = ID.indefinite_description_ghost CS.handshake_start
    (fun start -> after == CM.started_handshake_state before start) in
  assert (after.cs_model.model_handshake.hs_client_hello == None)

let selected_message (before initialized after:CS.connection_state) (draws:RT.trace)
  (start:CS.handshake_start{CM.valid_start start})
  : Lemma
      (requires Startup.selected before initialized draws /\
        initialized.cs_model.model_handshake.hs_start == Some start /\
        after == CM.sent_client_hello_state initialized (CM.client_hello_of_start start) (Production.packet start))
      (ensures exists (own:C.x25519_private).
        start.start_client_key_share_private == Some own /\
        start.start_client_key_share_public == C.x25519_public_from_private own /\
        Some? start.start_client_hybrid_private == KEX.client_offers_hybrid /\
        after.cs_model.model_handshake.hs_start == Some start /\
        after.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
        CS.client_hello_kex (CM.client_hello_of_start start) C.KexX25519 ==
          Some (C.x25519_public_from_private own) /\
        after.cs_model.model_handshake.hs_transcript ==
          B.append before.cs_model.model_handshake.hs_transcript
            (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start))) /\
        after.cs_wire_log.raw_sent == B.append before.cs_wire_log.raw_sent (Production.packet start) /\
        after.cs_wire_log.raw_received == before.cs_wire_log.raw_received)
  =
  Startup.selected_frame before initialized draws;
  Production.state initialized after start;
  reveal_opaque (`%Startup.selected) Startup.selected

let receipt (capacity:nat) (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) : GTot prop =
  Startup.receipt before after history final_history steps fuel last /\
  (if fuel = 0 then True
   else match steps with
   | first::rest ->
     (match first.action with
      | HT.Local result _ _ ->
        if result.ready_local_resp.status = CT.StepOk then
          match rest with
          | drained::tail ->
            Hello.pending first.after capacity /\
            Hello.receipt capacity first.after after first.final_history final_history tail (fuel-1) last
          | [] -> False
        else True
      | _ -> False)
   | [] -> False)

let extract (capacity:nat{1766 <= capacity}) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history steps /\ HT.output_capacity capacity steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures receipt capacity before after history final_history steps fuel last)
  =
  if fuel = 0 then Startup.extract before after history final_history steps fuel last
  else
  let remaining : nat = fuel-1 in
  Startup.extract before after history final_history steps fuel last;
  match steps with
  | first::rest ->
    let draws = ID.indefinite_description_ghost RT.trace
      (Startup.outcome before after history final_history first rest fuel last) in
    (match first.action with
     | HT.Local result _ _ ->
       if result.ready_local_resp.status = CT.StepOk then (
         selected_pending before first.after draws capacity;
         match rest with
         | drained::tail ->
           assert (HT.output_capacity capacity tail);
           Hello.extract capacity first.after after first.final_history final_history tail remaining last
         | [] -> false_elim ()
       )
     | _ -> false_elim ())
  | [] -> false_elim ()

let public_initial (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  : Lemma
      (requires HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps)
      (ensures
        (match last with
         | None -> steps == [] /\ after == CS.initial config /\ final_history == history /\
           status == DS.DriverWorkflowStepFailed
         | Some inner -> receipt 20000 (CS.initial config) after history final_history steps fuel inner))
  =
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  initial config;
  match last with
  | None -> ()
  | Some inner -> extract 20000 (CS.initial config) after history final_history steps fuel inner

let no_client_hello (steps:list HT.step) : prop =
  match steps with
  | _::_::send::_ ->
    (match send.action with
     | HT.Local result _ _ -> result.ready_local_resp.status <> CT.StepOk
     | _ -> False)
  | _ -> True

let public_no_hello (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  : Lemma
      (requires HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps /\
        no_client_hello steps)
      (ensures HT.sent B.empty steps == B.empty /\
        (match last with
         | None -> steps == [] /\ after == CS.initial config /\ final_history == history /\
             status == DS.DriverWorkflowStepFailed
         | Some inner -> receipt 20000 (CS.initial config) after history final_history steps fuel inner))
  =
  public_initial config after history final_history steps fuel status last;
  match last with
  | None -> ()
  | Some inner ->
    if fuel = 0 then ()
    else match steps with
    | first::rest ->
      let draws = ID.indefinite_description_ghost RT.trace
        (Startup.outcome (CS.initial config) after history final_history first rest fuel inner) in
      assert (HT.step_sent B.empty first.action == B.empty);
      (match first.action with
       | HT.Local result _ _ ->
         if result.ready_local_resp.status = CT.StepOk then (
           Startup.selected_frame (CS.initial config) first.after draws;
           match rest with
           | drained::tail ->
             assert (HT.Drained? drained.action);
             (match tail with
              | [] -> ()
              | send::more ->
                assert (Hello.receipt 20000 first.after after first.final_history final_history tail (fuel-1) inner);
                assert (more == []);
                assert (HT.step_sent B.empty send.action == B.empty);
                assert (HT.sent B.empty tail == B.empty));
             assert (HT.sent B.empty rest == B.empty)
           | [] -> false_elim ()
         ) else assert (rest == [])
       | _ -> false_elim ())
    | [] -> false_elim ()

let client_hello_shape (steps:list HT.step) : prop =
  match steps with
  | first::drained::send::_ ->
    HT.Drained? drained.action /\
    (match first.action, send.action with
     | HT.Local startup _ _, HT.Local hello _ _ ->
       startup.ready_local_resp.status == CT.StepOk /\ hello.ready_local_resp.status == CT.StepOk
     | _, _ -> False)
  | _ -> False

private let nonempty_fuel (fuel:nat) (after:CS.connection_state) (first:HT.step) (rest:list HT.step)
  (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::rest) == Some last)
      (ensures fuel > 0)
  = ()

let public_hello_shape (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  : Lemma
      (requires HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps /\
        not (no_client_hello steps))
      (ensures 2 <= fuel /\ Some? last /\ client_hello_shape steps)
  =
  public_initial config after history final_history steps fuel status last;
  match last with
  | None -> false_elim ()
  | Some inner ->
    if fuel = 0 then false_elim ()
    else match steps with
    | first::rest ->
      let draws = ID.indefinite_description_ghost RT.trace
        (Startup.outcome (CS.initial config) after history final_history first rest fuel inner) in
      (match first.action with
       | HT.Local result _ _ ->
         if result.ready_local_resp.status <> CT.StepOk then (
           assert (rest == []);
           false_elim ()
         ) else
           match rest with
           | drained::tail ->
             (match tail with
              | send::more ->
                assert (Hello.receipt 20000 first.after after first.final_history final_history tail (fuel-1) inner);
                nonempty_fuel (fuel-1) after send more inner
              | [] -> false_elim ())
           | [] -> false_elim ()
       | _ -> false_elim ())
    | [] -> false_elim ()
