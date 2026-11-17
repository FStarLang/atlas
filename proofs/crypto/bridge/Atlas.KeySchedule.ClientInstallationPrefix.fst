module Atlas.KeySchedule.ClientInstallationPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module DR = TLS13.Impl.Client.DrainReplay
module Crypto = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module Install = Atlas.KeySchedule.ClientKeyInstallation
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module Seq = FStar.Seq
module Records = Atlas.KeySchedule.Records

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
  Some? st.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
  st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
  st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None

let handshake_install (origin:CS.connection_state{pending origin})
  (direction:CS.traffic_direction) : GTot CS.traffic_key_install =
  let hs = origin.cs_model.model_handshake in
  let secret = Some?.v hs.hs_keys.ks_handshake_secret in
  let hash = Crypto.sha256 hs.hs_transcript in
  let traffic = match direction with
    | CS.TrafficWrite -> K.client_handshake_traffic_secret secret hash
    | CS.TrafficRead -> K.server_handshake_traffic_secret secret hash in
  { CS.install_epoch=CS.TrafficHandshake; CS.install_direction=direction;
    CS.install_material=CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs) traffic }

[@@"opaque_to_smt"]
let state (origin:CS.connection_state{pending origin}) (phase:nat{phase <= 2})
  : GTot CS.connection_state =
  if phase = 0 then origin
  else
    let write = CM.installed_traffic_keys_state origin (handshake_install origin CS.TrafficWrite) in
    if phase = 1 then write
    else CM.installed_traffic_keys_state write (handshake_install origin CS.TrafficRead)

let next_kind (phase:nat{phase < 2}) : CT.local_event_kind =
  if phase = 0 then CT.LocalInstallClientHandshakeTrafficKeys
  else CT.LocalInstallServerHandshakeTrafficKeys

let phase_ready (origin:CS.connection_state{pending origin}) (phase:nat{phase < 2})
  (network_len:nat)
  : Lemma (C.local_action_enabled (state origin phase) network_len 0 (next_kind phase))
  =
  reveal_opaque (`%state) state;
  if phase = 0 then () else ()

let legal_material (before:CS.connection_state) (install:CS.traffic_key_install)
  : Lemma
      (requires CS.legal_event before.cs_model (CS.ConnLocalEvent (CS.LocalInstallTrafficKeys install)))
      (ensures CS.traffic_install_matches_key_schedule before.cs_model.model_handshake install)
  =
  match before.cs_model.model_control with
  | CS.ControlHandshaking _ -> ()
  | _ -> ()

let phase_install (origin:CS.connection_state{pending origin}) (phase:nat{phase < 2})
  (install:CS.traffic_key_install)
  : Lemma
      (requires CT.local_event_kind_matches (state origin phase) (next_kind phase) B.empty
          (CS.ConnLocalEvent (CS.LocalInstallTrafficKeys install)) /\
        CS.traffic_install_matches_key_schedule (state origin phase).cs_model.model_handshake install)
      (ensures CM.installed_traffic_keys_state (state origin phase) install == state origin (phase+1))
  =
  reveal_opaque (`%state) state;
  if phase = 0 then () else ()

let selected (origin:CS.connection_state{pending origin}) (phase:nat{phase < 2})
  (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ step.before == state origin phase)
      (ensures Install.kind step == next_kind phase /\ step.after == state origin (phase+1) /\
        step.final_history == step.history /\ HT.continuing step.action /\ HT.write_complete step.action)
  =
  match step.action with
  | HT.Local result network _ ->
    phase_ready origin phase (B.length network);
    assert (Install.kind step == next_kind phase);
    Install.succeeds step;
    let install = Install.recorded step in
    legal_material step.before install;
    phase_install origin phase install
  | _ -> false_elim ()

let drain_stutters (before after:CS.connection_state)
  : Lemma
      (requires before.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
        DR.completed before after)
      (ensures after == before)
  =
  (match C.pending_prefix before with
   | None -> ()
   | Some (msg, _) -> (match msg with
     | M.Certificate _ -> ()
     | M.CertificateVerify _ -> ()
     | M.Finished _ -> ()
     | _ -> ()));
  assert (~(C.pending_dispatch_ready before));
  assert (~(DR.accepted before after))

let phase_control (origin:CS.connection_state{pending origin}) (phase:nat{phase <= 2})
  : Lemma ((state origin phase).cs_model.model_control ==
    CS.ControlHandshaking CS.HsServerHelloReceived)
  =
  reveal_opaque (`%state) state;
  if phase = 0 then () else if phase = 1 then () else ()

let initial_state (origin:CS.connection_state{pending origin})
  : Lemma (state origin 0 == origin)
  = reveal_opaque (`%state) state

let state_frame (origin:CS.connection_state{pending origin}) (phase:nat{phase <= 2})
  : Lemma
      ((state origin phase).cs_model.model_config == origin.cs_model.model_config /\
       (state origin phase).cs_model.model_control == origin.cs_model.model_control /\
       (state origin phase).cs_model.model_handshake.hs_transcript == origin.cs_model.model_handshake.hs_transcript /\
       (state origin phase).cs_model.model_handshake.hs_buffers == origin.cs_model.model_handshake.hs_buffers /\
       (state origin phase).cs_model.model_handshake.hs_client_finished ==
         origin.cs_model.model_handshake.hs_client_finished /\
       (state origin phase).cs_model.model_handshake.hs_keys.ks_handshake_secret ==
         origin.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
       (state origin phase).cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
         origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
       (state origin phase).cs_model.model_handshake.hs_keys.ks_master_secret ==
         origin.cs_model.model_handshake.hs_keys.ks_master_secret /\
       (state origin phase).cs_wire_log == origin.cs_wire_log)
  =
  reveal_opaque (`%state) state;
  Seq.append_empty_r origin.cs_wire_log.raw_sent;
  Seq.append_empty_r origin.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_sent B.empty) origin.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_received B.empty) origin.cs_wire_log.raw_received;
  if phase = 0 then () else if phase = 1 then () else ()

let completed_keys (origin:CS.connection_state{pending origin})
  : Lemma
      (let after = state origin 2 in
       let alg = CS.negotiated_aead_alg origin.cs_model.model_handshake in
       let write = (handshake_install origin CS.TrafficWrite).install_material in
       let read = (handshake_install origin CS.TrafficRead).install_material in
       after.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some write /\
       after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some read /\
       after.cs_model.model_record.record_write ==
         Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 write.traffic_secret /\
       after.cs_model.model_record.record_read ==
         Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 read.traffic_secret)
  = reveal_opaque (`%state) state

let rounds (phase:nat{phase <= 2}) (fuel:nat)
  : count:nat{count <= fuel /\ phase+count <= 2} =
  if fuel < 2-phase then fuel else 2-phase

let rounds_next (phase:nat{phase < 2}) (fuel:pos)
  : Lemma (rounds phase fuel == 1 + rounds (phase+1) (fuel-1))
  = ()

let rec local_only (steps:list HT.step) : prop =
  match steps with
  | [] -> True
  | first::rest -> not (HT.Network? first.action) /\ local_only rest

let rec reads_unchanged (received:B.bytes) (steps:list HT.step)
  : Lemma
      (requires local_only steps)
      (ensures HT.received received steps == received /\ HT.reads_from received steps)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    (match first.action with | HT.Network _ _ _ _ _ -> false_elim () | _ -> ());
    reads_unchanged received rest

let receipt (origin:CS.connection_state{pending origin}) (phase:nat{phase <= 2})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step) : GTot prop =
  let count = rounds phase fuel in
  let front, remaining = L.splitAt (2*count) steps in
  let middle = state origin (phase+count) in
  steps == L.append front remaining /\
  L.length front == 2*count /\
  HT.follows (state origin phase) middle history history front /\
  HT.successful front /\ local_only front /\
  HT.follows middle after history final_history remaining /\
  Workflow.replay_status (fuel-count) after remaining == Some last /\
  (fuel <= 2-phase ==> remaining == [] /\ after == middle /\
    final_history == history /\ last == DS.DriverWorkflowExhausted)

let split_pair (rounds:nat) (first drained:HT.step) (tail:list HT.step)
  : Lemma
      (L.splitAt (2*(rounds+1)) (first::drained::tail) ==
        (first::drained::fst (L.splitAt (2*rounds) tail), snd (L.splitAt (2*rounds) tail)))
  =
  assert (L.splitAt (2*rounds+1) (drained::tail) ==
    (drained::fst (L.splitAt (2*rounds) tail), snd (L.splitAt (2*rounds) tail)))

let prepend_receipt (origin:CS.connection_state{pending origin}) (phase:nat{phase < 2})
  (fuel:pos) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace)
  (first drained:HT.step) (tail:list HT.step)
  : Lemma
      (requires HT.valid first /\ HT.valid drained /\ HT.Local? first.action /\
        first.before == state origin phase /\ first.after == state origin (phase+1) /\
        drained.before == first.after /\ drained.after == first.after /\
        first.history == history /\ first.final_history == history /\
        drained.history == history /\ drained.final_history == history /\
        HT.continuing first.action /\ HT.write_complete first.action /\ HT.Drained? drained.action /\
        receipt origin (phase+1) (fuel-1) last after history final_history tail)
      (ensures receipt origin phase fuel last after history final_history (first::drained::tail))
  =
  let count = rounds (phase+1) (fuel-1) in
  rounds_next phase fuel;
  let front, remaining = L.splitAt (2*count) tail in
  split_pair count first drained tail;
  assert (HT.follows (state origin phase) (state origin (phase+1+count))
    history history (first::drained::front));
  assert (HT.successful (first::drained::front));
  assert (L.length front == 2*count);
  assert (L.length (first::drained::front) == 1 + (1 + L.length front))
    by (FStar.Tactics.trefl ());
  assert (L.length (first::drained::front) == 2*(count+1));
  assert (first::drained::tail == L.append (first::drained::front) remaining)

let rec extract_from (origin:CS.connection_state{pending origin}) (phase:nat{phase <= 2})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires HT.follows (state origin phase) after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures receipt origin phase fuel last after history final_history steps)
      (decreases fuel)
  =
  phase_control origin phase;
  if fuel = 0 then ()
  else if phase = 2 then
    assert (L.splitAt 0 steps == ([],steps))
  else match steps with
  | [] -> ()
  | first::rest ->
    assert (HT.Local? first.action);
    selected origin phase first;
    phase_control origin (phase+1);
    (match rest with
     | [] -> ()
     | drained::tail ->
       assert (HT.Drained? drained.action);
       drain_stutters drained.before drained.after;
       Workflow.local_continues fuel after first drained;
       assert (Workflow.replay_status (fuel-1) after tail == Some last);
       extract_from origin (phase+1) (fuel-1) last after history final_history tail;
       prepend_receipt origin phase fuel last after history final_history first drained tail)

let extract (origin:CS.connection_state{pending origin})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures receipt origin 0 fuel last after history final_history steps)
  =
  initial_state origin;
  extract_from origin 0 fuel last after history final_history steps

let application_pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
  Some? st.cs_model.model_handshake.hs_keys.ks_master_secret /\
  st.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
  Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic

let application_install (origin:CS.connection_state{application_pending origin})
  : GTot CS.traffic_key_install =
  let hs = origin.cs_model.model_handshake in
  let traffic = K.client_application_traffic_secret
    (Some?.v hs.hs_keys.ks_master_secret) (Crypto.sha256 hs.hs_transcript) in
  { CS.install_epoch=CS.TrafficApplication; CS.install_direction=CS.TrafficWrite;
    CS.install_material=CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs) traffic }

[@@"opaque_to_smt"]
let application_state (origin:CS.connection_state{application_pending origin})
  : GTot CS.connection_state =
  CM.installed_traffic_keys_state origin (application_install origin)

let application_model (origin:CS.connection_state{application_pending origin})
  (install:CS.traffic_key_install)
  : Lemma
      (requires CT.local_event_kind_matches origin CT.LocalInstallClientApplicationTrafficKeys B.empty
          (CS.ConnLocalEvent (CS.LocalInstallTrafficKeys install)) /\
        CS.traffic_install_matches_key_schedule origin.cs_model.model_handshake install)
      (ensures CM.installed_traffic_keys_state origin install == application_state origin)
  = reveal_opaque (`%application_state) application_state

let application_selected (origin:CS.connection_state{application_pending origin}) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ step.before == origin)
      (ensures Install.kind step == CT.LocalInstallClientApplicationTrafficKeys /\
        step.after == application_state origin /\ step.final_history == step.history /\
        HT.continuing step.action /\ HT.write_complete step.action)
  =
  match step.action with
  | HT.Local result network _ ->
    assert (C.local_action_enabled origin (B.length network) 0 CT.LocalInstallClientApplicationTrafficKeys);
    Install.succeeds step;
    let install = Install.recorded step in
    legal_material origin install;
    application_model origin install
  | _ -> false_elim ()

let application_frame (origin:CS.connection_state{application_pending origin})
  : Lemma
      (let after = application_state origin in
       let material = (application_install origin).install_material in
       after.cs_model.model_control == origin.cs_model.model_control /\
       after.cs_model.model_config == origin.cs_model.model_config /\
       after.cs_model.model_handshake.hs_transcript == origin.cs_model.model_handshake.hs_transcript /\
       after.cs_model.model_handshake.hs_buffers == origin.cs_model.model_handshake.hs_buffers /\
       after.cs_model.model_handshake.hs_keys ==
         {origin.cs_model.model_handshake.hs_keys with ks_client_application_traffic=Some material} /\
       after.cs_model.model_record == origin.cs_model.model_record /\
       after.cs_wire_log == origin.cs_wire_log)
  =
  reveal_opaque (`%application_state) application_state;
  Seq.append_empty_r origin.cs_wire_log.raw_sent;
  Seq.append_empty_r origin.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_sent B.empty) origin.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_received B.empty) origin.cs_wire_log.raw_received

let application_control (origin:CS.connection_state{application_pending origin})
  : Lemma ((application_state origin).cs_model.model_control ==
    CS.ControlHandshaking CS.HsServerFinishedVerified)
  = reveal_opaque (`%application_state) application_state

#push-options "--fuel 0 --ifuel 0"
let application_receipt (origin:CS.connection_state{application_pending origin})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step) : GTot prop =
  if fuel = 0 then
    steps == [] /\ after == origin /\
    final_history == history /\ last == DS.DriverWorkflowExhausted
  else
    let front, remaining = L.splitAt 2 steps in
    let middle = application_state origin in
    steps == L.append front remaining /\ L.length front == 2 /\
    HT.follows origin middle history history front /\ HT.successful front /\
    HT.follows middle after history final_history remaining /\
    Workflow.replay_status (fuel-1) after remaining == Some last
#pop-options

let local_tail (fuel:pos) (after:CS.connection_state) (first drained:HT.step) (tail:list HT.step)
  : Lemma
      (requires Workflow.entry_active first.before /\ HT.Drained? drained.action /\
        (match first.action with
         | HT.Local result _ _ ->
           result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk /\
           HT.write_complete first.action
         | _ -> False))
      (ensures Workflow.replay_status fuel after (first::drained::tail) ==
        Workflow.replay_status (fuel-1) after tail)
  =
  Workflow.local_continues fuel after first drained;
  assert (L.append [first;drained] tail == first::drained::tail)
    by (FStar.Tactics.trefl ())

let successful_pair (first drained:HT.step)
  : Lemma
      (requires HT.valid first /\ HT.valid drained /\
        first.after == drained.before /\ first.final_history == drained.history /\
        HT.continuing first.action /\ HT.write_complete first.action /\ HT.Drained? drained.action)
      (ensures HT.follows first.before drained.after first.history drained.final_history [first;drained] /\
        HT.successful [first;drained])
  =
  HT.single first;
  HT.single drained;
  HT.append first.before first.after drained.after first.history first.final_history drained.final_history
    [first] [drained];
  assert (L.append [first] [drained] == [first;drained]) by (FStar.Tactics.trefl ())

#push-options "--fuel 0 --ifuel 0"
let application_receipt_intro (origin:CS.connection_state{application_pending origin})
  (fuel:pos) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace)
  (first drained:HT.step) (tail:list HT.step)
  : Lemma
      (requires HT.follows origin (application_state origin) history history [first;drained] /\
        HT.successful [first;drained] /\
        HT.follows (application_state origin) after history final_history tail /\
        Workflow.replay_status (fuel-1) after tail == Some last)
      (ensures application_receipt origin fuel last after history final_history (first::drained::tail))
  =
  assert (L.splitAt 0 tail == ([],tail)) by (FStar.Tactics.trefl ());
  split_pair 0 first drained tail;
  assert (L.splitAt 2 (first::drained::tail) == ([first;drained],tail));
  assert (L.length [first;drained] == 2) by (FStar.Tactics.trefl ());
  assert (L.append [first;drained] tail == first::drained::tail)
    by (FStar.Tactics.trefl ())
#pop-options

let application_extract (origin:CS.connection_state{application_pending origin})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures application_receipt origin fuel last after history final_history steps)
  =
  if fuel = 0 then ()
  else match steps with
  | [] -> ()
  | first::rest ->
    assert (HT.Local? first.action);
    application_selected origin first;
    application_control origin;
    (match rest with
     | [] -> ()
     | drained::tail ->
       assert (HT.Drained? drained.action);
       DR.blocked_not_ready drained.before;
       assert (~(DR.accepted drained.before drained.after));
       assert (drained.after == drained.before);
       local_tail fuel after first drained tail;
       successful_pair first drained;
       application_receipt_intro origin fuel last after history final_history first drained tail)
