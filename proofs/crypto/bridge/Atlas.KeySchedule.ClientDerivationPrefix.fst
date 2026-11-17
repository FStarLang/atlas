module Atlas.KeySchedule.ClientDerivationPrefix

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module HL = TLS13.Impl.Handle.Local
module Install = Atlas.KeySchedule.ClientKeyInstallation
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module K = TLS13.Keys
module L = FStar.List.Tot
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription
module SH = TLS13.Wire.Generated.ServerHello
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module X = Atlas.KeySchedule.X25519
module Post = Atlas.KeySchedule.ClientPostHello
module Flight = Atlas.KeySchedule.ClientFlight
module Stream = Atlas.KeySchedule.ClientFlightStream
module History = Common.TCP.History

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
  st.cs_model.model_handshake.hs_keys.ks_handshake_secret == None /\
  st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
  st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None

let frame (before after:CS.connection_state) : prop =
  after.cs_model.model_config == before.cs_model.model_config /\
  after.cs_model.model_control == before.cs_model.model_control /\
  after.cs_model.model_handshake.hs_transcript == before.cs_model.model_handshake.hs_transcript /\
  after.cs_model.model_handshake.hs_buffers == before.cs_model.model_handshake.hs_buffers /\
  after.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
  after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
    before.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
  after.cs_model.model_record == before.cs_model.model_record /\
  after.cs_wire_log == before.cs_wire_log

let derived (before:CS.connection_state{pending before}) (shared:C.kex_shared_secret_any)
  : Lemma
      (let after = CM.derived_shared_secret_state before shared in
       Prefix.pending after /\ frame before after /\
       after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
       after.cs_model.model_handshake.hs_keys.ks_early_secret == Some (K.early_secret B.empty) /\
       after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
         Some (K.handshake_secret (K.early_secret B.empty) shared) /\
       after.cs_model.model_handshake.hs_keys.ks_master_secret ==
         Some (K.master_secret (K.handshake_secret (K.early_secret B.empty) shared)))
  =
  Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
  Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received

let selected (step:HT.step{HT.valid step /\ HT.Local? step.action /\ pending step.before})
  : GTot (shared:option C.kex_shared_secret_any{
      Install.kind step == CT.LocalDeriveSharedSecret /\
      step.final_history == step.history /\ HT.write_complete step.action /\
      (match shared with
       | None ->
         not (HT.continuing step.action) /\
         step.after == CM.local_fail_state step.before CM.tls_unexpected_message_error
       | Some shared ->
         HT.continuing step.action /\
         step.after == CM.derived_shared_secret_state step.before shared /\
         CS.legal_event step.before.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared)) /\
         Prefix.pending step.after /\ frame step.before step.after)})
  =
  match step.action with
  | HT.Local result network _ ->
    assert (Client.local_action_enabled step.before (B.length network) 0 CT.LocalDeriveSharedSecret);
    assert (Install.kind step == CT.LocalDeriveSharedSecret);
    assert (result.DS.ready_local_processed);
    assert (HL.local_execution_result step.before step.after CT.LocalDeriveSharedSecret
      result.ready_local_resp (B.length network));
    if result.ready_local_resp.CT.status = CT.StepOk then (
      let shared = ID.indefinite_description_ghost C.kex_shared_secret_any
        (fun shared ->
          step.after == CM.derived_shared_secret_state step.before shared /\
          CS.legal_event step.before.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared))) in
      derived step.before shared;
      Some shared
    ) else None
  | _ -> false_elim ()

let receipt (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ final_history == history /\
    last == DS.DriverWorkflowExhausted
  else match steps with
  | [] -> False
  | first::rest ->
    first.before == before /\ first.history == history /\ HT.valid first /\
    HT.Local? first.action /\ Install.kind first == CT.LocalDeriveSharedSecret /\
    first.final_history == history /\ HT.write_complete first.action /\
    (if HT.continuing first.action then
       (match rest with
       | [] -> False
       | drained::tail ->
         (exists (shared:C.kex_shared_secret_any).
           first.after == CM.derived_shared_secret_state before shared /\
           CS.legal_event before.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared))) /\
         Prefix.pending first.after /\ frame before first.after /\
         HT.valid drained /\ HT.Drained? drained.action /\
         drained.before == first.after /\ drained.after == first.after /\
         drained.history == history /\ drained.final_history == history /\
         HT.follows first.after after history final_history tail /\
         (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False))
     else
       rest == [] /\ after == CM.local_fail_state before CM.tls_unexpected_message_error /\
       final_history == history /\ last == DS.DriverWorkflowStepFailed)

let extract (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures receipt before after history final_history steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | [] -> false_elim ()
  | first::rest ->
    assert (HT.Local? first.action);
    let shared = selected first in
    match shared with
    | None ->
      (match first.action with | HT.Local _ _ _ -> () | _ -> false_elim ())
    | Some shared ->
      match rest with
      | [] -> false_elim ()
      | drained::tail ->
        assert (HT.Drained? drained.action);
        Prefix.drain_stutters drained.before drained.after;
        Workflow.local_continues fuel after first drained;
        assert (L.append [first;drained] tail == first::drained::tail)
          by (FStar.Tactics.trefl ());
        assert (Workflow.replay_status (fuel-1) after tail == Some last);
        assert (exists (shared:C.kex_shared_secret_any).
          first.after == CM.derived_shared_secret_state before shared /\
          CS.legal_event before.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared)));
        assert (Prefix.pending first.after /\ frame before first.after);
        assert (HT.valid drained /\ HT.Drained? drained.action /\
          drained.before == first.after /\ drained.after == first.after /\
          drained.history == history /\ drained.final_history == history);
        assert (HT.follows first.after after history final_history tail);
        assert (receipt before after history final_history (first::drained::tail) fuel last)
          by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ())

let x25519 (before:CS.connection_state{pending before})
  (start:CS.handshake_start) (hello:SH.serverHello) (seed:C.x25519_private)
  (peer:C.x25519_public) (shared:C.kex_shared_secret_any)
  : Lemma
      (requires before.cs_model.model_handshake.hs_start == Some start /\
        before.cs_model.model_handshake.hs_server_hello == Some hello /\
        start.start_client_key_share_private == Some seed /\
        CS.server_hello_kex hello == Some (| C.KexX25519, peer |) /\
        CS.legal_event before.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared)))
      (ensures B.length shared == 32 /\
        (match C.x25519_shared seed peer with | None -> False | Some value -> value == shared))
  =
  assert (CS.start_kex_private start C.KexX25519 == Some seed);
  assert (C.widen_secret (C.kex_shared C.KexX25519 seed peer) == Some shared);
  C.lemma_widen_secret (C.x25519_shared seed peer);
  match C.x25519_shared seed peer with
  | None -> false_elim ()
  | Some _ -> ()

let succeeds (step:HT.step{HT.valid step /\ HT.Local? step.action /\ pending step.before})
  : Lemma
      (requires CLH.client_x25519_derivable step.before)
      (ensures HT.continuing step.action /\ Some? (selected step))
  =
  let shared = selected step in
  match step.action with
  | HT.Local result network _ ->
    assert (result.DS.ready_local_processed);
    assert (HL.local_execution_result step.before step.after CT.LocalDeriveSharedSecret
      result.ready_local_resp (B.length network));
    assert (result.ready_local_resp.CT.status == CT.StepOk);
    (match shared with | None -> false_elim () | Some _ -> ())
  | _ -> false_elim ()

let honest (f:X.functions{X.realizes f})
  (step:HT.step{HT.valid step /\ HT.Local? step.action /\ pending step.before})
  (start:CS.handshake_start) (hello:SH.serverHello) (own peer:C.x25519_private)
  : Ghost C.secret
      (requires step.before.cs_model.model_handshake.hs_start == Some start /\
        step.before.cs_model.model_handshake.hs_server_hello == Some hello /\
        step.before.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, f.public peer |))
      (ensures (fun shared ->
        f.shared own (f.public peer) == Some shared /\
        selected step == Some shared /\
        step.after == CM.derived_shared_secret_state step.before shared /\
        Prefix.pending step.after /\ frame step.before step.after /\
        HT.continuing step.action /\ HT.write_complete step.action /\
        step.final_history == step.history))
  =
  X.accepts f own peer;
  assert (CLH.client_x25519_derivable step.before);
  succeeds step;
  match selected step with
  | None -> false_elim ()
  | Some shared ->
    x25519 step.before start hello own (f.public peer) shared;
    shared

let installation_receipt (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : GTot prop =
  receipt before after history final_history steps fuel last /\
  (if fuel > 0 then
     match steps with
     | first::_::tail ->
       if HT.continuing first.action then
         exists (shared:C.kex_shared_secret_any).
           first.after == CM.derived_shared_secret_state before shared /\
           Prefix.receipt (CM.derived_shared_secret_state before shared) 0 (fuel-1) last
             after history final_history tail
       else True
     | _ -> True
   else True)

let installations (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures installation_receipt before after history final_history steps fuel last)
  =
  extract before after history final_history steps fuel last;
  if fuel > 0 then
    match steps with
    | first::_::tail ->
      if HT.continuing first.action then (
        let shared = ID.indefinite_description_ghost C.kex_shared_secret_any
          (fun shared -> first.after == CM.derived_shared_secret_state before shared /\
            CS.legal_event before.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared))) in
        derived before shared;
        Prefix.extract (CM.derived_shared_secret_state before shared) (fuel-1) last after history final_history tail;
        FStar.Classical.exists_intro
          (fun shared ->
            first.after == CM.derived_shared_secret_state before shared /\
            Prefix.receipt (CM.derived_shared_secret_state before shared) 0 (fuel-1) last
              after history final_history tail) shared
      )
    | _ -> ()

let server_traffic (shared:C.secret) (hello:B.bytes) : GTot C.secret =
  K.server_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty) shared)
    (C.sha256 hello)

let completion_receipt (flight:Flight.server_flight) (shared:C.secret)
  (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : GTot prop =
  receipt before after history final_history steps fuel last /\
  (if fuel > 0 then
     match steps with
     | first::_::tail ->
       first.after == CM.derived_shared_secret_state before shared /\
       Post.receipt flight (CM.derived_shared_secret_state before shared)
         after history final_history tail (fuel-1) last
     | _ -> False
   else True)

let from_stream (f:X.functions{X.realizes f}) (flight:Flight.server_flight) (shared:C.secret)
  (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (start:CS.handshake_start) (hello:SH.serverHello) (own peer:C.x25519_private)
  (history final_history:RT.trace) (received:B.bytes) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status) (capacity:nat{58 <= capacity})
  : Lemma
      (requires before.cs_model.model_handshake.hs_start == Some start /\
        before.cs_model.model_handshake.hs_server_hello == Some hello /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, f.public peer |) /\
        f.shared own (f.public peer) == Some shared /\
        before.cs_model.model_handshake.hs_client_finished == None /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        before.cs_model.model_handshake.hs_transcript == flight.hello /\
        HT.follows before after history final_history steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.output_capacity capacity steps /\
        (3 <= fuel ==>
          History.bytes_exact_prefix (HT.received received steps)
            (B.append before.cs_wire_log.raw_received
              (Stream.wire_prefix flight (CS.negotiated_aead_alg before.cs_model.model_handshake)
                (server_traffic shared flight.hello) 4))))
      (ensures completion_receipt flight shared before after history final_history steps fuel last)
  =
  extract before after history final_history steps fuel last;
  if fuel > 0 then
    match steps with
    | [] -> false_elim ()
    | first::rest ->
      let actual = honest f first start hello own peer in
      assert (actual == shared);
      match rest with
      | [] -> false_elim ()
      | drained::tail ->
        let middle = CM.derived_shared_secret_state before shared in
        derived before shared;
        assert (HT.Drained? drained.action);
        assert (L.append [first;drained] tail == first::drained::tail)
          by (FStar.Tactics.trefl ());
        assert (Prefix.local_only [first;drained])
          by (FStar.Tactics.norm [delta_only [`%Prefix.local_only]; iota; zeta]; FStar.Tactics.smt ());
        Prefix.reads_unchanged received [first;drained];
        HT.reads_append received [first;drained] tail;
        assert (HT.output_capacity capacity tail);
        Post.from_stream flight middle after history final_history received tail (fuel-1) last capacity
          (CS.negotiated_aead_alg before.cs_model.model_handshake) (server_traffic shared flight.hello)
