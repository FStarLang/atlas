module Atlas.KeySchedule.ClientServerHelloPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module CQ = TLS13.Impl.ConnectionState.Queries
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module SH = TLS13.Wire.Generated.ServerHello
module Receive = Atlas.KeySchedule.ClientServerHello
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module History = Common.TCP.History
module L = FStar.List.Tot
module SZ = FStar.SizeT
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module Flight = Atlas.KeySchedule.ClientFlight
module Stream = Atlas.KeySchedule.ClientFlightStream
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloSent /\
  CS.protected_handshake_buffer_empty st.cs_model /\
  st.cs_model.model_handshake.hs_keys.ks_handshake_secret == None /\
  st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
  st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None

let ready (hello:SH.serverHello) (st:CS.connection_state) : GTot prop =
  CQ.server_hello_ready st (B.length (W.serialize_handshake (M.ServerHello hello)))

let unavailable (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ pending step.before)
      (ensures step.after == step.before /\ step.final_history == step.history /\
        HT.write_complete step.action /\ HT.continuing step.action /\
        (match step.action with
         | HT.Local result _ _ ->
           not result.ready_local_processed /\ not result.ready_local_action.next_local_ready
         | _ -> False))
  =
  match step.action with
  | HT.Local result network _ ->
    assert (~(Client.local_action_enabled step.before (B.length network) 0
      result.ready_local_action.next_local_kind))
  | _ -> false_elim ()

let observed (hello:SH.serverHello) (step:HT.step) : GTot prop =
  step.final_history == step.history /\
  (match step.action with
   | HT.Network _ _ _ _ result ->
     (match result.completed_drive_outcome with
      | BS.DriveExhausted -> step.after == step.before
      | BS.DriveYield _ consumed _ _ ->
        ready hello step.before /\ SZ.v consumed == B.length (Wire.packet hello) /\
        step.after == CM.received_server_hello_state step.before hello (Wire.packet hello) /\
        Derive.pending step.after
      | BS.DriveReject _ error _ ->
        ~(ready hello step.before) /\ error == CT.IllegalTransition /\
        step.after == CM.local_fail_state step.before CM.tls_unexpected_message_error
      | _ -> False)
   | _ -> False)

let network (hello:SH.serverHello{Wire.profile hello}) (step:HT.step) (tail:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ pending step.before /\
        History.bytes_exact_prefix (Transport.received step)
          (B.append step.before.cs_wire_log.raw_received (B.append (Wire.packet hello) tail)))
      (ensures observed hello step)
  =
  Wire.network_from_stream hello step tail;
  Receive.actual hello step;
  Transport.input_prefix step (B.append (Wire.packet hello) tail);
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       let bytes = BN.result_input received in
       let response = received.buffered_network_read.network_read_buffer_resp in
       Wire.complete_message_prefix hello step.before.cs_model.model_record.record_read bytes tail;
       Receive.decoded hello step.before step.after response bytes (B.length (Wire.packet hello))
         {M.content_type=TLS13.Types.Handshake; M.fragment=W.serialize_handshake (M.ServerHello hello)};
       if response.CT.response.CT.status = CT.StepOk then
         Receive.derivation_entry hello step.before step.after (Wire.packet hello)
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let receipt (hello:SH.serverHello) (before after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ final_history == history /\
    last == DS.DriverWorkflowExhausted
  else match steps with
  | local::net::tail ->
    HT.valid local /\ HT.Local? local.action /\ local.before == before /\ local.after == before /\
    local.history == history /\ local.final_history == history /\
    HT.valid net /\ net.before == before /\ net.history == history /\ observed hello net /\
    (match net.action with
     | HT.Network _ _ _ _ result ->
       (match result.completed_drive_outcome with
        | BS.DriveYield _ _ _ _ ->
          HT.follows net.after after history final_history tail /\
          (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False)
        | BS.DriveExhausted ->
          tail == [] /\ after == before /\ final_history == history /\
          last == DS.DriverWorkflowExhausted
        | BS.DriveReject _ _ _ ->
          tail == [] /\ after == CM.local_fail_state before CM.tls_unexpected_message_error /\
          final_history == history /\ last == DS.DriverWorkflowStepFailed
        | _ -> False)
     | _ -> False)
  | _ -> False

let extract (hello:SH.serverHello{Wire.profile hello}) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (history final_history:RT.trace) (received:B.bytes)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) (tail:B.bytes)
  : Lemma
      (requires HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.reads_from received steps /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append before.cs_wire_log.raw_received (B.append (Wire.packet hello) tail)))
      (ensures receipt hello before after history final_history steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | [] -> false_elim ()
  | local::rest ->
    assert (HT.Local? local.action);
    unavailable local;
    assert (Workflow.handshake_read_allowed local.before);
    match rest with
    | [] -> false_elim ()
    | net::suffix ->
      assert (HT.Network? net.action);
      assert (net.before == before /\ net.history == history);
      let midway = HT.step_received received net.action in
      Transport.journal_extends midway suffix;
      assert (Transport.received net == midway);
      Transport.prefix_transitive midway (HT.received midway suffix)
        (B.append before.cs_wire_log.raw_received (B.append (Wire.packet hello) tail));
      network hello net tail;
      assert (HT.follows net.after after history final_history suffix);
      (match net.action with
       | HT.Network _ _ _ _ result ->
         (match result.completed_drive_outcome with
          | BS.DriveYield _ _ _ _ ->
            Workflow.network_continues fuel after local net;
            assert (L.append [local;net] suffix == local::net::suffix)
              by (FStar.Tactics.trefl ());
            assert (HT.follows net.after after history final_history suffix);
            assert (Workflow.replay_status (fuel-1) after suffix == Some last)
          | BS.DriveExhausted ->
            assert (suffix == []);
            assert (after == net.after /\ final_history == history);
            assert (after == before /\
              last == DS.DriverWorkflowExhausted)
          | BS.DriveReject _ _ _ ->
            (match suffix with | [] -> () | _::_ -> false_elim ());
            assert (after == net.after /\ final_history == history);
            assert (after == CM.local_fail_state before CM.tls_unexpected_message_error /\
              final_history == history /\ last == DS.DriverWorkflowStepFailed)
          | _ -> false_elim ())
       | _ -> false_elim ());
      assert (receipt hello before after history final_history (local::net::suffix) fuel last)
        by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ())

let short_stream (hello:SH.serverHello{Wire.profile hello}) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (history final_history:RT.trace) (received:B.bytes)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.reads_from received steps /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append before.cs_wire_log.raw_received (Wire.packet hello)) /\
        B.length (HT.received received steps) <
          B.length before.cs_wire_log.raw_received + B.length (Wire.packet hello))
      (ensures after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted)
  =
  Seq.append_empty_r (Wire.packet hello);
  extract hello before after history final_history received steps fuel last B.empty;
  if fuel > 0 then
    match steps with
    | _::net::tail ->
      let midway = HT.step_received received net.action in
      Transport.journal_extends midway tail;
      assert (Transport.received net == midway);
      Transport.prefix_transitive midway (HT.received received steps)
        (B.append before.cs_wire_log.raw_received (Wire.packet hello));
      Transport.input_history net;
      Transport.input_prefix net (B.append (Wire.packet hello) B.empty);
      (match net.action with
       | HT.Network _ _ _ _ result ->
         (match result.completed_drive_outcome with
          | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
            Wire.complete_message_prefix hello before.cs_model.model_record.record_read
              (BN.result_input input) B.empty;
            false_elim ()
          | BS.DriveExhausted -> ()
          | _ -> false_elim ())
       | _ -> false_elim ())
    | _ -> false_elim ()

let empty_stream (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (received:B.bytes) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.reads_from received steps /\
        History.bytes_exact_prefix (HT.received received steps) before.cs_wire_log.raw_received)
      (ensures after == before /\ final_history == history /\ last == DS.DriverWorkflowExhausted)
  =
  if fuel = 0 then ()
  else match steps with
  | local::net::tail ->
    assert (HT.Local? local.action);
    unavailable local;
    assert (HT.Network? net.action /\ net.before == before /\ net.history == history);
    assert (HT.follows net.after after net.final_history final_history tail);
    let midway = HT.step_received received net.action in
    Transport.journal_extends midway tail;
    assert (Transport.received net == midway);
    Transport.input_history net;
    (match net.action with
     | HT.Network _ _ _ _ result ->
       (match result.completed_drive_outcome with
        | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
          let bytes = BN.result_input input in
          assert (B.length bytes == 0);
          Seq.lemma_eq_intro bytes B.empty;
          Seq.lemma_eq_elim bytes B.empty;
          assert (W.record_prefix_incomplete bytes);
          false_elim ()
        | BS.DriveExhausted ->
          assert (tail == []);
          assert (after == net.after /\ final_history == net.final_history);
          assert (net.after == before /\ net.final_history == history)
        | _ -> false_elim ())
     | _ -> false_elim ())
  | [] -> false_elim ()
  | [local] ->
    assert (HT.Local? local.action);
    unavailable local;
    false_elim ()

let empty_step (step:HT.step) (sent:B.bytes)
  : Lemma
      (requires HT.valid step /\ pending step.before /\
        (HT.Network? step.action ==>
          History.bytes_exact_prefix (Transport.received step) step.before.cs_wire_log.raw_received))
      (ensures step.after == step.before /\ step.final_history == step.history /\
        HT.step_sent sent step.action == sent)
  =
  match step.action with
  | HT.Local _ _ _ -> unavailable step
  | HT.Drained -> Flight.empty_drain step.before step.after
  | HT.Network _ _ _ _ result ->
    Transport.input_history step;
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       let bytes = BN.result_input input in
       assert (B.length bytes == 0);
       Seq.lemma_eq_intro bytes B.empty;
       Seq.lemma_eq_elim bytes B.empty;
       assert (W.record_prefix_incomplete bytes);
       false_elim ()
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec empty_prefix (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (history final_history:RT.trace) (received sent:B.bytes) (steps:list HT.step)
  : Lemma
      (requires HT.follows before after history final_history steps /\ HT.reads_from received steps /\
        History.bytes_exact_prefix (HT.received received steps) before.cs_wire_log.raw_received)
      (ensures after == before /\ final_history == history /\ HT.sent sent steps == sent)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    let midway = HT.step_received received first.action in
    Transport.journal_extends midway rest;
    Transport.prefix_transitive midway (HT.received midway rest) before.cs_wire_log.raw_received;
    empty_step first sent;
    empty_prefix before after history final_history midway sent rest

let installation_receipt (hello:SH.serverHello) (before after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : GTot prop =
  receipt hello before after history final_history steps fuel last /\
  (if fuel > 0 then
     match steps with
     | _::net::tail ->
       if HT.continuing net.action then
         Derive.pending net.after /\
         Derive.installation_receipt net.after after history final_history tail (fuel-1) last
       else True
     | _ -> False
   else True)

let installations (hello:SH.serverHello{Wire.profile hello}) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (history final_history:RT.trace) (received:B.bytes)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status) (tail:B.bytes)
  : Lemma
      (requires HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.reads_from received steps /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append before.cs_wire_log.raw_received (B.append (Wire.packet hello) tail)))
      (ensures installation_receipt hello before after history final_history steps fuel last)
  =
  extract hello before after history final_history received steps fuel last tail;
  if fuel > 0 then
    match steps with
    | _::net::suffix ->
      if HT.continuing net.action then (
        assert (Derive.pending net.after);
        Derive.installations net.after after history final_history suffix (fuel-1) last
      )
    | _ -> false_elim ()

let entry (hello:SH.serverHello) (before:CS.connection_state) : GTot CS.connection_state =
  CM.received_server_hello_state before hello (Wire.packet hello)

let stream (hello:SH.serverHello) (before:CS.connection_state)
  (flight:Flight.server_flight) (shared:C.secret) : GTot B.bytes =
  Stream.wire_prefix flight
    (CS.negotiated_aead_alg (entry hello before).cs_model.model_handshake)
    (Derive.server_traffic shared flight.hello) 4

let completion_receipt (hello:SH.serverHello) (flight:Flight.server_flight) (shared:C.secret)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : GTot prop =
  receipt hello before after history final_history steps fuel last /\
  (if fuel > 0 then
     match steps with
     | _::net::tail ->
       if HT.continuing net.action then
         Derive.pending net.after /\
         Derive.completion_receipt flight shared net.after after history final_history tail (fuel-1) last
       else True
     | _ -> False
   else True)

let from_stream (f:X.functions{X.realizes f}) (hello:SH.serverHello{Wire.profile hello})
  (flight:Flight.server_flight) (shared:C.secret) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (start:CS.handshake_start) (own peer:C.x25519_private)
  (history final_history:RT.trace) (received:B.bytes) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status) (capacity:nat{58 <= capacity})
  : Lemma
      (requires before.cs_model.model_handshake.hs_start == Some start /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, f.public peer |) /\
        f.shared own (f.public peer) == Some shared /\
        before.cs_model.model_handshake.hs_client_finished == None /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        flight.hello == B.append before.cs_model.model_handshake.hs_transcript
          (W.serialize_handshake (M.ServerHello hello)) /\
        HT.follows before after history final_history steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.output_capacity capacity steps /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append before.cs_wire_log.raw_received
            (B.append (Wire.packet hello) (stream hello before flight shared))))
      (ensures completion_receipt hello flight shared before after history final_history steps fuel last)
  =
  extract hello before after history final_history received steps fuel last (stream hello before flight shared);
  if fuel > 0 then
    match steps with
    | local::net::tail ->
      if HT.continuing net.action then (
        assert (net.after == entry hello before /\ Derive.pending net.after);
        let midway = HT.step_received received net.action in
        assert (HT.reads_from midway tail);
        assert (HT.received received steps == HT.received midway tail);
        Receive.derivation_entry hello before net.after (Wire.packet hello);
        assert (net.after.cs_wire_log.raw_received ==
          B.append before.cs_wire_log.raw_received (Wire.packet hello));
        Seq.append_assoc before.cs_wire_log.raw_received (Wire.packet hello)
          (stream hello before flight shared);
        Seq.lemma_eq_elim
          (B.append before.cs_wire_log.raw_received
            (B.append (Wire.packet hello) (stream hello before flight shared)))
          (B.append net.after.cs_wire_log.raw_received (stream hello before flight shared));
        Derive.from_stream f flight shared net.after after start hello own peer
          history final_history midway tail (fuel-1) last capacity
      )
    | _ -> false_elim ()
