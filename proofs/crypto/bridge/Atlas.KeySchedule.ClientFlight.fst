module Atlas.KeySchedule.ClientFlight

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module HT = TLS13.Impl.Client.HandshakeTrace
module DR = TLS13.Impl.Client.DrainReplay
module DW = TLS13.Impl.Parser.DecoderWF
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module WS = TLS13.Wire.Spec
module M = TLS13.Messages
module T = TLS13.Types
module RT = TLS13.Crypto.RandomTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module Bounds = TLS13.Impl.ConnectionState.Bounds
module SF = Atlas.KeySchedule.ServerFlight
module Send = TLS13.Impl.Server.Send
module G = TLS13.Wire.Generated.Finished
module RF = TLS13.Wire.Spec.Reveal.Finished
module HH = TLS13.Impl.Handle.Handshake
module Seq = FStar.Seq
module F = Atlas.KeySchedule.ClientFinished
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let whole_input (before:CS.connection_state) (input:B.bytes) : GTot prop =
  F.protected_input before input /\
  (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
   | None -> True
   | Some (_, _, pt) -> Some? (WS.parse_tls_message pt.M.content_type pt.M.fragment))

let empty_drain (before after:CS.connection_state)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\ DR.completed before after)
      (ensures before == after)
  =
  assert (C.pending_prefix before == None);
  assert (~(DR.accepted before after))

let direct_empty (before after:CS.connection_state) (response:CT.client_buffer_response) (input:B.bytes)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\ whole_input before input /\
        C.direct_execution before after response input)
      (ensures CS.protected_handshake_buffer_empty after.cs_model)
  =
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (_, _, pt) ->
    (match WS.parse_tls_message T.Handshake pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       (match msg with
        | M.EncryptedExtensions _ -> ()
        | M.Certificate _ -> ()
        | M.CertificateVerify _ -> ()
        | M.Finished _ -> ()
        | _ -> false_elim ())
     | _ -> false_elim ())

let network_empty (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network network old_app app:B.bytes)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\ whole_input before input /\
        DR.network before after response input old_network network old_app app)
      (ensures CS.protected_handshake_buffer_empty after.cs_model)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
   | None -> ()
   | Some _ -> ());
  assert (C.direct_execution before middle response input);
  direct_empty before middle response input;
  empty_drain middle after

let whole_network (step:HT.step) : GTot prop =
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ -> whole_input step.before (BN.result_input input)
     | BS.DriveExhausted -> True
     | _ -> False)
  | _ -> True

let rec whole_networks (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | step::rest -> (F.receiving_control step.before ==> whole_network step) /\ whole_networks rest

let rec whole_scope (steps:list HT.step)
  : Lemma
      (requires whole_networks steps)
      (ensures F.receiving_networks steps)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | _::rest -> whole_scope rest

let step_empty (step:HT.step)
  : Lemma
      (requires HT.valid step /\ F.receiving_step step /\ whole_network step /\
        F.completion_frame step.before /\ CS.protected_handshake_buffer_empty step.before.cs_model)
      (ensures CS.protected_handshake_buffer_empty step.after.cs_model)
  =
  match step.action with
  | HT.Local result _ _ ->
    if result.ready_local_processed then F.authentication_frame step
  | HT.Drained -> empty_drain step.before step.after
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       network_empty step.before step.after input.buffered_network_read.network_read_buffer_resp
         (BN.result_input input) old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec prefix_empty (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step)
  : Lemma
      (requires F.completion_frame before /\ CS.protected_handshake_buffer_empty before.cs_model /\
        whole_networks steps /\ HT.follows before after history final_history steps /\
        F.receiving_prefix_receipt before after history final_history steps middle)
      (ensures CS.protected_handshake_buffer_empty middle.cs_model)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    if F.receiving_control before then (
      assert (F.receiving_step first);
      F.receiving_step_frame first;
      step_empty first;
      assert (F.receiving_prefix_receipt first.after after history final_history rest middle);
      prefix_empty first.after after middle history final_history rest
    ) else F.receiving_prefix_stops before after middle history final_history steps

let application_workflow (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires F.completion_frame before /\ F.receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        whole_networks steps /\ F.network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        F.receiving_prefix_receipt before after history final_history steps middle /\
        middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
        B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len)
      (ensures exists (rounds:nat{rounds <= fuel}).
        F.receiving_fuel_receipt fuel after steps last rounds /\
        F.application_receipt middle (fuel-rounds) last after history final_history
          (snd (F.receiving_split steps)))
  =
  whole_scope steps;
  prefix_empty before after middle history final_history steps;
  F.receiving_application_workflow before after middle history final_history steps fuel last

type server_flight = {
  hello: bytes:B.bytes{B.length bytes <= 16762};
  certificate_chain: SF.chain;
  signature: SF.signature;
  finished: G.finished
}

let message (flight:server_flight) (msg:M.handshake_msg) : GTot prop =
  match msg with
  | M.EncryptedExtensions ee -> ee == []
  | M.Certificate cert -> cert == Send.mk_cert_witness flight.certificate_chain
  | M.CertificateVerify cv -> cv == SF.certificate_verify flight.signature
  | M.Finished fin -> fin == flight.finished
  | _ -> False

let input (flight:server_flight) (before:CS.connection_state) (bytes:B.bytes) : GTot prop =
  whole_input before bytes /\
  (match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
   | None -> True
   | Some (_, _, pt) ->
     (match WS.parse_tls_message T.Handshake pt.M.fragment with
      | Some (M.TlsHandshake msg) -> message flight msg
      | _ -> False))

let transcript (flight:server_flight) (st:CS.connection_state) : GTot prop =
  let bytes = st.cs_model.model_handshake.hs_transcript in
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived -> bytes == flight.hello
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived ->
    bytes == B.append flight.hello (WS.serialize_handshake (M.EncryptedExtensions []))
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated ->
    bytes == B.append flight.hello (SF.unsigned flight.certificate_chain)
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified ->
    bytes == B.append flight.hello (SF.suffix flight.certificate_chain flight.signature)
  | CS.ControlHandshaking CS.HsServerFinishedVerified ->
    bytes == B.append (B.append flight.hello (SF.suffix flight.certificate_chain flight.signature))
      (WS.serialize_handshake (M.Finished flight.finished))
  | CS.ControlFailed _ -> True
  | _ -> False

let protected_transcript (flight:server_flight) (before after:CS.connection_state)
  (response:CT.client_response) (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes)
  : Lemma
      (requires transcript flight before /\ message flight msg /\
        HH.protected_receive_result before after response msg consumed raw)
      (ensures transcript flight after)
  =
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate cert ->
    Seq.append_assoc flight.hello (WS.serialize_handshake (M.EncryptedExtensions []))
      (WS.serialize_handshake (M.Certificate cert))
  | M.CertificateVerify cv ->
    Seq.append_assoc flight.hello (SF.unsigned flight.certificate_chain)
      (WS.serialize_handshake (M.CertificateVerify cv))
  | M.Finished _ -> ()
  | _ -> false_elim ()

let direct_transcript (flight:server_flight) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes:B.bytes)
  : Lemma
      (requires transcript flight before /\ input flight before bytes /\
        C.direct_execution before after response bytes)
      (ensures transcript flight after)
  =
  match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
  | None -> ()
  | Some (count, _, pt) ->
    (match WS.parse_tls_message T.Handshake pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       protected_transcript flight before after response.response msg
         (B.length pt.M.fragment) (Seq.slice bytes 0 count)
     | _ -> false_elim ())

let network_transcript (flight:server_flight) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes old_network network old_app app:B.bytes)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\
        transcript flight before /\ input flight before bytes /\
        DR.network before after response bytes old_network network old_app app)
      (ensures transcript flight after)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response bytes old_network network old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
   | None -> ()
   | Some _ -> ());
  assert (C.direct_execution before middle response bytes);
  direct_empty before middle response bytes;
  direct_transcript flight before middle response bytes;
  empty_drain middle after

let finished_room (flight:server_flight) (st:CS.connection_state)
  : Lemma
      (requires transcript flight st /\
        st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
      (ensures B.length st.cs_model.model_handshake.hs_transcript <= 33507 /\
        B.length st.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len)
  =
  SF.length flight.certificate_chain flight.signature;
  RF.lemma_serialize_finished_reveal flight.finished;
  assert (B.length (WS.serialize_handshake (M.Finished flight.finished)) == 36)

let flight_network (flight:server_flight) (step:HT.step) : GTot prop =
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       input flight step.before (BN.result_input received)
     | BS.DriveExhausted -> True
     | _ -> False)
  | _ -> True

let rec flight_networks (flight:server_flight) (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | step::rest ->
    (F.receiving_control step.before ==> flight_network flight step) /\ flight_networks flight rest

let rec flight_scope (flight:server_flight) (steps:list HT.step)
  : Lemma
      (requires flight_networks flight steps)
      (ensures whole_networks steps)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | _::rest -> flight_scope flight rest

let step_transcript (flight:server_flight) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ F.receiving_step step /\ flight_network flight step /\
        F.completion_frame step.before /\ CS.protected_handshake_buffer_empty step.before.cs_model /\
        transcript flight step.before)
      (ensures transcript flight step.after)
  =
  match step.action with
  | HT.Local result _ _ ->
    if result.ready_local_processed then F.authentication_frame step
  | HT.Drained -> empty_drain step.before step.after
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       network_transcript flight step.before step.after received.buffered_network_read.network_read_buffer_resp
         (BN.result_input received) old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec prefix_transcript (flight:server_flight) (before after middle:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires F.completion_frame before /\ CS.protected_handshake_buffer_empty before.cs_model /\
        transcript flight before /\ flight_networks flight steps /\
        HT.follows before after history final_history steps /\
        F.receiving_prefix_receipt before after history final_history steps middle)
      (ensures transcript flight middle)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    if F.receiving_control before then (
      assert (F.receiving_step first);
      F.receiving_step_frame first;
      step_empty first;
      step_transcript flight first;
      assert (F.receiving_prefix_receipt first.after after history final_history rest middle);
      prefix_transcript flight first.after after middle history final_history rest
    ) else F.receiving_prefix_stops before after middle history final_history steps

let flight_application_workflow (flight:server_flight) (before after middle:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires F.completion_frame before /\ F.receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        transcript flight before /\ flight_networks flight steps /\ F.network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        F.receiving_prefix_receipt before after history final_history steps middle /\
        middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
      (ensures transcript flight middle /\
        B.length middle.cs_model.model_handshake.hs_transcript <= 33507 /\
        (exists (rounds:nat{rounds <= fuel}).
          F.receiving_fuel_receipt fuel after steps last rounds /\
          F.application_receipt middle (fuel-rounds) last after history final_history
            (snd (F.receiving_split steps))))
  =
  flight_scope flight steps;
  prefix_transcript flight before after middle history final_history steps;
  finished_room flight middle;
  application_workflow before after middle history final_history steps fuel last

let completion_receipt (flight:server_flight) (before after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  (middle:CS.connection_state) : GTot prop =
  F.receiving_prefix_receipt before after history final_history steps middle /\
  CS.protected_handshake_buffer_empty middle.cs_model /\ transcript flight middle /\
  (if middle.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedVerified then
     F.completion_entry middle /\
     B.length middle.cs_model.model_handshake.hs_transcript <= 33507 /\
     (exists (rounds:nat{rounds <= fuel}).
       F.receiving_fuel_receipt fuel after steps last rounds /\
       F.application_receipt middle (fuel-rounds) last after history final_history
         (snd (F.receiving_split steps)))
   else True)

let receive_workflow (flight:server_flight) (before after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires F.completion_frame before /\ F.receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        transcript flight before /\ flight_networks flight steps /\ F.network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures exists middle.
        completion_receipt flight before after history final_history steps fuel last middle)
  =
  flight_scope flight steps;
  whole_scope steps;
  F.receiving_prefix before after history final_history steps;
  let middle = ID.indefinite_description_ghost CS.connection_state
    (F.receiving_prefix_receipt before after history final_history steps) in
  prefix_empty before after middle history final_history steps;
  prefix_transcript flight before after middle history final_history steps;
  if middle.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedVerified then (
    finished_room flight middle;
    F.prefix_completion_entry before after middle history final_history steps;
    flight_application_workflow flight before after middle history final_history steps fuel last
  );
  FStar.Classical.exists_intro
    (completion_receipt flight before after history final_history steps fuel last) middle
