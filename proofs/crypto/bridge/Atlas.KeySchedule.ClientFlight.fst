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
