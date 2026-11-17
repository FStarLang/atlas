module Atlas.KeySchedule.ClientFinished

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLS = TLS13.Impl.ConnectionState.LocalSend
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module HL = TLS13.Impl.Handle.Local
module AT = TLS13.Impl.Client.ActionTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DR = TLS13.Impl.Client.DrainReplay
module RT = TLS13.Crypto.RandomTrace
module M = TLS13.Messages
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module G = TLS13.Wire.Generated.Finished
module R = TLS13.Record.Spec
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription
module HH = TLS13.Impl.Handle.Handshake
module DW = TLS13.Impl.Parser.DecoderWF
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module WS = TLS13.Wire.Spec
module T = TLS13.Types
module Seq = FStar.Seq
module L = FStar.List.Tot
module Connect = TLS13.Impl.Client.Driver.Connect
module Bounds = TLS13.Impl.ConnectionState.Bounds
module RF = TLS13.Wire.Spec.Reveal.Finished
module U64 = FStar.UInt64

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let received_drain (before after:CS.connection_state)
  : Lemma
      (requires DR.completed before after /\
        (before.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified \/
         CS.ControlFailed? before.cs_model.model_control))
      (ensures before == after)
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

let received (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input:B.bytes) (count:nat{count <= B.length input}) (fragment:B.bytes) (fin:G.finished)
  (old_network network old_app app:B.bytes)
  : Lemma
      (requires DR.network before after response input old_network network old_app app /\
        DW.buffered_plaintext before.cs_model.model_record.record_read input ==
          Some (count, true, {M.content_type=T.Handshake; M.fragment=fragment}) /\
        WS.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake (M.Finished fin)))
      (ensures
        HH.protected_receive_result before after response.response (M.Finished fin)
          (B.length fragment) (Seq.slice input 0 count) /\
        SZ.v response.consumed_len == (if response.response.status = CT.StepOk then count else 0))
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  assert (C.direct_execution before middle response input);
  assert (HH.protected_receive_result before middle response.response (M.Finished fin)
    (B.length fragment) (Seq.slice input 0 count));
  if response.response.status = CT.StepOk then (
    assert (Some? before.cs_model.model_handshake.hs_keys.ks_master_secret);
    assert (middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
  ) else assert (CS.ControlFailed? middle.cs_model.model_control);
  received_drain middle after

let received_application (before:CS.connection_state) (fin:G.finished) (raw:B.bytes)
  : Lemma
      (requires HH.protected_receive_ready before (M.Finished fin) 36 /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None)
      (ensures
        (let after = CM.received_server_finished_state before fin raw in
        Prefix.application_pending after /\
        after.cs_model.model_record.record_write == before.cs_model.model_record.record_write /\
        after.cs_model.model_record.record_read.R.epoch == R.Application /\
        after.cs_model.model_record.record_read.R.seq == 0))
  = ()

let received_input (step:HT.step) (input:B.bytes) : prop =
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield network _ _ _ | BS.DriveReject network _ _ ->
       BN.result_input network == input
     | _ -> False)
  | _ -> False

let received_step (step:HT.step) (input:B.bytes) (count:nat{count <= B.length input})
  (fragment:B.bytes) (fin:G.finished)
  : Lemma
      (requires HT.valid step /\ received_input step input /\
        DW.buffered_plaintext step.before.cs_model.model_record.record_read input ==
          Some (count, true, {M.content_type=T.Handshake; M.fragment=fragment}) /\
        WS.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake (M.Finished fin)))
      (ensures step.final_history == step.history /\
        (HT.continuing step.action <==>
          HH.protected_receive_ready step.before (M.Finished fin) (B.length fragment)) /\
        (if HT.continuing step.action then
           step.after == CM.received_server_finished_state step.before fin (Seq.slice input 0 count) /\
           (step.before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None ==>
             Prefix.application_pending step.after /\
             step.after.cs_model.model_record.record_write == step.before.cs_model.model_record.record_write /\
             step.after.cs_model.model_record.record_read.R.epoch == R.Application /\
             step.after.cs_model.model_record.record_read.R.seq == 0)
         else step.after == CM.local_fail_state step.before CM.tls_unexpected_message_error))
  =
  match step.action with
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input_result _ _ _ | BS.DriveReject input_result _ _ ->
       received step.before step.after input_result.buffered_network_read.network_read_buffer_resp
         input count fragment fin old_network network old_app app;
       if HT.continuing step.action &&
          None? step.before.cs_model.model_handshake.hs_keys.ks_client_application_traffic
       then received_application step.before fin (Seq.slice input 0 count)
     | _ -> false_elim ())
  | _ -> false_elim ()

let pending_application (before after:CS.connection_state) (response:CT.client_response)
  (fin:G.finished) (consumed:nat)
  : Lemma
      (requires HH.protected_receive_ready before (M.Finished fin) consumed /\
        CT.protected_handshake_step_correct before after response
          (C.pending_step before (M.Finished fin) consumed) B.empty B.empty B.empty)
      (ensures
        after == CM.protected_handshake_state before (C.pending_step before (M.Finished fin) consumed) B.empty /\
        after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
        after.cs_model.model_record.record_write == before.cs_model.model_record.record_write /\
        after.cs_model.model_record.record_read.R.epoch == R.Application /\
        after.cs_model.model_record.record_read.R.seq == 0 /\
        (before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None ==>
          Prefix.application_pending after))
  =
  let step = C.pending_step before (M.Finished fin) consumed in
  assert (CT.legal_delta before after (CS.ConnProtectedHandshake step) B.empty B.empty);
  assert (CS.step_protected_handshake before.cs_model step == Some after.cs_model)

let pending_finished (before after:CS.connection_state) (fin:G.finished) (consumed:nat)
  : Lemma
      (requires DR.completed before after /\ C.pending_prefix before == Some (M.Finished fin, consumed))
      (ensures
        (HH.protected_receive_ready before (M.Finished fin) consumed ==>
          after == CM.protected_handshake_state before (C.pending_step before (M.Finished fin) consumed) B.empty /\
          after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
          after.cs_model.model_record.record_write == before.cs_model.model_record.record_write /\
          after.cs_model.model_record.record_read.R.epoch == R.Application /\
          after.cs_model.model_record.record_read.R.seq == 0 /\
          (before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None ==>
            Prefix.application_pending after) /\
          (exists quiet result. DR.receipt 2 before after quiet result)) /\
        (~(HH.protected_receive_ready before (M.Finished fin) consumed) ==>
          after == before /\
          (exists response. response.CT.status == CT.IllegalTransition /\
            DR.receipt 1 before after false (Some response))))
  =
  let quiet = ID.indefinite_description_ghost bool (fun quiet -> DR.completion before after quiet) in
  let calls = ID.indefinite_description_ghost nat
    (fun calls -> exists result. DR.receipt calls before after quiet result) in
  let result = ID.indefinite_description_ghost (option CT.client_response)
    (fun result -> DR.receipt calls before after quiet result) in
  if calls = 1 then (
    assert (after == before);
    match result with
    | None -> assert False
    | Some response ->
      assert (response.CT.status == CT.IllegalTransition);
      assert (~(HH.protected_receive_ready before (M.Finished fin) consumed))
  ) else (
    assert (calls == 2 /\ DR.accepted before after);
    let response = ID.indefinite_description_ghost CT.client_response
      (fun response -> DR.operation before after (Some response) /\ response.CT.status == CT.StepOk) in
    assert (HH.protected_receive_ready before (M.Finished fin) consumed);
    pending_application before after response fin consumed)

let receiving_control (st:CS.connection_state) : bool =
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> true
  | _ -> false

let receiving_exit (st:CS.connection_state) : bool =
  receiving_control st ||
  (match st.cs_model.model_control with
   | CS.ControlHandshaking CS.HsServerFinishedVerified | CS.ControlFailed _ -> true
   | _ -> false)

let finished_material (st:CS.connection_state) : prop =
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
  Some? st.cs_model.model_handshake.hs_keys.ks_master_secret /\
  Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic

let completion_frame (st:CS.connection_state) : prop =
  st.cs_model.model_handshake.hs_client_finished == None /\
  Some? st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
  Some? st.cs_model.model_record.record_write.R.key /\
  Some? st.cs_model.model_record.record_write.R.static_iv /\
  U64.fits (st.cs_model.model_record.record_write.R.seq + 1)

let receiving_keys (before after:CS.connection_state) : prop =
  after.cs_model.model_config == before.cs_model.model_config /\
  after.cs_model.model_record.record_write == before.cs_model.model_record.record_write /\
  after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
    before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
  after.cs_model.model_handshake.hs_keys.ks_master_secret ==
    before.cs_model.model_handshake.hs_keys.ks_master_secret /\
  after.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
    before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
  after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
    before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic

let installed_frame (origin:CS.connection_state{Prefix.pending origin})
  : Lemma
      (requires origin.cs_model.model_handshake.hs_client_finished == None)
      (ensures completion_frame (Prefix.state origin 2))
  =
  Prefix.completed_keys origin;
  reveal_opaque (`%Prefix.state) Prefix.state

let protected_receive_frame (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes)
  : Lemma
      (requires completion_frame before /\
        HH.protected_receive_result before after response msg consumed raw /\
        (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg))
      (ensures completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate _ -> ()
  | M.CertificateVerify _ -> ()
  | M.Finished _ -> ()
  | _ -> false_elim ()

let protected_step_frame (before after:CS.connection_state) (step:CS.protected_handshake_step)
  : Lemma
      (requires completion_frame before)
      (ensures
        (CS.step_protected_handshake before.cs_model step == Some after.cs_model /\
         (step.protected_handshake_buffering \/
          M.EncryptedExtensions? step.protected_handshake_message \/
          M.Certificate? step.protected_handshake_message \/
          M.CertificateVerify? step.protected_handshake_message \/
          (M.Finished? step.protected_handshake_message /\
           before.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified))) ==>
        completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  if step.protected_handshake_buffering then () else
  match step.protected_handshake_message with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate _ -> ()
  | M.CertificateVerify _ -> ()
  | M.Finished _ -> ()
  | _ -> ()

let drained_frame (before after:CS.connection_state)
  : Lemma
      (requires completion_frame before /\ DR.completed before after)
      (ensures completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  let quiet = ID.indefinite_description_ghost bool (fun quiet -> DR.completion before after quiet) in
  let calls = ID.indefinite_description_ghost nat
    (fun calls -> exists result. DR.receipt calls before after quiet result) in
  if calls = 1 then () else (
    assert (DR.accepted before after);
    let response = ID.indefinite_description_ghost CT.client_response
      (fun response -> DR.operation before after (Some response) /\ response.CT.status == CT.StepOk) in
    match C.pending_prefix before with
    | None -> false_elim ()
    | Some (msg, consumed) ->
      assert (CS.step_protected_handshake before.cs_model (C.pending_step before msg consumed) ==
        Some after.cs_model);
      protected_step_frame before after (C.pending_step before msg consumed))

let unparsed_execution_frame (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input:B.bytes) (count:nat) (fragment:B.bytes) (old_network network old_app app:B.bytes)
  : Lemma
      (requires completion_frame before /\
        C.coalesced_execution before after response input old_network network old_app app /\
        DW.buffered_plaintext before.cs_model.model_record.record_read input ==
          Some (count, true, {M.content_type=T.Handshake; M.fragment=fragment}) /\
        WS.parse_tls_message T.Handshake fragment == None)
      (ensures completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  protected_step_frame before after (C.buffer_step fragment);
  (match WS.parse_handshake fragment with
   | None -> ()
   | Some (msg, consumed) ->
     protected_step_frame before after (C.head_step fragment msg consumed));
  if response.response.status <> CT.StepOk then
    assert (C.direct_execution before after response input)

let direct_network_frame (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input:B.bytes) (count:nat{count <= B.length input}) (fragment:B.bytes) (msg:M.handshake_msg)
  (old_network network old_app app:B.bytes)
  : Lemma
      (requires completion_frame before /\
        DR.network before after response input old_network network old_app app /\
        DW.buffered_plaintext before.cs_model.model_record.record_read input ==
          Some (count, true, {M.content_type=T.Handshake; M.fragment=fragment}) /\
        WS.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake msg) /\
        (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg))
      (ensures completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  assert (C.direct_execution before middle response input);
  protected_receive_frame before middle response.response msg (B.length fragment) (Seq.slice input 0 count);
  drained_frame middle after

let protected_input (before:CS.connection_state) (input:B.bytes) : GTot prop =
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> True
  | Some (_, protected, pt) ->
    protected /\ pt.M.content_type == T.Handshake /\
    (match WS.parse_tls_message T.Handshake pt.M.fragment with
     | None -> True
     | Some (M.TlsHandshake msg) ->
       M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg
     | _ -> False)

let network_frame (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network network old_app app:B.bytes)
  : Lemma
      (requires completion_frame before /\ protected_input before input /\
        DR.network before after response input old_network network old_app app)
      (ensures completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None ->
    assert (C.direct_execution before middle response input);
    assert (completion_frame middle);
    drained_frame middle after
  | Some (count, _, pt) ->
    (match WS.parse_tls_message T.Handshake pt.M.fragment with
     | None ->
       unparsed_execution_frame before middle response input count pt.M.fragment old_network network old_app app;
       drained_frame middle after
     | Some (M.TlsHandshake msg) ->
       assert (C.direct_execution before middle response input);
       direct_network_frame before after response input count pt.M.fragment msg old_network network old_app app
     | _ -> false_elim ())

let rejected_network (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network network old_app app:B.bytes)
  : Lemma
      (requires protected_input before input /\
        DR.network before after response input old_network network old_app app /\
        response.response.status <> CT.StepOk /\ response.response.status <> CT.NeedMoreInput)
      (ensures
        (response.response.status == CT.DecodeError \/ response.response.status == CT.IllegalTransition) /\
        after == CM.local_fail_state before
          (if response.response.status = CT.DecodeError then CM.tls_decode_error else CM.tls_unexpected_message_error))
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
   | None -> assert (C.direct_execution before middle response input)
   | Some (_, _, pt) ->
     (match WS.parse_handshake pt.M.fragment with
      | None -> ()
      | Some _ -> ());
     assert (C.direct_execution before middle response input);
     (match WS.parse_tls_message T.Handshake pt.M.fragment with
      | None -> ()
      | Some (M.TlsHandshake msg) ->
        (match msg with
         | M.EncryptedExtensions _ -> ()
         | M.Certificate _ -> ()
         | M.CertificateVerify _ -> ()
         | M.Finished _ -> ()
         | _ -> false_elim ())
      | _ -> false_elim ()));
  assert (CS.ControlFailed? middle.cs_model.model_control);
  received_drain middle after

let authentication_control (before after:CS.connection_state) (kind:CT.local_event_kind) : prop =
  match kind with
  | CT.LocalValidateCertificate ->
    before.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateReceived /\
    after.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateValidated
  | CT.LocalVerifyCertificateSignature ->
    before.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
    after.cs_model.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified
  | _ -> False

let authentication_response_frame (before after:CS.connection_state) (response:CT.client_response)
  (kind:CT.local_event_kind) (payload network app:B.bytes)
  : Lemma
      (requires completion_frame before /\
        (kind == CT.LocalValidateCertificate \/ kind == CT.LocalVerifyCertificateSignature) /\
        CT.local_event_end_to_end_correct before after response kind payload network app)
      (ensures completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_control after \/ CS.ControlFailed? after.cs_model.model_control) /\
        (response.status == CT.StepOk ==> receiving_control after) /\
        (if response.status = CT.StepOk then authentication_control before after kind
         else CS.ControlFailed? after.cs_model.model_control) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_handshake.hs_transcript == before.cs_model.model_handshake.hs_transcript /\
        after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
        after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
        after.cs_model.model_handshake.hs_buffers == before.cs_model.model_handshake.hs_buffers)
  =
  Seq.append_empty_r before.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  if response.status = CT.StepOk then (
    let ev = ID.indefinite_description_ghost CS.conn_event
      (fun ev -> exists raw_sent raw_received.
        CT.legal_local_response before after response kind payload ev raw_sent raw_received network app) in
    let raw_sent = ID.indefinite_description_ghost B.bytes
      (fun raw_sent -> exists raw_received.
        CT.legal_local_response before after response kind payload ev raw_sent raw_received network app) in
    let raw_received = ID.indefinite_description_ghost B.bytes
      (fun raw_received ->
        CT.legal_local_response before after response kind payload ev raw_sent raw_received network app) in
    assert (CS.step_model before.cs_model ev == Some after.cs_model);
    match ev with
    | CS.ConnLocalEvent local ->
      (match local with
       | CS.LocalValidateCertificate _ -> ()
       | CS.LocalVerifyCertificateSignature _ -> ()
       | _ -> false_elim ())
    | _ -> false_elim ())

let authentication_frame (step:HT.step)
  : Lemma
      (requires HT.valid step /\ completion_frame step.before /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_action.next_local_kind == CT.LocalValidateCertificate \/
           result.ready_local_action.next_local_kind == CT.LocalVerifyCertificateSignature
         | _ -> False))
      (ensures completion_frame step.after /\ receiving_keys step.before step.after /\
        (finished_material step.before ==> finished_material step.after) /\
        (receiving_control step.before ==>
          receiving_control step.after \/ CS.ControlFailed? step.after.cs_model.model_control) /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_processed ==>
             (if result.ready_local_resp.status = CT.StepOk then
                receiving_control step.after /\
                authentication_control step.before step.after result.ready_local_action.next_local_kind
              else CS.ControlFailed? step.after.cs_model.model_control)
         | _ -> True) /\
        (receiving_exit step.before ==> receiving_exit step.after) /\
        step.final_history == step.history /\
        step.after.cs_model.model_handshake.hs_keys == step.before.cs_model.model_handshake.hs_keys /\
        step.after.cs_model.model_handshake.hs_transcript == step.before.cs_model.model_handshake.hs_transcript /\
        step.after.cs_model.model_record.record_read == step.before.cs_model.model_record.record_read /\
        step.after.cs_wire_log.raw_received == step.before.cs_wire_log.raw_received /\
        step.after.cs_model.model_handshake.hs_buffers == step.before.cs_model.model_handshake.hs_buffers)
  =
  match step.action with
  | HT.Local result network app ->
    if result.ready_local_processed then (
      let payload = ID.indefinite_description_ghost B.bytes
        (fun payload -> CT.local_event_end_to_end_correct step.before step.after result.ready_local_resp
          result.ready_local_action.next_local_kind payload network app) in
      authentication_response_frame step.before step.after result.ready_local_resp
        result.ready_local_action.next_local_kind payload network app)
  | _ -> false_elim ()

let receiving_step (step:HT.step) : GTot prop =
  match step.action with
  | HT.Local result _ _ ->
    not result.ready_local_processed \/
    result.ready_local_action.next_local_kind == CT.LocalValidateCertificate \/
    result.ready_local_action.next_local_kind == CT.LocalVerifyCertificateSignature
  | HT.Drained -> True
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield network _ _ _ | BS.DriveReject network _ _ ->
       protected_input step.before (BN.result_input network)
     | BS.DriveExhausted -> True
     | _ -> False)

let finished_network_continues (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ receiving_step step /\
        receiving_control step.before /\
        step.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
      (ensures HT.continuing step.action)
  =
  match step.action with
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield _ _ _ _ -> ()
     | BS.DriveReject input _ _ ->
       rejected_network step.before step.after input.buffered_network_read.network_read_buffer_resp
         (BN.result_input input) old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let receiving_local (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ receiving_control step.before /\
        Some? step.before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? step.before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
        Some? step.before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic)
      (ensures receiving_step step)
  =
  match step.action with
  | HT.Local result network _ ->
    if result.ready_local_processed then (
      assert (result.ready_local_action.next_local_ready);
      assert (C.local_action_enabled step.before (B.length network) 0 result.ready_local_action.next_local_kind);
      match result.ready_local_action.next_local_kind with
      | CT.LocalValidateCertificate -> ()
      | CT.LocalVerifyCertificateSignature -> ()
      | _ -> false_elim ())
  | _ -> false_elim ()

let receiving_step_frame (step:HT.step)
  : Lemma
      (requires HT.valid step /\ receiving_step step /\ completion_frame step.before)
      (ensures completion_frame step.after /\ receiving_keys step.before step.after /\
        (finished_material step.before ==> finished_material step.after) /\
        (receiving_exit step.before ==> receiving_exit step.after) /\
        step.final_history == step.history /\
        step.after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          step.before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
  =
  match step.action with
  | HT.Local result _ _ ->
    if result.ready_local_processed then authentication_frame step
  | HT.Drained -> drained_frame step.before step.after
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       network_frame step.before step.after input.buffered_network_read.network_read_buffer_resp
         (BN.result_input input) old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec receiving (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | step::rest -> receiving_step step /\ receiving rest

let rec receiving_frame (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step)
  : Lemma
      (requires completion_frame before /\ receiving steps /\
        HT.follows before after history final_history steps)
      (ensures completion_frame after /\ receiving_keys before after /\ final_history == history /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | step::rest ->
    receiving_step_frame step;
    receiving_frame step.after after step.final_history final_history rest

let rec receiving_schedule (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | step::rest ->
    receiving_control step.before /\
    (match step.action with
     | HT.Local _ _ _ -> True
     | _ -> receiving_step step) /\
    receiving_schedule rest

let rec receiving_schedule_frame (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step)
  : Lemma
      (requires completion_frame before /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        receiving_schedule steps /\ HT.follows before after history final_history steps)
      (ensures receiving steps /\ completion_frame after /\ receiving_keys before after /\
        (finished_material before ==> finished_material after) /\
        (receiving_exit before ==> receiving_exit after) /\
        final_history == history /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          before.cs_model.model_handshake.hs_keys.ks_client_application_traffic)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | step::rest ->
    (match step.action with
     | HT.Local _ _ _ -> receiving_local step
     | _ -> ());
    receiving_step_frame step;
    receiving_schedule_frame step.after after step.final_history final_history rest

let rec receiving_networks (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | step::rest ->
    (match step.action with
     | HT.Network _ _ _ _ _ -> receiving_control step.before ==> receiving_step step
     | _ -> True) /\ receiving_networks rest

let rec receiving_split (steps:list HT.step) : GTot (list HT.step & list HT.step) =
  match steps with
  | [] -> [], []
  | step::rest ->
    if receiving_control step.before then
      let front, remaining = receiving_split rest in
      step::front, remaining
    else [], steps

let receiving_prefix_receipt (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (middle:CS.connection_state) : GTot prop =
  let front, remaining = receiving_split steps in
  steps == L.append front remaining /\
  HT.follows before middle history history front /\
  HT.follows middle after history final_history remaining /\
  receiving front /\ completion_frame middle /\ receiving_keys before middle /\
  (finished_material before ==> finished_material middle) /\
  middle.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
    before.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
  receiving_exit middle /\
  (Cons? remaining ==> not (receiving_control middle))

let rec receiving_prefix (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step)
  : Lemma
      (requires completion_frame before /\ receiving_exit before /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        receiving_networks steps /\ HT.follows before after history final_history steps)
      (ensures exists middle. receiving_prefix_receipt before after history final_history steps middle)
      (decreases steps)
  =
  match steps with
  | [] ->
    FStar.Classical.exists_intro
      (receiving_prefix_receipt before after history final_history steps) before
  | step::rest ->
    if receiving_control before then (
      (match step.action with
       | HT.Local _ _ _ -> receiving_local step
       | _ -> ());
      receiving_step_frame step;
      receiving_prefix step.after after step.final_history final_history rest;
      let middle = ID.indefinite_description_ghost CS.connection_state
        (receiving_prefix_receipt step.after after step.final_history final_history rest) in
      let front, remaining = receiving_split rest in
      assert (receiving_split steps == (step::front, remaining));
      assert (receiving_prefix_receipt before after history final_history steps middle);
      FStar.Classical.exists_intro
        (receiving_prefix_receipt before after history final_history steps) middle
    ) else
      FStar.Classical.exists_intro
        (receiving_prefix_receipt before after history final_history steps) before

let completion_entry (st:CS.connection_state) : prop =
  Prefix.application_pending st /\ completion_frame st /\
  CS.protected_handshake_buffer_empty st.cs_model /\
  B.length st.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len

let prepared_entry (origin:CS.connection_state{completion_entry origin})
  : Lemma (CLS.client_finished_ready (Prefix.application_state origin) 58)
  = reveal_opaque (`%Prefix.application_state) Prefix.application_state

private let finished_length (fin:G.finished)
  : Lemma (B.length (WS.serialize_handshake (M.Finished fin)) == 36)
  = RF.lemma_serialize_finished_reveal fin

let received_completion_entry (before:CS.connection_state) (fin:G.finished) (raw:B.bytes)
  : Lemma
      (requires HH.protected_receive_ready before (M.Finished fin) 36 /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        completion_frame before /\ CS.protected_handshake_buffer_empty before.cs_model /\
        B.length before.cs_model.model_handshake.hs_transcript + 72 <= Bounds.max_transcript_len)
      (ensures completion_entry (CM.received_server_finished_state before fin raw))
  =
  received_application before fin raw;
  finished_length fin

let pending_completion_entry (before after:CS.connection_state) (fin:G.finished) (consumed:nat)
  : Lemma
      (requires DR.completed before after /\
        C.pending_prefix before == Some (M.Finished fin, consumed) /\
        HH.protected_receive_ready before (M.Finished fin) consumed /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        completion_frame before /\
        B.length before.cs_model.model_handshake.hs_transcript + 72 <= Bounds.max_transcript_len /\
        B.length before.cs_model.model_handshake.hs_buffers.hb_encrypted_server_handshake_bytes <=
          before.cs_model.model_handshake.hs_buffers.hb_encrypted_server_handshake_parsed + consumed)
      (ensures completion_entry after)
  =
  pending_finished before after fin consumed;
  finished_length fin;
  assert (Some? (CS.step_protected_handshake before.cs_model (C.pending_step before (M.Finished fin) consumed)))

let received_step_entry (step:HT.step) (input:B.bytes) (count:nat{count <= B.length input})
  (fragment:B.bytes) (fin:G.finished)
  : Lemma
      (requires HT.valid step /\ received_input step input /\
        DW.buffered_plaintext step.before.cs_model.model_record.record_read input ==
          Some (count, true, {M.content_type=T.Handshake; M.fragment=fragment}) /\
        WS.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake (M.Finished fin)) /\
        step.before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        completion_frame step.before /\ CS.protected_handshake_buffer_empty step.before.cs_model /\
        B.length step.before.cs_model.model_handshake.hs_transcript + 72 <= Bounds.max_transcript_len)
      (ensures HT.continuing step.action ==> completion_entry step.after)
  =
  received_step step input count fragment fin;
  if HT.continuing step.action then
    received_completion_entry step.before fin (Seq.slice input 0 count)

let selected (step:HT.step) : prop =
  match step.action with
  | HT.Local result _ _ -> result.ready_local_action.next_local_kind == CT.LocalSendClientFinished
  | _ -> False

let readiness (before:CS.connection_state) (network_len:nat)
  : Lemma
      (C.local_action_enabled before network_len 0 CT.LocalSendClientFinished <==>
        CLS.client_finished_ready before network_len)
  = ()

let executed (step:HT.step)
  : Lemma
      (requires HT.valid step /\ selected step)
      (ensures step.final_history == step.history /\ HT.continuing step.action /\
        (match step.action with
         | HT.Local result network _ ->
           result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk /\
           result.ready_local_resp.network_out_len == 58sz /\ result.ready_local_resp.app_out_len == 0sz /\
           CLS.client_finished_ready step.before (B.length network) /\
           (HT.write_complete step.action <==> result.ready_local_written == 58sz) /\
           SZ.v result.ready_local_written <= 58
         | _ -> False))
  =
  match step.action with
  | HT.Local result network _ ->
    assert (result.ready_local_action.next_local_ready);
    assert (result.ready_local_processed);
    readiness step.before (B.length network);
    assert (HL.local_execution_result step.before step.after CT.LocalSendClientFinished
      result.ready_local_resp (B.length network))
  | _ -> false_elim ()

let recorded (step:HT.step{HT.valid step /\ selected step})
  : GTot (pair:(G.finished & B.bytes){
      step.after == CM.sent_client_finished_state step.before (fst pair) (snd pair) /\
      CM.can_send_client_finished step.before (fst pair) (snd pair)})
  =
  executed step;
  let fin = ID.indefinite_description_ghost G.finished
    (fun fin -> exists raw.
      step.after == CM.sent_client_finished_state step.before fin raw /\
      CM.can_send_client_finished step.before fin raw) in
  let raw = ID.indefinite_description_ghost B.bytes
    (fun raw -> step.after == CM.sent_client_finished_state step.before fin raw /\
      CM.can_send_client_finished step.before fin raw) in
  fin, raw

let activated (before after:CS.connection_state) : prop =
  Workflow.application_ready after /\
  after.cs_model.model_config == before.cs_model.model_config /\
  after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
  after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
  (match before.cs_model.model_handshake.hs_keys.ks_client_application_traffic with
   | None -> False
   | Some material ->
     after.cs_model.model_record.record_write == {
       R.epoch=R.Application; R.alg=material.traffic_alg; R.seq=0;
       R.key=Some material.traffic_key; R.static_iv=Some material.traffic_iv })

let activate_model (before:CS.connection_state) (network_len:nat) (fin:G.finished) (raw:B.bytes)
  : Lemma
      (requires CLS.client_finished_ready before network_len)
      (ensures activated before (CM.sent_client_finished_state before fin raw))
  =
  Workflow.application_ready_correct (CM.sent_client_finished_state before fin raw)

let activation (step:HT.step)
  : Lemma
      (requires HT.valid step /\ selected step)
      (ensures activated step.before step.after)
  =
  executed step;
  let fin, raw = recorded step in
  match step.action with
  | HT.Local _ network _ -> activate_model step.before (B.length network) fin raw
  | _ -> false_elim ()

let drain_stutters (before after:CS.connection_state)
  : Lemma
      (requires Workflow.application_ready before /\ DR.completed before after)
      (ensures before == after)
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

let completed_tail (fuel:nat) (before after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.application_ready before /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures steps == [] /\ after == before /\ final_history == history /\
        last == (if fuel = 0 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk))
  =
  if fuel = 0 then () else
  match steps with
  | [] -> ()
  | _::_ -> ()

let workflow_step (step:HT.step)
  : Lemma
      (requires HT.valid step /\ selected step)
      (ensures Workflow.entry_active step.before /\ Workflow.application_ready step.after /\
        step.final_history == step.history /\
        (match step.action with
         | HT.Local result _ _ -> result.ready_local_processed /\ result.ready_local_resp.status == CT.StepOk
         | _ -> False))
  =
  executed step;
  activation step

let workflow (fuel:pos) (first:HT.step) (after:CS.connection_state)
  (final_history:RT.trace) (tail:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires selected first /\
        HT.follows first.before after first.history final_history (first::tail) /\
        Workflow.replay_status fuel after (first::tail) == Some last)
      (ensures after == first.after /\ final_history == first.history /\
        (if HT.write_complete first.action then
           (exists (drained:HT.step). tail == [drained] /\ HT.Drained? drained.action) /\
           last == (if fuel = 1 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)
         else tail == [] /\ last == DS.DriverWorkflowStepFailed))
  =
  workflow_step first;
  assert (HT.follows first.after after first.final_history final_history tail);
  if HT.write_complete first.action then
    (match tail with
     | [] -> ()
     | drained::rest ->
       assert (HT.Drained? drained.action);
       drain_stutters drained.before drained.after;
       Prefix.local_tail fuel after first drained rest;
       assert (HT.follows drained.after after drained.final_history final_history rest);
       completed_tail (fuel-1) drained.after after first.history final_history rest last)
  else ()

let ready_selected (step:HT.step)
  : Lemma
      (requires HT.valid step /\
        (match step.action with
         | HT.Local _ network _ -> CLS.client_finished_ready step.before (B.length network)
         | _ -> False))
      (ensures selected step)
  =
  match step.action with
  | HT.Local _ network _ ->
    readiness step.before (B.length network);
    assert (C.local_action_enabled step.before (B.length network) 0 CT.LocalSendClientFinished)
  | _ -> false_elim ()

let rec network_room (steps:list HT.step) : prop =
  match steps with
  | [] -> True
  | first::rest ->
    (match first.action with
     | HT.Local _ network _ -> 58 <= B.length network
     | _ -> True) /\ network_room rest

let rec capacity_room (capacity:nat{58 <= capacity}) (steps:list HT.step)
  : Lemma
      (requires HT.output_capacity capacity steps)
      (ensures network_room steps)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | _::rest -> capacity_room capacity rest

let public_network_room (before after:CS.connection_state) (history final_history:RT.trace)
  (fuel:nat) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  (steps:list HT.step)
  : Lemma
      (requires Connect.completion before after history final_history fuel status last steps)
      (ensures network_room steps)
  =
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  capacity_room (SZ.v DS.driver_network_out_capacity) steps

let ready_capacity (before:CS.connection_state) (capacity:nat{58 <= capacity})
  : Lemma
      (requires CLS.client_finished_ready before 58)
      (ensures CLS.client_finished_ready before capacity)
  = ()

let replay_local (fuel:pos) (after:CS.connection_state)
  (first:HT.step) (tail:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::tail) == Some last)
      (ensures HT.Local? first.action)
  = ()

let prepared_workflow (before:CS.connection_state) (fuel:pos)
  (last:DS.driver_workflow_status) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires CLS.client_finished_ready before 58 /\ network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures final_history == history /\
        (exists (first:HT.step) (tail:list HT.step).
          steps == first::tail /\ first.before == before /\ selected first /\ HT.valid first /\
          after == first.after /\ activated first.before after /\
          L.length steps == (if HT.write_complete first.action then 2 else 1) /\
          last == (if HT.write_complete first.action then
            (if fuel = 1 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)
            else DS.DriverWorkflowStepFailed)))
  =
  match steps with
  | [] -> ()
  | first::tail ->
    assert (HT.valid first /\ first.before == before /\ first.history == history);
    replay_local fuel after first tail last;
    (match first.action with
     | HT.Local _ network _ -> ready_capacity before (B.length network)
     | _ -> false_elim ());
    ready_selected first;
    workflow fuel first after final_history tail last;
    assert (L.length tail == (if HT.write_complete first.action then 1 else 0));
    assert (L.length (first::tail) == 1 + L.length tail) by (FStar.Tactics.trefl ());
    activation first

#push-options "--fuel 0 --ifuel 0"
let prepend_completion (before after:CS.connection_state) (fuel:nat{1 < fuel})
  (last:DS.driver_workflow_status) (steps remaining:list HT.step)
  : Lemma
      (requires snd (L.splitAt 2 steps) == remaining /\ L.length steps == 2 + L.length remaining /\
        (exists (first:HT.step) (tail:list HT.step).
          remaining == first::tail /\ first.before == before /\ selected first /\ HT.valid first /\
          after == first.after /\ activated first.before after /\
          L.length remaining == (if HT.write_complete first.action then 2 else 1) /\
          last == (if HT.write_complete first.action then
            (if fuel-1 = 1 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)
            else DS.DriverWorkflowStepFailed)))
      (ensures exists (first:HT.step) (tail:list HT.step).
        snd (L.splitAt 2 steps) == first::tail /\
        first.before == before /\ selected first /\ HT.valid first /\
        after == first.after /\ activated first.before after /\
        L.length steps == (if HT.write_complete first.action then 4 else 3) /\
        last == (if HT.write_complete first.action then
          (if fuel = 2 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)
          else DS.DriverWorkflowStepFailed))
  = ()
#pop-options

private let positive_tail (fuel:nat)
  : Lemma (requires fuel <> 0 /\ fuel <> 1) (ensures 0 < fuel - 1)
  = ()

let application_receipt
  (origin:CS.connection_state{Prefix.application_pending origin})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  : GTot prop =
  final_history == history /\
  (if fuel = 0 then steps == [] /\ after == origin /\ last == DS.DriverWorkflowExhausted
   else if fuel = 1 then
     L.length steps == 2 /\ after == Prefix.application_state origin /\
     last == DS.DriverWorkflowExhausted
   else exists (first:HT.step) (tail:list HT.step).
     snd (L.splitAt 2 steps) == first::tail /\
     first.before == Prefix.application_state origin /\ selected first /\ HT.valid first /\
     after == first.after /\ activated first.before after /\
     L.length steps == (if HT.write_complete first.action then 4 else 3) /\
     last == (if HT.write_complete first.action then
       (if fuel = 2 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)
       else DS.DriverWorkflowStepFailed))

let application_workflow
  (origin:CS.connection_state{completion_entry origin})
  (fuel:nat) (last:DS.driver_workflow_status)
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires network_room steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures application_receipt origin fuel last after history final_history steps)
  =
  prepared_entry origin;
  Prefix.application_extract origin fuel last after history final_history steps;
  if fuel = 0 then ()
  else match steps with
  | install::drained::remaining ->
    Prefix.split_pair 0 install drained remaining;
    assert (L.splitAt 0 remaining == ([],remaining)) by (FStar.Tactics.trefl ());
    assert (L.splitAt 2 steps == ([install;drained],remaining));
    if fuel = 1 then ()
    else (
      positive_tail fuel;
      assert (network_room (drained::remaining));
      assert (network_room remaining);
      assert (HT.follows (Prefix.application_state origin) after history final_history remaining);
      assert (Workflow.replay_status (fuel-1) after remaining == Some last);
      prepared_workflow (Prefix.application_state origin) (fuel-1) last after history final_history remaining;
      assert (L.length (install::drained::remaining) == 1 + (1 + L.length remaining))
        by (FStar.Tactics.trefl ());
      prepend_completion (Prefix.application_state origin) after fuel last steps remaining)
  | _ -> ()

let receiving_prefix_stops (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step)
  : Lemma
      (requires receiving_prefix_receipt before after history final_history steps middle /\
        not (receiving_control before))
      (ensures receiving_split steps == ([],steps) /\ middle == before)
  =
  match steps with
  | [] -> ()
  | first::_ ->
    if receiving_control first.before then assert False

let receiving_fuel_receipt (fuel:nat) (after:CS.connection_state) (steps:list HT.step)
  (last:DS.driver_workflow_status) (rounds:nat) : GTot prop =
  let front, remaining = receiving_split steps in
  L.length front == 2*rounds /\ rounds <= fuel /\
  Workflow.replay_status (fuel-rounds) after remaining == Some last

let prepend_receiving_fuel (fuel:pos) (after:CS.connection_state)
  (first second:HT.step) (tail:list HT.step) (last:DS.driver_workflow_status) (rounds:nat)
  : Lemma
      (requires receiving_control first.before /\ receiving_control second.before /\
        receiving_fuel_receipt (fuel-1) after tail last rounds)
      (ensures receiving_fuel_receipt fuel after (first::second::tail) last (rounds+1))
  =
  let front, remaining = receiving_split tail in
  assert (receiving_split (first::second::tail) == (first::second::front,remaining));
  assert (L.length (first::second::front) == 1 + (1 + L.length front))
    by (FStar.Tactics.trefl ())

private let replay_pair_shape (fuel:pos) (after:CS.connection_state)
  (first second:HT.step) (tail:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::second::tail) == Some last)
      (ensures (HT.Drained? second.action \/ HT.Network? second.action) /\
        (match second.action with
         | HT.Network _ _ _ _ result -> BS.DriveExhausted? result.completed_drive_outcome ==> tail == []
         | _ -> True))
  =
  match first.action, second.action with
  | HT.Local _ _ _, HT.Drained -> ()
  | HT.Local _ _ _, HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveExhausted -> ()
     | _ -> ())
  | _ -> ()

private let replay_pair_tail (fuel:pos) (after:CS.connection_state)
  (first second:HT.step) (tail:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::second::tail) == Some last /\
        HT.continuing second.action)
      (ensures Workflow.replay_status (fuel-1) after tail == Some last)
  =
  match first.action, second.action with
  | HT.Local _ _ _, HT.Drained -> ()
  | HT.Local _ _ _, HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield _ _ _ _ -> ()
     | _ -> ())
  | _ -> ()

let rec receiving_finished_fuel (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires completion_frame before /\ receiving_exit before /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        receiving_networks steps /\ HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        receiving_prefix_receipt before after history final_history steps middle /\
        middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
      (ensures exists rounds. receiving_fuel_receipt fuel after steps last rounds)
      (decreases fuel)
  =
  if not (receiving_control before) then (
    receiving_prefix_stops before after middle history final_history steps;
    FStar.Classical.exists_intro (receiving_fuel_receipt fuel after steps last) 0
  ) else match steps with
  | [] -> assert False
  | first::rest ->
    assert (0 < fuel);
    replay_local fuel after first rest last;
    receiving_local first;
    (match first.action with
     | HT.Local result _ _ ->
       if result.ready_local_processed then authentication_frame first
     | _ -> false_elim ());
    receiving_step_frame first;
    (match rest with
     | [] -> assert False
     | second::tail ->
       assert (receiving_control second.before);
       replay_pair_shape fuel after first second tail last;
       receiving_step_frame second;
       let front, remaining = receiving_split tail in
       assert (receiving_split steps == (first::second::front, remaining));
       assert (receiving_prefix_receipt second.after after history final_history tail middle);
       (match second.action with
        | HT.Drained -> ()
        | HT.Network old_network network old_app app result ->
          (match result.completed_drive_outcome with
           | BS.DriveYield _ _ _ _ -> ()
           | BS.DriveReject input _ _ ->
             rejected_network second.before second.after input.buffered_network_read.network_read_buffer_resp
               (BN.result_input input) old_network network old_app app;
             receiving_prefix_stops second.after after middle history final_history tail;
             assert False
           | BS.DriveExhausted -> assert False
           | _ -> false_elim ())
        | _ -> false_elim ());
       replay_pair_tail fuel after first second tail last;
       receiving_finished_fuel second.after after middle history final_history tail (fuel-1) last;
       let rounds = ID.indefinite_description_ghost nat
         (receiving_fuel_receipt (fuel-1) after tail last) in
       prepend_receiving_fuel fuel after first second tail last rounds;
       FStar.Classical.exists_intro (receiving_fuel_receipt fuel after steps last) (rounds+1))

let rec receiving_split_room (steps:list HT.step)
  : Lemma
      (requires network_room steps)
      (ensures network_room (snd (receiving_split steps)))
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | _::rest -> receiving_split_room rest

let prefix_completion_entry (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step)
  : Lemma
      (requires receiving_prefix_receipt before after history final_history steps middle /\
        receiving_control before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
        CS.protected_handshake_buffer_empty middle.cs_model /\
        B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len)
      (ensures completion_entry middle)
  = ()

let receiving_application_workflow (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires completion_frame before /\ receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
        Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        receiving_networks steps /\ network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        receiving_prefix_receipt before after history final_history steps middle /\
        middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
        CS.protected_handshake_buffer_empty middle.cs_model /\
        B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len)
      (ensures exists (rounds:nat{rounds <= fuel}).
        receiving_fuel_receipt fuel after steps last rounds /\
        application_receipt middle (fuel-rounds) last after history final_history
          (snd (receiving_split steps)))
  =
  prefix_completion_entry before after middle history final_history steps;
  receiving_finished_fuel before after middle history final_history steps fuel last;
  let rounds = ID.indefinite_description_ghost nat (receiving_fuel_receipt fuel after steps last) in
  receiving_split_room steps;
  application_workflow middle (fuel-rounds) last after history final_history (snd (receiving_split steps));
  FStar.Classical.exists_intro
    (fun (rounds:nat{rounds <= fuel}) ->
      receiving_fuel_receipt fuel after steps last rounds /\
      application_receipt middle (fuel-rounds) last after history final_history
        (snd (receiving_split steps)))
    rounds
