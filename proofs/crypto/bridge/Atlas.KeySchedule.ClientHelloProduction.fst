module Atlas.KeySchedule.ClientHelloProduction

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module HT = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module DS = TLS13.Impl.Client.Driver.State
module HL = TLS13.Impl.Handle.Local
module Hello = Atlas.KeySchedule.ClientHello
module Receive = Atlas.KeySchedule.ClientServerHelloPrefix
module Transport = Atlas.KeySchedule.ClientFlightTransport
module CP = Atlas.KeySchedule.Checkpoints
module CPI = Common.ProtocolImplementation
module History = Common.TCP.History
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Sem = TLS13.Wire.Semantics
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let packet (start:CS.handshake_start) : GTot B.bytes =
  CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ClientHello (CM.client_hello_of_start start)))

let classical (start:CS.handshake_start{start.start_client_hybrid_private == None})
  : Lemma
      (CS.client_hello_hybrid_key_share (CM.client_hello_of_start start) == None /\
       CM.client_hello_kex_group_for (CM.client_hello_of_start start) == C.KexX25519)
  =
  assert_norm (Sem.clientHello_key_share_x25519mlkem768
    (CM.client_hello_of_start {start with start_client_hybrid_private = None}) == None);
  assert_norm (Sem.clientHello_key_share_x25519
    (CM.client_hello_of_start {start with start_client_hybrid_private = None}) ==
    Some start.start_client_key_share_public);
  assert ({start with start_client_hybrid_private = None} == start)

// Disabling the hybrid offer does not restrict this driver to X25519.
let classical_p256_offer (start:CS.handshake_start{start.start_client_hybrid_private == None})
  : Lemma (CS.client_hello_kex (CM.client_hello_of_start start) C.KexP256 ==
      Some start.start_client_p256_public) =
  assert_norm (Sem.clientHello_key_share_secp256r1
    (CM.client_hello_of_start {start with start_client_hybrid_private = None}) ==
    Some start.start_client_p256_public);
  assert ({start with start_client_hybrid_private = None} == start)

let state (before after:CS.connection_state) (start:CS.handshake_start{CM.valid_start start})
  : Lemma
      (requires before.cs_model.model_handshake.hs_start == Some start /\
        after == CM.sent_client_hello_state before (CM.client_hello_of_start start) (packet start))
      (ensures
        Hello.profile (CM.client_hello_of_start start) start.start_client_key_share_public /\
        CP.parseback (M.ClientHello (CM.client_hello_of_start start)) /\
        after.cs_model.model_config == before.cs_model.model_config /\
        after.cs_model.model_handshake.hs_start == Some start /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
        after.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
        after.cs_model.model_handshake.hs_transcript ==
          B.append before.cs_model.model_handshake.hs_transcript
            (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start))) /\
        after.cs_wire_log.raw_sent == B.append before.cs_wire_log.raw_sent (packet start) /\
        after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
        (before.cs_model.model_config.config_role == CS.ClientEndpoint /\
         CS.protected_handshake_buffer_empty before.cs_model /\
         before.cs_model.model_handshake.hs_keys.ks_handshake_secret == None /\
         before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
         before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None ==>
         Receive.pending after))
  =
  Hello.sent_state before after start (packet start);
  Hello.actual start;
  Hello.parseback (Hello.of_start start) start.start_client_key_share_public;
  Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received

let written (before after:CS.connection_state) (start:CS.handshake_start{CM.valid_start start})
  (result:DS.ready_local_action_result) (network application:B.bytes)
  : Lemma
      (requires AT.functional before after result network application /\
        result.ready_local_processed /\
        result.ready_local_action.next_local_kind == CT.LocalSendClientHello /\
        after == CM.sent_client_hello_state before (CM.client_hello_of_start start) (packet start))
      (ensures
        CPI.output_prefix network result.ready_local_resp.network_out_len == packet start /\
        SZ.v result.ready_local_resp.network_out_len == B.length (packet start) /\
        History.bytes_exact_prefix (CPI.output_prefix network result.ready_local_written) (packet start))
  =
  let payload = ID.indefinite_description_ghost B.bytes
    (fun payload -> CT.local_event_end_to_end_correct before after result.ready_local_resp
      result.ready_local_action.next_local_kind payload network application) in
  DS.lemma_local_event_wire_lengths before after result.ready_local_resp
    result.ready_local_action.next_local_kind payload network application;
  Seq.lemma_eq_elim after.cs_wire_log.raw_sent
    (B.append before.cs_wire_log.raw_sent (CT.response_network_out result.ready_local_resp network));
  SP.lemma_append_inj before.cs_wire_log.raw_sent (packet start)
    before.cs_wire_log.raw_sent (CT.response_network_out result.ready_local_resp network);
  assert (CT.local_event_step_correct before after result.ready_local_resp
    result.ready_local_action.next_local_kind payload network application);
  assert (CT.some_legal_response before after result.ready_local_resp network application);
  assert (CT.response_wf result.ready_local_resp network application);
  Seq.lemma_eq_intro (CPI.output_prefix network result.ready_local_written)
    (Seq.slice (packet start) 0 (SZ.v result.ready_local_written))

let actual (step:HT.step) (capacity:nat)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ HT.output_capacity capacity [step] /\
        Client.local_action_enabled step.before capacity 0 CT.LocalSendClientHello)
      (ensures
        step.final_history == step.history /\
        (match step.action with
         | HT.Local result network _ ->
           result.ready_local_processed /\ result.ready_local_action.next_local_kind == CT.LocalSendClientHello /\
           result.ready_local_resp.app_out_len == 0sz /\
           (result.ready_local_resp.status == CT.StepOk <==> CLH.client_hello_ready step.before capacity) /\
           (if result.ready_local_resp.status = CT.StepOk then
             exists (start:CS.handshake_start).
               step.before.cs_model.model_handshake.hs_start == Some start /\ CM.valid_start start /\
               step.after == CM.sent_client_hello_state step.before (CM.client_hello_of_start start) (packet start) /\
               Hello.profile (CM.client_hello_of_start start) start.start_client_key_share_public /\
               CP.parseback (M.ClientHello (CM.client_hello_of_start start)) /\
               CPI.output_prefix network result.ready_local_resp.network_out_len == packet start /\
               SZ.v result.ready_local_resp.network_out_len == B.length (packet start) /\
               History.bytes_exact_prefix (HT.step_sent step.before.cs_wire_log.raw_sent step.action)
                 (B.append step.before.cs_wire_log.raw_sent (packet start))
            else
              result.ready_local_resp.status == CT.IllegalTransition /\
              step.after == CM.local_fail_state step.before CM.tls_unexpected_message_error /\
              result.ready_local_resp.network_out_len == 0sz /\
              HT.write_complete step.action /\
              HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent)
         | _ -> False))
  =
  match step.action with
  | HT.Local result network application ->
    assert (result.ready_local_processed /\ result.ready_local_action.next_local_kind == CT.LocalSendClientHello);
    assert (HL.local_execution_result step.before step.after CT.LocalSendClientHello
      result.ready_local_resp capacity);
    if result.ready_local_resp.status = CT.StepOk then (
      let start = Some?.v step.before.cs_model.model_handshake.hs_start in
      let raw = ID.indefinite_description_ghost B.bytes
        (fun raw -> step.after == CM.sent_client_hello_state step.before (CM.client_hello_of_start start) raw /\
          Seq.equal raw (packet start)) in
      Seq.lemma_eq_elim raw (packet start);
      state step.before step.after start;
      written step.before step.after start result network application;
      Transport.prefix_prepend step.before.cs_wire_log.raw_sent
        (CPI.output_prefix network result.ready_local_written) (packet start)
    ) else (
      SZ.size_uint_to_t_inj 0;
      SZ.size_v_inj result.ready_local_written;
      Seq.append_empty_r step.before.cs_wire_log.raw_sent
    )
  | _ -> false_elim ()
