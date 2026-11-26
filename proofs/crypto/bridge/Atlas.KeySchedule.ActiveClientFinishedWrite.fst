module Atlas.KeySchedule.ActiveClientFinishedWrite

module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Send = TLS13.Impl.ConnectionState.LocalSend
module Canon = TLS13.Spec.StateMachine.Canonical
module CL = TLS13.ConnectionLog
module B = TLS13.Bytes
module M = TLS13.Messages
module R = TLS13.Record.Spec
module W = TLS13.Wire.Spec
module T = TLS13.Types
module K = TLS13.Keys
module C = TLS13.Crypto.Spec
module Reveal = TLS13.Wire.Spec.Reveal.Record
module CSL = TLS13.ConnectionState.Lemmas
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module Client = TLS13.Impl.Client
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module HL = TLS13.Impl.Handle.Local
module Reach = TLS13.Spec.StateMachine.Reachability
module Clock = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module Seq = FStar.Seq
module CPI = Common.ProtocolImplementation

let message (st:CS.connection_state{Some? st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic}) =
  let h = st.cs_model.model_handshake in
  K.finished_verify_data (Some?.v h.hs_keys.ks_client_handshake_traffic).traffic_secret (C.sha256 h.hs_transcript)

let produce (st:CS.connection_state) (capacity:nat{Send.client_finished_ready st capacity})
  : GTot (raw:B.bytes{B.length raw == 58 /\ CM.can_send_client_finished st (message st) raw /\
    (exists frag. W.parse_record raw == Some (T.Application_data,frag,58))}) =
  let fin = message st in
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len fin;
  let raw = Atlas.KeySchedule.ActiveFlightPacket.seal st.cs_model (M.Finished fin) in
  assert (TLS13.Handshake.Spec.verify_finished (Some?.v st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic).traffic_secret
    (C.sha256 st.cs_model.model_handshake.hs_transcript) fin);
  raw

let output (st:CS.connection_state) (capacity:nat) : GTot (CS.connection_state & B.bytes & CT.client_status) =
  if Send.client_finished_ready st capacity then
    let raw = produce st capacity in CM.sent_client_finished_state st (message st) raw, raw, CT.StepOk
  else CM.local_fail_state st CM.tls_unexpected_message_error, B.empty, CT.IllegalTransition

let handshake_writer (st:CS.connection_state{Reach.connection_state_consistent st})
  (capacity:nat{Send.client_finished_ready st capacity})
  : Lemma (let w = st.cs_model.model_record.record_write in
    let t = (Some?.v st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic).traffic_secret in
    Atlas.KeySchedule.ClientFinishedOutput.writing st w.alg w.seq t /\
    produce st capacity == Atlas.KeySchedule.ClientFinishedOutput.packet w.alg w.seq st.cs_model.model_handshake.hs_transcript t) =
  let w = st.cs_model.model_record.record_write in
  let t = (Some?.v st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic).traffic_secret in
  CSL.lemma_client_finished_verified_write_epoch_handshake st;
  CSL.lemma_connection_state_consistent_record_keys_consistent_for_config_role st;
  CSL.lemma_handshake_record_direction_material_matches_key_schedule_for_role CS.ClientEndpoint CS.TrafficWrite st.cs_model;
  CSL.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  Seq.lemma_eq_elim (Some?.v w.key) (K.derive_aead_key w.alg t);
  Seq.lemma_eq_elim (Some?.v w.static_iv) (K.derive_aead_iv t);
  assert (w == Atlas.KeySchedule.Records.traffic_state R.Handshake w.alg w.seq t);
  Atlas.KeySchedule.Records.sealed_correspondence R.Handshake w.alg w.seq t (M.Finished (message st)) (produce st capacity)

let action = {CT.next_local_ready=true;next_local_kind=CT.LocalSendClientFinished;next_local_payload=CT.LocalPayloadNone}

let step (st:CS.connection_state) (h:RT.trace) (capacity:SZ.t) (cap:nat) : GTot H.step =
  let after,raw,status = output st (SZ.v capacity) in
  let network = B.append raw (B.zeros (SZ.v capacity - B.length raw)) in
  let resp = {CT.status=status;network_out_len=SZ.uint_to_t (B.length raw);app_out_len=0sz} in
  let local = {DS.ready_local_action=action;ready_local_processed=true;ready_local_resp=resp;
    ready_local_written=SZ.uint_to_t (min cap (B.length raw))} in
  {H.before=st;after;history=h;final_history=h;action=H.Local local network B.empty}

// The application reader can already be installed. Replace it as well as
// the two pending slots, but do not rewrite the handshake writer or the log.
let rekey (st:CS.connection_state) (client server:CS.traffic_key_material) (reader:R.direction_state)
  : CS.connection_state =
  let m = st.cs_model in let h = m.model_handshake in
  {st with cs_model={m with model_record={m.model_record with record_read=reader};
    model_handshake={h with hs_keys={h.hs_keys with
      ks_client_application_traffic=Some client;ks_server_application_traffic=Some server}}}}

let rekey_write (st:CS.connection_state) (client server:CS.traffic_key_material) (reader:R.direction_state)
  (h:RT.trace) (capacity:SZ.t) (cap:nat) (fuel:pos)
  : Lemma (requires Some? st.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
    Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic)
    (ensures (let other = rekey st client server reader in let n = SZ.v capacity in
      let a = step st h capacity cap in let b = step other h capacity cap in
      (Send.client_finished_ready st n <==> Send.client_finished_ready other n) /\
      b.action == a.action /\ b.after.cs_wire_log == a.after.cs_wire_log /\ b.after.cs_event_log == a.after.cs_event_log /\
      Clock.advance (Clock.Tick fuel) b == Clock.advance (Clock.Tick fuel) a /\
      b.after.cs_model.model_record.record_read == reader /\
      (Send.client_finished_ready st n ==> (let w = b.after.cs_model.model_record.record_write in
        w.epoch == R.Application /\ w.seq == 0 /\ w.alg == client.traffic_alg /\
        w.key == Some client.traffic_key /\ w.static_iv == Some client.traffic_iv)))) =
  let other = rekey st client server reader in let n = SZ.v capacity in
  if Send.client_finished_ready st n then assert (produce st n == produce other n)

private let selected (st:CS.connection_state) (n:nat)
  : Lemma (requires Client.local_action_enabled st n 0 CT.LocalSendClientFinished)
    (ensures Client.next_local_action_exact st n 0 action) =
  let one (k:CT.local_event_kind) : Lemma
    (Client.local_action_enabled st n 0 k ==> k == CT.LocalSendClientFinished) =
    match k with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
    | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
    | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
    | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
    | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
    | CT.LocalFail | CT.LocalProcessPendingHandshake -> () in
  FStar.Classical.forall_intro one

private let legal (st after:CS.connection_state) (ev:CS.conn_event) (raw net:B.bytes) (resp:CT.client_response)
  : Lemma (requires CS.legal_connection_delta st {CS.delta_event=ev;delta_raw_sent=raw;delta_raw_received=B.empty} after /\
    resp.app_out_len == 0sz /\ SZ.v resp.network_out_len == B.length raw /\ B.length raw <= B.length net /\
    CPI.output_prefix net resp.network_out_len == raw /\
    (match ev with
     | CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.Finished fin)} ->
       resp.status == CT.StepOk /\ CM.can_send_client_finished st fin raw /\
       (exists frag. W.parse_record raw == Some (T.Application_data,frag,B.length raw))
     | CS.ConnLocalEvent (CS.LocalFail e) -> e == CM.tls_unexpected_message_error /\ resp.status == CT.IllegalTransition /\ raw == B.empty
     | _ -> False))
    (ensures CT.local_event_end_to_end_correct st after resp CT.LocalSendClientFinished B.empty net B.empty) =
  let kind = CT.LocalSendClientFinished in
  assert (CT.legal_response_for_event st after resp ev raw B.empty net B.empty);
  introduce exists e sent recv. CT.legal_response_for_event st after resp e sent recv net B.empty with ev raw B.empty and ();
  (match ev with
   | CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.Finished fin)} ->
     eliminate exists frag. W.parse_record raw == Some (T.Application_data,frag,B.length raw) with (
       introduce exists ct f. W.parse_record (CT.response_network_out resp net) == Some (ct,f,SZ.v resp.network_out_len)
         with T.Application_data frag and ());
     introduce exists e sent recv. CT.legal_local_response st after resp kind B.empty e sent recv net B.empty
       with ev raw B.empty and ()
   | CS.ConnLocalEvent (CS.LocalFail _) -> SZ.size_v_inj resp.network_out_len
   | _ -> false_elim ());
  CT.lemma_local_event_step_correct_end_to_end st after resp kind B.empty net B.empty

let generates (st:CS.connection_state{Reach.connection_state_consistent st}) (h:RT.trace)
  (capacity:SZ.t{Client.local_action_enabled st (SZ.v capacity) 0 CT.LocalSendClientFinished}) (cap:nat) (fuel:pos)
  : Lemma (let s = step st h capacity cap in let after,raw,status = output st (SZ.v capacity) in
    H.valid s /\ s.after == after /\ Reach.connection_state_consistent after /\ after.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\
    Clock.advance (Clock.Tick fuel) s == Some (if status = CT.StepOk && B.length raw <= cap then Clock.Drain fuel
      else Clock.Stop DS.DriverWorkflowStepFailed) /\ J.exact st /\ J.exact after /\ Q.new_milestones s == [] /\
    H.step_sent B.empty s.action == B.take (min cap (B.length raw)) raw) =
  let n = SZ.v capacity in let after,raw,status = output st n in
  let s = step st h capacity cap in let H.Local local net _ = s.action in let resp = local.ready_local_resp in
  selected st n;
  FStar.Seq.Properties.append_slices raw (B.zeros (n - B.length raw));
  assert (CPI.output_prefix net resp.network_out_len == raw);
  let ev = if Send.client_finished_ready st n then (
    let fin = message st in CM.lemma_sent_client_finished_state_evolves st fin raw;
    introduce exists f r. after == CM.sent_client_finished_state st f r /\ CM.can_send_client_finished st f r with fin raw and ();
    CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.Finished fin)})
  else (CM.lemma_local_fail_state_evolves st CM.tls_unexpected_message_error;
    CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error)) in
  assert (HL.local_execution_result st after CT.LocalSendClientFinished resp (B.length net));
  legal st after ev raw net resp;
  Seq.append_empty_r st.cs_wire_log.raw_received;
  TLS13.Impl.Client.StartPreservation.local st after resp CT.LocalSendClientFinished B.empty net B.empty;
  AT.from_payload st after local B.empty net B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (H.valid s);
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.entry_active st);
  Atlas.KeySchedule.ClientHelloTransport.prefix_written raw net resp.network_out_len local.ready_local_written;
  Seq.append_empty_l (CPI.output_prefix net local.ready_local_written);
  J.reachable st; J.reachable after; J.append_event st after ev;
  match J.journal st with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()

private let unique (st:CS.connection_state) (n:nat{Send.client_finished_ready st n})
  (fin:TLS13.Wire.Generated.Finished.finished) (raw:B.bytes{CM.can_send_client_finished st fin raw})
  : Lemma (fin == message st /\ raw == produce st n) =
  let w = st.cs_model.model_record.record_write in
  let m = M.Finished fin in
  let ev = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake m} in
  assert (CS.legal_event st.cs_model ev);
  Seq.lemma_eq_elim fin (message st);
  Atlas.KeySchedule.Records.sealed_serialized w m raw;
  Atlas.KeySchedule.Records.sealed_serialized w m (produce st n);
  let same (a b:B.bytes{Atlas.KeySchedule.Records.serialized w m a /\ Atlas.KeySchedule.Records.serialized w m b})
    : Lemma (a == b) =
    let ct (r:B.bytes{Atlas.KeySchedule.Records.serialized w m r}) =
      FStar.IndefiniteDescription.indefinite_description_ghost B.bytes (fun c ->
        Seq.equal r (W.serialize_record T.Application_data c) /\
        R.seal w (Canon.record_header_aad r) {R.content_type=T.Application_data;fragment=Canon.sent_tls_inner_plaintext_fragment (M.TlsHandshake m)}
          == Some (c,R.next_seq w)) in
    let ca = ct a in let cb = ct b in
    Seq.lemma_eq_elim (Canon.record_header_aad a) (Canon.application_data_record_header (B.length (W.serialize_handshake m) + 17));
    Seq.lemma_eq_elim (Canon.record_header_aad b) (Canon.application_data_record_header (B.length (W.serialize_handshake m) + 17));
    Seq.lemma_eq_elim a (W.serialize_record T.Application_data ca);
    Seq.lemma_eq_elim b (W.serialize_record T.Application_data cb) in
  same raw (produce st n)

let actual (s:H.step{H.valid s /\ Reach.connection_state_consistent s.before}) (capacity:SZ.t)
  (cap:nat) (fuel:pos)
  : Lemma (requires (match s.action with | H.Local r net _ ->
      B.length net == SZ.v capacity /\ Client.local_action_enabled s.before (B.length net) 0 CT.LocalSendClientFinished /\
      SZ.v r.ready_local_written == min cap (SZ.v r.ready_local_resp.network_out_len) | _ -> False))
    (ensures (let generated = step s.before s.history capacity cap in
      s.after == generated.after /\ s.final_history == s.history /\
      Clock.advance (Clock.Tick fuel) s == Clock.advance (Clock.Tick fuel) generated /\
      H.step_sent B.empty s.action == H.step_sent B.empty generated.action /\
      H.step_received B.empty s.action == B.empty /\ J.exact s.before /\ J.exact s.after /\
      Q.new_milestones s == [])) =
  match s.action with
  | H.Local r net app ->
    let st = s.before in let n = B.length net in let resp = r.ready_local_resp in
    selected st n;
    let _,raw,_ = output st n in
    generates st s.history capacity cap fuel;
    if Send.client_finished_ready st n then (
      let fin,wire = Atlas.KeySchedule.ClientFinished.recorded s in
      unique st n fin wire;
      let payload = FStar.IndefiniteDescription.indefinite_description_ghost B.bytes
        (fun payload -> CT.local_event_end_to_end_correct st s.after resp CT.LocalSendClientFinished payload net app) in
      DS.lemma_local_event_wire_lengths st s.after resp CT.LocalSendClientFinished payload net app;
      Seq.lemma_eq_elim s.after.cs_wire_log.raw_sent (B.append st.cs_wire_log.raw_sent (CT.response_network_out resp net));
      FStar.Seq.Properties.lemma_append_inj st.cs_wire_log.raw_sent wire st.cs_wire_log.raw_sent (CT.response_network_out resp net);
      Atlas.KeySchedule.ClientHelloTransport.prefix_written raw net resp.network_out_len r.ready_local_written;
      Seq.append_empty_l (CPI.output_prefix net r.ready_local_written))
    else (SZ.size_v_inj r.ready_local_written; Seq.lemma_eq_elim (CPI.output_prefix net r.ready_local_written) B.empty;
      Seq.append_empty_l B.empty)
  | _ -> false_elim ()
