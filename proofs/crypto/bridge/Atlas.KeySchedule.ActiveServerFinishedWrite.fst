module Atlas.KeySchedule.ActiveServerFinishedWrite

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CSL = TLS13.ConnectionState.Lemmas
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module ST = TLS13.Impl.Server.Types
module LT = TLS13.Impl.Server.LocalTrace
module H = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module Gate = TLS13.Impl.ConnectionState.Queries
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module SZ = FStar.SizeT
module Seq = FStar.Seq

let enabled (st:CS.connection_state) = ST.server_end_to_end_invariant st /\ Gate.server_finished_gate st
let kind = ST.LocalSendServerFinished

let tag (st:CS.connection_state{enabled st}) =
  let h = st.cs_model.model_handshake in
  TLS13.Keys.finished_verify_data (Some?.v h.hs_keys.ks_server_handshake_traffic).traffic_secret (C.sha256 h.hs_transcript)

let writer (st:CS.connection_state{enabled st}) : GTot (w:Packet.writer{w == st.cs_model.model_record.record_write}) =
  CSL.lemma_server_handshake_write_record_has_keys st;
  st.cs_model.model_record.record_write

let seal_tag (st:CS.connection_state{enabled st}) (fin:C.digest32)
  : GTot (raw:B.bytes{raw == Packet.encode (writer st) (M.Finished fin) /\ B.length raw == 58 /\
    CS.raw_records_exactly raw TLS13.Types.Application_data 1 /\
    (exists ct. TLS13.Wire.Spec.parse_record raw == Some (TLS13.Types.Application_data,ct,58)) /\
    TLS13.Spec.StateMachine.Replay.raw_records_segmented raw TLS13.Types.Application_data 1 /\
    TLS13.Spec.StateMachine.Canonical.sent_event_seal_projection st.cs_model
      (CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.Finished fin)}) raw}) =
  CSL.lemma_server_handshake_write_record_has_keys st;
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len fin;
  Packet.seal st.cs_model (M.Finished fin)

let wire (st:CS.connection_state{enabled st})
  : GTot (raw:B.bytes{raw == seal_tag st (tag st) /\ B.length raw == 58 /\ CM.can_send_server_finished st (tag st) raw /\
    TLS13.Spec.StateMachine.Replay.raw_records_segmented raw TLS13.Types.Application_data 1 /\
    TLS13.Spec.StateMachine.Canonical.sent_event_seal_projection st.cs_model
      (CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.Finished (tag st))}) raw}) =
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len (tag st);
  seal_tag st (tag st)

let local (st:CS.connection_state{enabled st}) (cap:nat)
  : GTot (l:LT.step{SZ.v l.written == min cap 58 /\ SZ.v l.response.network_out_len == 58}) =
  let raw = wire st in
  {before=st;after=CM.sent_server_finished_state st (tag st) raw;kind;network=raw;application=B.empty;
    entropy=[];response={ST.status=ST.StepOk;network_out_len=58sz;app_out_len=0sz};written=SZ.uint_to_t (min 58 cap)}

let step (st:CS.connection_state{enabled st}) (cap:nat) : GTot H.step =
  let l = local st cap in {before=st;after=l.after;action=H.Local (BL.write_status l.response l.written) [l]}

module R = TLS13.Record.Spec
module Records = Atlas.KeySchedule.Records
module Keys = TLS13.Keys

let handshake_writer (st:CS.connection_state{enabled st})
  : Lemma (let w = writer st in let t = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
    w == Records.traffic_state R.Handshake w.alg w.seq t /\
    st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret w.alg t) /\
    wire st == Atlas.KeySchedule.ActiveFinishedWrite.packet st t) =
  let w = writer st in let fin = tag st in let raw = wire st in
  let t = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  CM.lemma_sent_server_finished_state_evolves st fin raw;
  CSL.lemma_server_handshake_send_write_epoch_not_application st (CM.sent_server_finished_state st fin raw) (M.Finished fin);
  CSL.lemma_connection_state_consistent_record_keys_consistent_for_config_role st;
  assert (w.epoch == R.Handshake);
  CSL.lemma_handshake_record_direction_material_matches_key_schedule_for_role CS.ServerEndpoint CS.TrafficWrite st.cs_model;
  CSL.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  Seq.lemma_eq_elim (Some?.v w.key) (Keys.derive_aead_key w.alg t);
  Seq.lemma_eq_elim (Some?.v w.static_iv) (Keys.derive_aead_iv t);
  TLS13.Wire.Spec.lemma_serialize_tls_message_handshake (M.Finished fin)

let generates (st:CS.connection_state{enabled st}) (cap:nat) (identity secret:B.bytes)
  : Lemma (let l = local st cap in let s = step st cap in
    LT.valid identity secret l /\ H.valid identity secret s /\ ST.server_end_to_end_invariant s.after /\
    s.after.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\ s.after.cs_model.model_config == st.cs_model.model_config /\
    H.step_sent B.empty s.action == B.take (min cap 58) (wire st) /\
    (H.write_complete s.action <==> 58 <= cap) /\ (H.continuing s.action <==> 58 <= cap)) =
  let l = local st cap in let raw = wire st in let fin = tag st in
  let ev = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.Finished fin)} in
  let delta = {CS.delta_event=ev;delta_raw_sent=raw;delta_raw_received=B.empty} in
  CM.lemma_sent_server_finished_state_evolves st fin raw;
  CSL.lemma_step_model_preserves_config st.cs_model ev l.after.cs_model;
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st delta l.after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st delta l.after;
  CSL.lemma_connection_state_protected_raw_segmented_replay l.after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st delta l.after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st delta l.after;
  assert (ST.server_end_to_end_invariant l.after);
  Seq.lemma_eq_intro (Seq.slice raw 0 58) raw;
  Seq.lemma_eq_intro (Seq.slice B.empty 0 0) B.empty;
  Seq.append_empty_r st.cs_wire_log.raw_received;
  assert (ST.legal_local_response st l.after l.response kind B.empty ev raw B.empty raw B.empty);
  introduce exists e sent recv. ST.legal_local_response st l.after l.response kind B.empty e sent recv raw B.empty
    with ev raw B.empty and ();
  ST.lemma_server_local_event_end_to_end_correct_intro st l.after l.response kind B.empty ev raw B.empty raw B.empty;
  introduce exists chain. ST.server_local_event_input_ready_with_credentials st kind B.empty chain identity with B.empty and ();
  assert (LT.valid identity secret l);
  LT.single identity secret l;
  Seq.append_empty_l (B.take (min cap 58) raw);
  if 58 <= cap then SZ.size_v_inj l.written

module N = Atlas.KeySchedule.ActiveHandshake
module Clock = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module Source = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Ledger = Atlas.KeySchedule.ActiveFinishedLedger
module W = TLS13.Impl.Server.Driver.BufferedWorkflow

let entry (p:N.point) (st:CS.connection_state{enabled st}) : GTot Ledger.entry =
  let h = st.cs_model.model_handshake in
  {key=TLS13.Keys.finished_key (Some?.v h.hs_keys.ks_server_handshake_traffic).traffic_secret;
   transcript=h.hs_transcript;tag=tag st;observation=Mil.observation p h (tag st)}

let issue (p:N.point) (st:CS.connection_state{enabled st}) (fuel:pos) (available cap:nat)
  : GTot (Clock.cursor & N.quantum CS.connection_state N.Server available cap) =
  let s = step st cap in
  let pc = if cap >= 58 then Clock.boundary (fuel-1) s.after else Clock.Stop W.HandshakeTransportFailed in
  pc,{local'=s.after;consumed=0;emitted=B.take (min cap 58) (wire st);draws=[];attempts=[];
    milestones=Ledger.events [entry p st];outcome=Clock.public_status pc}

private let local_entry (src:Auth.source) (l:LT.step{LT.valid src.cred.identity src.cred.scalar l /\
    enabled l.before /\ l.kind == ST.LocalSendServerFinished})
  : Lemma (Ledger.entry_of src.cred src.signer l == Some (entry src.cred.verification_point l.before)) =
  match J.receipt_of src.cred src.signer l with | Some (J.Production _ _) -> () | _ -> false_elim ()

let action (src:Auth.source) (st:CS.connection_state{enabled st /\ st.cs_model.model_config == src.cfg})
  (fuel:pos) (available cap:nat)
  : Lemma (let pc,q = issue src.cred.verification_point st fuel available cap in let s = step st cap in
    H.valid src.cred.identity src.cred.scalar s /\
    Clock.advance (Clock.Tick fuel) s == Some pc /\ Source.acts src st q /\
    H.step_draws s.action == [] /\ Ledger.quantum src.cred src.signer s == [entry src.cred.verification_point st]) =
  let c = src.cred in let f = src.signer in let s = step st cap in let l = local st cap in
  let pc,q = issue c.verification_point st fuel available cap in
  generates st cap c.identity c.scalar;
  local_entry src l;
  (match (entry c.verification_point st).observation with | Some _ | None -> ());
  assert (W.entry_active st);
  (if cap >= 58 then (SZ.size_v_inj l.written; assert (s.action == H.Local BL.LocalProcessed [l]))
   else assert (s.action == H.Local BL.LocalTransportFailed [l]));
  assert (Clock.advance (Clock.Tick fuel) s == Some pc);
  assert (Ledger.quantum c f s == [entry c.verification_point st]);
  introduce exists (a:H.step). H.valid c.identity c.scalar a /\ a.before == st /\ a.after == q.local' /\
    J.signing_attempts (J.quantum c f a) == q.attempts /\ Mil.milestones c f a == q.milestones /\
    (q.outcome == N.Running ==> H.continuing a.action /\ H.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
    with s and ()

private let replay_ready (st:CS.connection_state{enabled st /\ Atlas.KeySchedule.ServerFlightReplay.at_phase 4 st /\
    not (BL.certificate_guard_failed st)})
  : Lemma (Atlas.KeySchedule.ActiveFinishedWrite.enabled st
    (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret) =
  handshake_writer st;
  assert (Atlas.KeySchedule.ServerFlightReplay.phase_gate 4 st)

#push-options "--z3rlimit 60"
let actual (src:Auth.source) (s:H.step{H.valid src.cred.identity src.cred.scalar s /\ enabled s.before /\
    s.before.cs_model.model_config == src.cfg /\ Atlas.KeySchedule.ServerFlightReplay.at_phase 4 s.before /\
    not (BL.certificate_guard_failed s.before)})
  (fuel:pos) (available cap:nat)
  : Lemma (requires (match s.action with | H.Local _ [l] ->
      SZ.v l.written == min cap (SZ.v l.response.network_out_len) | _ -> True))
    (ensures (let pc,q = issue src.cred.verification_point s.before fuel available cap in
      s.after == q.local' /\ Clock.advance (Clock.Tick fuel) s == Some pc /\
      Mil.milestones src.cred src.signer s == q.milestones /\ H.step_draws s.action == [] /\
      Ledger.quantum src.cred src.signer s == [entry src.cred.verification_point s.before] /\
      (match s.action with | H.Local _ [l] -> q.emitted == Common.ProtocolImplementation.output_prefix l.network l.written
      | _ -> False))) =
  let st = s.before in let c = src.cred in let f = src.signer in
  let t = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let generated = step st cap in
  handshake_writer st;
  action src st fuel available cap;
  generates st cap c.identity c.scalar;
  let g = local st cap in
  assert (generated.before == st /\ generated.action == H.Local (BL.write_status g.response g.written) [g]);
  assert (SZ.v g.written == min cap (SZ.v g.response.network_out_len));
  replay_ready st;
  Atlas.KeySchedule.ActiveFinishedWrite.native c f generated t fuel available cap;
  Atlas.KeySchedule.ActiveFinishedWrite.native c f s t fuel available cap;
  match s.action with | H.Local _ [l] ->
    assert (Common.ProtocolImplementation.output_prefix g.network g.written == B.take (min cap 58) (wire st));
    Atlas.KeySchedule.ServerFlightReplay.next_kind 4 c.identity l;
    assert (l.before == st /\ l.kind == ST.LocalSendServerFinished);
    local_entry src l;
    (match (entry c.verification_point st).observation with | Some _ | None -> ())
  | _ -> false_elim ()
#pop-options
