module Atlas.KeySchedule.ActiveServerFlightStep

module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module W = TLS13.Wire.Spec
module Sem = TLS13.Wire.Semantics
module S = TLS13.Impl.Server
module ST = TLS13.Impl.Server.Types
module Send = TLS13.Impl.Server.Send
module LT = TLS13.Impl.Server.LocalTrace
module H = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module CM = TLS13.Impl.ConnectionState.Model
module Bound = TLS13.Impl.ConnectionState.Bounds
module CSL = TLS13.ConnectionState.Lemmas
module Flight = Atlas.KeySchedule.ServerFlightReplay
module Write = Atlas.KeySchedule.ActiveFlightWrite
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module SZ = FStar.SizeT
module Seq = FStar.Seq

let enabled (p:Write.phase) (st:CS.connection_state) = ST.server_end_to_end_invariant st /\
  Flight.at_phase p st /\ Flight.phase_gate p st /\
  (match st.cs_model.model_config.config_server with | Some cfg -> 0 < B.length cfg.server_certificate_chain /\
    B.length cfg.server_certificate_chain <= Bound.max_server_certificate_chain_len | None -> False) /\
  (p == 3 ==> (match st.cs_model.model_handshake.hs_certificate_verify with | Some cv ->
    B.length (Sem.certificateVerify_signature_bytes cv) <= 4096 | None -> False))

let chain (#p:Write.phase) (st:CS.connection_state{enabled p st}) : Atlas.KeySchedule.ServerFlight.chain =
  (Some?.v st.cs_model.model_config.config_server).server_certificate_chain

let msg (p:Write.phase) (st:CS.connection_state{enabled p st})
  : GTot (m:M.handshake_msg{Write.message p st == Some m /\ B.length (W.serialize_handshake m) + 17 <= 16640 /\
    (match p with | 0 -> m == M.EncryptedExtensions [] /\ B.length (W.serialize_handshake m) == 6
    | 1 -> m == M.Certificate (Send.mk_cert_witness (chain #p st)) /\ B.length (W.serialize_handshake m) == 13 + B.length (chain #p st)
    | _ -> let cv = Some?.v st.cs_model.model_handshake.hs_certificate_verify in m == M.CertificateVerify cv /\
      B.length (W.serialize_handshake m) == 8 + B.length (Sem.certificateVerify_signature_bytes cv))}) =
  match p with
  | 0 -> Atlas.KeySchedule.ServerFlight.unsigned_length (chain #p st); M.EncryptedExtensions []
  | 1 -> let ch = chain #p st in Send.lemma_mk_cert_witness_bytesize ch; M.Certificate (Send.mk_cert_witness ch)
  | _ -> let cv = Some?.v st.cs_model.model_handshake.hs_certificate_verify in
    Send.lemma_serialize_handshake_certificate_verify_len cv; M.CertificateVerify cv

let event (m:M.handshake_msg) = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake m}
let wire (p:Write.phase) (st:CS.connection_state{enabled p st})
  : GTot (raw:B.bytes{let m = msg p st in B.length raw == B.length (W.serialize_handshake m) + 22 /\
    (let w = st.cs_model.model_record.record_write in Some? w.key /\ Some? w.static_iv /\ raw == Packet.encode w m) /\
    TLS13.Spec.StateMachine.Replay.raw_records_segmented raw TLS13.Types.Application_data 1 /\
    TLS13.Spec.StateMachine.Canonical.sent_event_seal_projection st.cs_model (event m) raw /\
    (match p with | 0 -> CM.can_send_encrypted_extensions st [] raw
      | 1 -> CM.can_send_certificate st (Send.mk_cert_witness (chain #p st)) raw
      | _ -> CM.can_send_certificate_verify st (Some?.v st.cs_model.model_handshake.hs_certificate_verify) raw)}) =
  let m = msg p st in
  CSL.lemma_server_handshake_write_record_has_keys st;
  match p with
  | 0 -> Packet.seal st.cs_model (M.EncryptedExtensions [])
  | 1 -> let cert = Send.mk_cert_witness (chain #p st) in
    W.lemma_certificate_representable cert;
    W.lemma_cert_chain_total_bytes_nil ();
    W.lemma_cert_chain_total_bytes_cons (chain #p st) [];
    assert (CS.certificate_msg_matches_server_config (Some?.v st.cs_model.model_config.config_server) cert);
    assert (CS.legal_handshake_message st.cs_model CL.Sent (M.Certificate cert));
    Packet.seal st.cs_model (M.Certificate cert)
  | _ -> let cv = Some?.v st.cs_model.model_handshake.hs_certificate_verify in
    W.lemma_certificateVerify_representable cv;
    assert (CS.legal_handshake_message st.cs_model CL.Sent (M.CertificateVerify cv));
    Packet.seal st.cs_model (M.CertificateVerify cv)

let after (p:Write.phase) (st:CS.connection_state{enabled p st}) =
  let raw = wire p st in
  match p with
  | 0 -> CM.sent_encrypted_extensions_state st [] raw
  | 1 -> CM.sent_certificate_state st (Send.mk_cert_witness (chain #p st)) raw
  | _ -> CM.sent_certificate_verify_state st (Some?.v st.cs_model.model_handshake.hs_certificate_verify) raw

let local (p:Write.phase) (st:CS.connection_state{enabled p st}) (cap:nat) : GTot LT.step =
  let m = msg p st in let raw = wire p st in let n = B.length raw in
  {before=st;after=after p st;kind=Flight.phase_kind p;network=raw;application=B.empty;
   entropy=[];response={ST.status=ST.StepOk;network_out_len=SZ.uint_to_t n;app_out_len=0sz};
   written=SZ.uint_to_t (min n cap)}

let step (p:Write.phase) (st:CS.connection_state{enabled p st}) (cap:nat) : GTot H.step =
  let l = local p st cap in {before=st;after=l.after;action=H.Local (BL.write_status l.response l.written) [l]}

let delta (p:Write.phase) (st:CS.connection_state{enabled p st}) =
  {CS.delta_event=event (msg p st);delta_raw_sent=wire p st;delta_raw_received=B.empty}

let evolves (p:Write.phase) (st:CS.connection_state{enabled p st}) :
  Lemma (let t = after p st in CS.legal_connection_delta st (delta p st) t /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent t) =
  let raw = wire p st in
  match p with
  | 0 -> CM.lemma_sent_encrypted_extensions_state_evolves st [] raw
  | 1 -> CM.lemma_sent_certificate_state_evolves st (Send.mk_cert_witness (chain #p st)) raw
  | _ -> CM.lemma_sent_certificate_verify_state_evolves st (Some?.v st.cs_model.model_handshake.hs_certificate_verify) raw

private let singleton_write (l:LT.step) (identity secret:B.bytes)
  : Lemma (requires LT.valid identity secret l /\ l.entropy == [] /\ l.response.status == ST.StepOk)
    (ensures BL.execution l.before l.after identity secret 1 (BL.write_status l.response l.written) [l]) =
  LT.single identity secret l;
  if SZ.eq l.written l.response.network_out_len then () else ()

let generates (p:Write.phase) (st:CS.connection_state{enabled p st}) (cap:nat) (identity secret:B.bytes)
  : Lemma (let l = local p st cap in let s = step p st cap in let raw = wire p st in
    LT.valid identity secret l /\ H.valid identity secret s /\ ST.server_end_to_end_invariant s.after /\
    s.after.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\ s.after.cs_model.model_config == st.cs_model.model_config /\
    H.step_sent B.empty s.action == B.take (min cap (B.length raw)) raw /\
    (H.write_complete s.action <==> B.length raw <= cap) /\ (H.continuing s.action <==> B.length raw <= cap)) =
  let l = local p st cap in let raw = wire p st in let ev = event (msg p st) in
  let d = delta p st in let ch = chain #p st in let k = Flight.phase_kind p in
  evolves p st;
  CSL.lemma_step_model_preserves_config st.cs_model ev l.after.cs_model;
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st d l.after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st d l.after;
  CSL.lemma_connection_state_protected_raw_segmented_replay l.after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st d l.after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st d l.after;
  assert (ST.server_end_to_end_invariant l.after);
  Seq.lemma_eq_intro (Seq.slice raw 0 (B.length raw)) raw;
  Seq.lemma_eq_intro (Seq.slice B.empty 0 0) B.empty;
  Seq.append_empty_r st.cs_wire_log.raw_received;
  (match p with
   | 0 -> introduce exists b. l.after == CM.sent_encrypted_extensions_state st [] b with raw and ()
   | 1 -> introduce exists b. l.after == CM.sent_certificate_state st (Send.mk_cert_witness ch) b with raw and ()
   | _ -> ());
  (match p with | 0 | 1 | _ ->
    assert (S.local_transition_draws st l.after identity secret k l.response []);
    assert (ST.server_local_event_input_ready_with_credentials st k B.empty ch identity);
    assert (LT.sized l);
    assert (ST.legal_local_response st l.after l.response k B.empty ev raw B.empty raw B.empty));
  introduce exists e sent recv. ST.legal_local_response st l.after l.response k B.empty e sent recv raw B.empty
    with ev raw B.empty and ();
  ST.lemma_server_local_event_end_to_end_correct_intro st l.after l.response k B.empty ev raw B.empty raw B.empty;
  introduce exists c. ST.server_local_event_input_ready_with_credentials st k B.empty c identity with ch and ();
  (match p with | 0 | 1 | _ -> assert (LT.valid identity secret l));
  LT.single identity secret l;
  (match p with | 0 | 1 | _ -> assert (H.selection_same st l.after));
  assert (st.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived);
  let status = BL.write_status l.response l.written in
  (if SZ.eq l.written l.response.network_out_len then assert (status == BL.LocalProcessed)
   else assert (status == BL.LocalTransportFailed));
  singleton_write l identity secret;
  assert (H.valid identity secret (step p st cap));
  Seq.append_empty_l (B.take (min cap (B.length raw)) raw);
  if B.length raw <= cap then SZ.size_v_inj l.written

module N = Atlas.KeySchedule.ActiveHandshake
module Clock = Atlas.KeySchedule.ActiveServerClock
module Ledger = Atlas.KeySchedule.ActiveFinishedLedger
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module Source = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module CPI = Common.ProtocolImplementation

let traffic (#p:Write.phase) (st:CS.connection_state{enabled p st}) =
  (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret

private let chain_ready (st:CS.connection_state) (cfg:CS.server_config)
  : Lemma (requires ST.server_end_to_end_invariant st /\ st.cs_model.model_config.config_server == Some cfg /\
      st.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\ ~(BL.certificate_guard_failed st))
    (ensures 0 < B.length cfg.server_certificate_chain /\ B.length cfg.server_certificate_chain <= Bound.max_server_certificate_chain_len) =
  if B.length cfg.server_certificate_chain = 0 then (
    assert (BL.certificate_guard_failed st); false_elim ())

let after_signing (src:Auth.source)
  (l:LT.step{LT.valid src.cred.identity src.cred.scalar l /\ Flight.at_phase 2 l.before /\
    ~(BL.certificate_guard_failed l.before) /\ l.response.status == ST.StepOk})
  : Lemma (Flight.phase_gate 3 l.after ==> enabled 3 l.after) =
  let c = src.cred in let f = src.signer in let t = l.before.cs_model.model_handshake.hs_transcript in
  Flight.next_kind 2 c.identity l;
  Flight.advance_phase 2 c.identity c.scalar l;
  assert (ST.server_end_to_end_invariant l.before);
  let cfg = Some?.v l.before.cs_model.model_config.config_server in
  assert (l.before.cs_model.model_config.config_server == Some cfg);
  assert (l.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent);
  chain_ready l.before cfg;
  Atlas.KeySchedule.ActiveServerSignStep.native c f l;
  match l.entropy with
  | [e] ->
    assert (e.width == 32);
    let reply = Atlas.KeySchedule.ActiveSigningCall.observed f (Atlas.KeySchedule.ActivePrefix.input_spec t) e.value in
    let Some u = Atlas.KeySchedule.ActiveServerSignStep.resume t reply in
    (match reply with | _,Some bytes ->
      let cv = Some?.v u.cv in
      assert (l.after == CM.signed_certificate_verify_state l.before cv);
      assert (l.after.cs_model.model_config == l.before.cs_model.model_config);
      assert (l.after.cs_model.model_config.config_server == Some cfg);
      assert (l.after.cs_model.model_handshake.hs_certificate_verify == Some cv);
      assert (Sem.certificateVerify_signature_bytes cv == bytes /\ B.length bytes <= 4096);
      assert (ST.server_end_to_end_invariant l.after)
    | _,None -> false_elim ())
  | _ -> false_elim ()

let handshake_writer (p:Write.phase) (st:CS.connection_state{enabled p st}) :
  Lemma (Write.enabled p st (traffic #p st)) =
  let w = st.cs_model.model_record.record_write in let t = traffic #p st in
  evolves p st;
  CSL.lemma_server_handshake_send_write_epoch_not_application st (after p st) (msg p st);
  CSL.lemma_server_handshake_write_record_has_keys st;
  CSL.lemma_connection_state_consistent_record_keys_consistent_for_config_role st;
  assert (w.epoch == TLS13.Record.Spec.Handshake);
  CSL.lemma_handshake_record_direction_material_matches_key_schedule_for_role CS.ServerEndpoint CS.TrafficWrite st.cs_model;
  CSL.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  Seq.lemma_eq_elim (Some?.v w.key) (TLS13.Keys.derive_aead_key w.alg t);
  Seq.lemma_eq_elim (Some?.v w.static_iv) (TLS13.Keys.derive_aead_iv t)

let issue (p:Write.phase) (st:CS.connection_state{enabled p st}) (fuel:pos) (available cap:nat)
  : GTot (Clock.cursor & N.quantum CS.connection_state N.Server available cap) =
  let raw = wire p st in let t = after p st in
  let pc = if cap >= B.length raw then Clock.boundary (fuel-1) t else Clock.Stop Workflow.HandshakeTransportFailed in
  pc,{local'=t; consumed=0; emitted=B.take (min cap (B.length raw)) raw; draws=[]; attempts=[];
      milestones=[]; outcome=Clock.public_status pc}

let action (src:Auth.source) (p:Write.phase) (st:CS.connection_state{enabled p st /\ st.cs_model.model_config == src.cfg})
  (fuel:pos) (available cap:nat)
  : Lemma (let pc,q = issue p st fuel available cap in let s = step p st cap in
    H.valid src.cred.identity src.cred.scalar s /\
    Write.quantum p st (traffic #p st) fuel available cap == Some (pc,q) /\
    Clock.advance (Clock.Tick fuel) s == Some pc /\ Source.acts src st q /\
    Ledger.quantum src.cred src.signer s == []) =
  let c = src.cred in let f = src.signer in let s = step p st cap in let l = local p st cap in
  let pc,q = issue p st fuel available cap in let raw = wire p st in
  generates p st cap c.identity c.scalar;
  handshake_writer p st;
  Write.native p c f s (traffic #p st) fuel available cap;
  (match p with | 0 | 1 | _ -> assert (J.receipt_of c f l == None));
  assert (J.local c f l.after l.after [] == []);
  assert (J.quantum c f s == []);
  assert (Ledger.quantum c f s == []);
  (if cap >= B.length raw then (SZ.size_v_inj l.written; assert (s.action == H.Local BL.LocalProcessed [l]))
   else assert (s.action == H.Local BL.LocalTransportFailed [l]));
  assert (Workflow.entry_active st);
  assert (Clock.advance (Clock.Tick fuel) s == Some pc);
  assert (CPI.output_prefix l.network l.written == q.emitted);
  assert (Write.quantum p st (traffic #p st) fuel available cap == Some (pc,q));
  introduce exists (a:H.step). H.valid c.identity c.scalar a /\ a.before == st /\ a.after == q.local' /\
    J.signing_attempts (J.quantum c f a) == q.attempts /\ Mil.milestones c f a == q.milestones /\
    (q.outcome == N.Running ==> H.continuing a.action /\ H.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
    with s and ()

let actual (src:Auth.source) (p:Write.phase) (s:H.step{H.valid src.cred.identity src.cred.scalar s /\
    enabled p s.before /\ s.before.cs_model.model_config == src.cfg})
  (fuel:pos) (available cap:nat)
  : Lemma (requires (match s.action with | H.Local _ [l] ->
      SZ.v l.written == min cap (SZ.v l.response.network_out_len) | _ -> True))
    (ensures (let pc,q = issue p s.before fuel available cap in s.after == q.local' /\
      Clock.advance (Clock.Tick fuel) s == Some pc /\ Mil.milestones src.cred src.signer s == [] /\
      H.step_draws s.action == [] /\ Ledger.quantum src.cred src.signer s == [] /\
      (match s.action with | H.Local _ [l] -> q.emitted == CPI.output_prefix l.network l.written | _ -> False))) =
  let c = src.cred in let f = src.signer in
  action src p s.before fuel available cap;
  handshake_writer p s.before;
  Write.native p c f s (traffic #p s.before) fuel available cap;
  match s.action with | H.Local _ [l] ->
    Flight.next_kind p c.identity l;
    (match p with | 0 | 1 | _ -> assert (J.receipt_of c f l == None))
  | _ -> false_elim ()
