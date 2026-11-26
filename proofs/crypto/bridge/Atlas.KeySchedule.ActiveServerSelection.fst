module Atlas.KeySchedule.ActiveServerSelection

module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module Q = TLS13.Impl.ConnectionState.Queries
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module Sem = TLS13.Wire.Semantics
module C = TLS13.Crypto.Spec
module T = TLS13.Types
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module G = Atlas.KeySchedule.ActiveSignGeneration
module CR = TLS13.Impl.ConnectionState.Repr
module Seq = FStar.Seq
module Send = TLS13.Impl.Server.Send
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module CSL = TLS13.ConnectionState.Lemmas
module SZ = FStar.SizeT
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module A = Atlas.KeySchedule.ActiveAuthBranches
module Source = Atlas.KeySchedule.ActiveSigningSource
module J = Atlas.KeySchedule.ActiveServerJournal
module MS = Atlas.KeySchedule.ActiveServerMilestone
module RT = TLS13.Crypto.RandomTrace

let enabled (st:CS.connection_state) (id:B.bytes) =
  ST.server_end_to_end_invariant st /\ Q.server_parameters_ready st /\
  TLS13.Impl.Server.CanonicalProtocol.server_supported_profile_selection st id /\
  (match st.cs_model.model_config.config_server with | Some cfg -> cfg.server_credential_identity == id | None -> False) /\
  ~(BH.uses_hybrid_flight st)

let select (st:CS.connection_state) (id:B.bytes{enabled st id}) (material:B.bytes_of_len 128)
  : GTot (sel:CS.server_handshake_selection{SH.selection st material == Some sel /\ CM.can_select_server_parameters st sel}) =
  let Some ch = st.cs_model.model_handshake.hs_client_hello in
  let Some cfg = st.cs_model.model_config.config_server in
  let Some sel = SH.selection st material in
  CM.lemma_cipher_suite_offered_b (Sem.clientHello_cipher_suites ch) T.TLS_CHACHA20_POLY1305_SHA256;
  (match CM.client_hello_kex_group_for ch with | C.KexX25519 | C.KexP256 ->
    assert (CS.named_group_offered cfg.server_supported_groups sel.server_selected_group));
  assert (CS.server_selection_key_share_consistent sel);
  assert (CS.server_selection_acceptable cfg sel);
  sel

let selected (st:CS.connection_state) (id:B.bytes{enabled st id}) (material:B.bytes_of_len 128) =
  CM.selected_server_parameters_state st (select st id material)

let selects (st:CS.connection_state) (id:B.bytes{enabled st id}) (material:B.bytes_of_len 128)
  : Lemma (let s = selected st id material in ST.server_end_to_end_invariant s /\
    s.cs_wire_log == st.cs_wire_log /\ s.cs_model.model_config == st.cs_model.model_config /\
    BH.selection_from_payload_correct st s material /\ BH.selected_material_from_payload s material) =
  let sel = select st id material in
  CM.lemma_selected_server_parameters_state_evolves st sel;
  Seq.append_empty_r st.cs_wire_log.raw_sent;
  Seq.append_empty_r st.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append st.cs_wire_log.raw_sent B.empty) st.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append st.cs_wire_log.raw_received B.empty) st.cs_wire_log.raw_received;
  G.invariant st (selected st id material) (CS.LocalSelectServerParameters sel)

let failed_step (st:CS.connection_state) (id:B.bytes{enabled st id}) (material:B.bytes_of_len 128) : GTot H.step =
  let s = selected st id material in
  {before=st;after=CM.local_fail_state s CM.tls_unexpected_message_error;
    action=H.Flight BH.ServerFlightDeriveFailed material {BH.network=B.empty;requested=0sz;written=0sz}}

let rejected (st:CS.connection_state) (id:B.bytes{enabled st id}) (sk:B.bytes)
  (material:B.bytes_of_len 128{SH.derive st material == None /\
    CL.raw_slice material 0 32 <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst})
  : Lemma (let a = failed_step st id material in H.valid id sk a /\ ST.server_end_to_end_invariant a.after /\
      a.after.cs_model.model_config == st.cs_model.model_config /\ a.after.cs_wire_log == st.cs_wire_log) =
  let sel = select st id material in let s = selected st id material in let a = failed_step st id material in
  selects st id material;
  SH.derivable st material;
  assert (~(TLS13.Impl.ConnectionState.LocalHandshake.server_dh_derivable s (CL.raw_slice material 32 64)));
  CM.lemma_local_fail_state_evolves s CM.tls_unexpected_message_error;
  G.invariant s a.after (CS.LocalFail CM.tls_unexpected_message_error);
  Seq.append_empty_r s.cs_wire_log.raw_sent; Seq.append_empty_r s.cs_wire_log.raw_received;
  introduce exists t. BH.selection_from_payload_correct st t material /\
    ~(TLS13.Impl.ConnectionState.LocalHandshake.server_dh_derivable t (CL.raw_slice material 32 64)) /\
    a.after == CM.local_fail_state t CM.tls_unexpected_message_error with s and ();
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  assert (~(BH.classical_flight_ready st material));
  assert (~(BH.classical_send_possible st material));
  assert (BH.server_hello_produced st a.after material BH.ServerFlightDeriveFailed);
  assert (BH.selection_payload_transition st a.after material);
  assert (BH.flight_output_correct st a.after BH.ServerFlightDeriveFailed {BH.network=B.empty;requested=0sz;written=0sz})

let derives (st:CS.connection_state) (id:B.bytes{enabled st id})
  (material:B.bytes_of_len 128{Some? (SH.derive st material)})
  : Lemma (let s = selected st id material in let d = Some?.v (SH.derive st material) in
    ST.server_end_to_end_invariant d /\ d.cs_wire_log == st.cs_wire_log /\
    d.cs_model.model_config == st.cs_model.model_config /\
    TLS13.Impl.Server.SignaturePreservation.same st d /\
    d.cs_model.model_handshake.hs_server_selection == Some (select st id material) /\
    BH.derive_shared_secret_from_payload_correct s d {ST.status=ST.StepOk;network_out_len=0sz;app_out_len=0sz} material /\
    (Q.server_hello_send_ready d <==> SH.send_room st)) =
  let sel = select st id material in let s = selected st id material in
  let g = CM.client_hello_kex_group_for sel.server_selected_client_hello in
  let seed = CL.raw_slice material 32 64 in
  let Some peer = CS.client_hello_kex sel.server_selected_client_hello g in
  let Some shared = C.kex_shared g seed peer in
  let d = CM.derived_shared_secret_state s shared in
  selects st id material;
  (match g with | C.KexX25519 | C.KexP256 ->
    assert (CS.server_selected_kex_group sel == g /\ CS.server_kex_private sel g == Some seed));
  assert (CS.legal_local_event s.cs_model (CS.LocalDeriveSharedSecret shared));
  CM.lemma_derived_shared_secret_state_evolves s shared;
  G.invariant s d (CS.LocalDeriveSharedSecret shared);
  Seq.lemma_eq_elim (B.append s.cs_wire_log.raw_sent B.empty) s.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append s.cs_wire_log.raw_received B.empty) s.cs_wire_log.raw_received;
  introduce exists v. d == CM.derived_shared_secret_state s v /\
    (match s.cs_model.model_handshake.hs_client_hello with | Some ch ->
      let group = CM.client_hello_kex_group_for ch in (match CS.client_hello_kex ch group with
      | Some pk -> C.kex_shared group seed pk == Some v | None -> False) | None -> False)
    with shared and ()

let gated (st:CS.connection_state) (id:B.bytes{enabled st id}) (sk:B.bytes)
  (material:B.bytes_of_len 128{Some? (SH.derive st material) /\ ~(SH.send_room st) /\
    CL.raw_slice material 0 32 <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst})
  : GTot (a:H.step{a.before == st /\ a.after == Some?.v (SH.derive st material) /\
    a.action == H.Flight BH.ServerFlightSendNotReady material {BH.network=B.empty;requested=0sz;written=0sz} /\
    H.valid id sk a /\ ST.server_end_to_end_invariant a.after /\
    a.after.cs_wire_log == st.cs_wire_log /\ a.after.cs_model.model_config == st.cs_model.model_config}) =
  let s = selected st id material in let d = Some?.v (SH.derive st material) in
  let ok = {ST.status=ST.StepOk;network_out_len=0sz;app_out_len=0sz} in
  selects st id material; derives st id material;
  Seq.append_empty_r st.cs_wire_log.raw_sent;
  introduce exists t r. BH.selection_from_payload_correct st t material /\ r.ST.status == ST.StepOk /\
    BH.derive_shared_secret_from_payload_correct t d r material /\ ~(Q.server_hello_send_ready d)
    with s ok and ();
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  assert (BH.classical_flight_stopped st d material BH.ServerFlightSendNotReady);
  assert (~(BH.classical_send_possible st material));
  assert (~(BH.classical_flight_ready st material));
  assert (BH.server_hello_produced st d material BH.ServerFlightSendNotReady);
  assert (BH.selection_payload_transition st d material);
  assert (BH.flight_output_correct st d BH.ServerFlightSendNotReady {BH.network=B.empty;requested=0sz;written=0sz});
  {H.before=st;after=d;action=H.Flight BH.ServerFlightSendNotReady material {BH.network=B.empty;requested=0sz;written=0sz}}

let ready (st:CS.connection_state) (material:B.bytes_of_len 128) =
  Some? (SH.derive st material) /\ SH.send_room st /\
  CL.raw_slice material 0 32 <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst

let cleartext (model:CS.connection_model) (sh:TLS13.Wire.Generated.ServerHello.serverHello)
  : Lemma (let msg = M.TlsHandshake (M.ServerHello sh) in
    let ev = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=msg} in
    let raw = CS.serialized_cleartext_tls_message msg in
    CS.event_raw_delta_legal model ev raw B.empty /\
    TLS13.Spec.StateMachine.Canonical.sent_event_nonempty_seal_projection model ev raw) =
  let msg = M.TlsHandshake (M.ServerHello sh) in
  assert (CS.network_message_is_cleartext CL.Sent msg);
  assert (CS.cleartext_tls_message_raw msg (CS.serialized_cleartext_tls_message msg))

private let hello_legal (m:CS.connection_model) (sel:CS.server_handshake_selection)
  (sh:TLS13.Wire.Generated.ServerHello.serverHello)
  : Lemma (requires m.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    m.model_config.config_role == CS.ServerEndpoint /\ Some? m.model_handshake.hs_keys.ks_shared_secret /\
    m.model_handshake.hs_server_selection == Some sel /\ CS.server_hello_matches_selection sel sh)
    (ensures CS.legal_event m (CS.ConnNetworkEvent {CL.message_direction=CL.Sent;
      message_value=M.TlsHandshake (M.ServerHello sh)})) =
  assert (CS.legal_handshake_message m CL.Sent (M.ServerHello sh));
  assert (CS.legal_tls_message m CL.Sent (M.TlsHandshake (M.ServerHello sh)))

let sends (st:CS.connection_state) (id:B.bytes{enabled st id}) (material:B.bytes_of_len 128{ready st material})
  : Lemma (match SH.produce st material with
    | None -> False
    | Some (t,raw) -> ST.server_end_to_end_invariant t /\ t.cs_model.model_config == st.cs_model.model_config /\
      t.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\
      t.cs_wire_log.raw_sent == B.append st.cs_wire_log.raw_sent raw /\ 0 < B.length raw /\ B.length raw <= 160 /\
      BH.classical_server_hello_produced st t material /\ BH.selected_material_from_payload t material /\
      TLS13.Impl.Server.SignaturePreservation.same st t) =
  let sel = select st id material in let s = selected st id material in
  let d = Some?.v (SH.derive st material) in
  let g = CM.client_hello_kex_group_for sel.server_selected_client_hello in
  let r = CL.raw_slice material 0 32 in let seed = CL.raw_slice material 32 64 in
  let Some peer = CS.client_hello_kex sel.server_selected_client_hello g in
  let Some shared = C.kex_shared g seed peer in
  assert (d == CM.derived_shared_secret_state s shared);
  selects st id material; derives st id material;
  (match g with | C.KexX25519 | C.KexP256 ->
    assert (CS.server_selected_kex_group sel == CM.stored_client_hello_kex_group d));
  let canonical = CM.server_hello_of_selection sel in
  CM.lemma_server_hello_of_selection_matches sel;
  CM.lemma_server_hello_of_selection_bytesize sel;
  let cm = M.TlsHandshake (M.ServerHello canonical) in
  let ce = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=cm} in
  assert (B.length (W.serialize_handshake (M.ServerHello canonical)) <= 155);
  assert (d.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    d.cs_model.model_config.config_role == CS.ServerEndpoint /\
    d.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
    d.cs_model.model_handshake.hs_server_selection == Some sel);
  assert (CS.server_hello_matches_selection sel canonical);
  hello_legal d.cs_model sel canonical;
  cleartext d.cs_model canonical;
  assert (CS.event_raw_delta_legal d.cs_model ce (CS.serialized_cleartext_tls_message cm) B.empty);
  assert (CM.can_send_server_hello d canonical (CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello canonical))));
  Send.lemma_can_send_server_hello_witness_of_selection d sel r seed;
  let group = CM.stored_client_hello_named_group d in let pk = C.kex_public_from_private g seed in
  let sid = CM.stored_client_hello_session_id d in let suite = CM.server_selected_suite d in
  let sh = Send.mk_server_hello_witness group r pk sid suite in
  let hs = M.ServerHello sh in let msg = M.TlsHandshake hs in
  let raw = CS.serialized_cleartext_tls_message msg in let t = CM.sent_server_hello_state d sh raw in
  Send.lemma_mk_server_hello_witness_bytesize group r pk sid suite;
  W.lemma_serialize_tls_message_handshake hs;
  W.lemma_parse_record_serialize_record T.Handshake (W.serialize_handshake hs);
  CM.lemma_sent_server_hello_state_evolves d sh raw;
  let ev = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=msg} in
  let delta = {CS.delta_event=ev;delta_raw_sent=raw;delta_raw_received=B.empty} in
  CSL.lemma_step_model_preserves_config d.cs_model ev t.cs_model;
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint d delta t;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent d delta t;
  CSL.lemma_connection_state_protected_raw_segmented_replay t;
  cleartext d.cs_model sh;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent d delta t;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent d delta t;
  Seq.lemma_eq_elim (B.append d.cs_wire_log.raw_received B.empty) d.cs_wire_log.raw_received;
  let ok = {ST.status=ST.StepOk;network_out_len=0sz;app_out_len=0sz} in
  introduce exists a b resp. BH.selection_from_payload_correct st a material /\ resp.ST.status == ST.StepOk /\
    BH.derive_shared_secret_from_payload_correct a b resp material /\ BH.server_hello_from_payload_correct b t material
    with s d ok and ()

private let flight_size (n:nat{n <= 160}) : Lemma (SZ.fits n) =
  assert (SZ.v 160sz == 160)

let write (st:CS.connection_state) (id:B.bytes{enabled st id}) (sk:B.bytes)
  (material:B.bytes_of_len 128{ready st material}) (cap:nat)
  : GTot (a:H.step{a.before == st /\ H.valid id sk a /\ ST.server_end_to_end_invariant a.after /\
    a.after.cs_model.model_config == st.cs_model.model_config /\
    (match SH.produce st material, a.action with
    | Some (t,raw),H.Flight status payload out ->
      a.after == t /\ payload == material /\ out.network == raw /\ SZ.v out.requested == B.length raw /\
      SZ.v out.written == min cap (B.length raw) /\
      status == (if cap < B.length raw then BH.ServerFlightTransportFailed else BH.ServerFlightOk)
    | _ -> False)}) =
  sends st id material;
  let Some (t,raw) = SH.produce st material in
  let n = B.length raw in
  assert (n <= 160);
  flight_size n; flight_size (min cap n);
  let out = {BH.network=raw;requested=SZ.uint_to_t n;written=SZ.uint_to_t (min cap n)} in
  let status = if cap < n then BH.ServerFlightTransportFailed else BH.ServerFlightOk in
  Seq.lemma_eq_intro (Seq.slice raw 0 n) raw;
  Seq.lemma_eq_elim (Seq.slice raw 0 n) raw;
  assert (BH.flight_output_correct st t status out);
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  assert (BH.server_hello_produced st t material status);
  {H.before=st;after=t;action=H.Flight status material out}

let entry (st:CS.connection_state) (id:B.bytes) =
  ST.server_end_to_end_invariant st /\ st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
  (Q.server_parameters_ready st ==> enabled st id)

let step (st:CS.connection_state) (id:B.bytes{entry st id}) (sk:B.bytes) (sample:Stop.draw) (cap:nat)
  : GTot (a:H.step{a.before == st /\ H.valid id sk a /\ ST.server_end_to_end_invariant a.after /\
    a.after.cs_model.model_config == st.cs_model.model_config /\
    a.after.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\
    (match a.action with
     | H.StoppedRefresh _ e -> e.width == 128 /\ e.value == sample
     | H.Flight _ payload out -> Some payload == sample /\ SZ.v out.written == min cap (SZ.v out.requested) /\
       ~(BH.uses_hybrid_flight st)
     | _ -> False)}) =
  match Stop.reason st sample with
  | Some _ -> Stop.generates st sample 1 id sk; Stop.step st sample
  | None ->
    let Some payload = sample in
    assert (min cap 0 == 0 /\ SZ.v 0sz == 0);
    assert (enabled st id);
    match SH.derive st payload with
    | None -> rejected st id sk payload; failed_step st id payload
    | Some _ -> if SH.send_room st then (sends st id payload; write st id sk payload cap) else gated st id sk payload

let issue (src:A.source) (st:CS.connection_state{entry st src.cred.identity /\ st.cs_model.model_config == src.cfg})
  (sample:Stop.draw) (fuel:pos) (available cap:nat)
  : GTot (p:(K.cursor & N.quantum CS.connection_state N.Server available cap){SH.refresh st sample fuel available cap == Some p /\
    (let pc,q = p in Source.acts src st q /\ ST.server_end_to_end_invariant q.local' /\
      q.local'.cs_model.model_config == st.cs_model.model_config /\ q.local'.cs_wire_log.raw_received == st.cs_wire_log.raw_received /\
      q.consumed == 0 /\ q.draws == [(128,Some? sample)] /\ q.attempts == [] /\ q.milestones == [] /\
      q.outcome == K.public_status pc)}) =
  let a = step st src.cred.identity src.cred.scalar sample cap in
  (match a.action with | H.StoppedRefresh _ _ | H.Flight _ _ _ ->
    SH.refresh_native src.cred.identity src.cred.scalar a fuel available cap);
  let Some (pc,q) = SH.refresh st sample fuel available cap in
  (match a.action with
   | H.StoppedRefresh why _ -> (match why with | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision -> ())
   | H.Flight result _ out -> (match result with | BH.ServerFlightOk | BH.ServerFlightTransportFailed |
       BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> ()));
  introduce exists (s:H.step). H.valid src.cred.identity src.cred.scalar s /\ s.before == st /\ s.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer s) == q.attempts /\ MS.milestones src.cred src.signer s == q.milestones /\
    (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action /\ s.after.cs_model.model_config == src.cfg)
    with a and ();
  pc,q
