module Atlas.KeySchedule.ActiveHybridStep

module F = Atlas.KeySchedule.ActiveHybridFlight
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module CL = TLS13.ConnectionLog
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Q = TLS13.Impl.ConnectionState.Queries
module H = TLS13.Impl.Server.HandshakeTrace
module Sig = TLS13.Impl.Server.SignaturePreservation
module CSL = TLS13.ConnectionState.Lemmas
module Gen = Atlas.KeySchedule.ActiveSignGeneration
module M = TLS13.Messages
module Wire = TLS13.Wire.Spec
module Send = TLS13.Impl.Server.Send
module SZ = FStar.SizeT
module Seq = FStar.Seq

let enabled (st:CS.connection_state) (id:B.bytes) =
  F.enabled st /\ ST.server_end_to_end_invariant st /\
  TLS13.Impl.Server.CanonicalProtocol.server_supported_profile_selection st id /\
  (match st.cs_model.model_config.config_server with | Some cfg -> cfg.server_credential_identity == id | None -> False)

private let sends (d:CS.connection_state{ST.server_end_to_end_invariant d /\ Q.hybrid_server_hello_send_ready d})
  (rnd:B.bytes_of_len 32{rnd <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst}) (share:B.bytes_of_len 1120)
  (sel:CS.server_handshake_selection{d.cs_model.model_handshake.hs_server_selection == Some sel /\
    sel.server_random == rnd /\ CS.server_selects_hybrid sel /\ Some? sel.server_hybrid_private /\
    sel.server_hybrid_share == share /\ sel.server_selected_cipher_suite == CM.server_selected_suite d})
  : Lemma (let sh = Send.hybrid_server_hello_witness d rnd share in
    let raw = CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello sh)) in
    let t = CM.sent_server_hello_state d sh raw in
    ST.server_end_to_end_invariant t /\ t.cs_model.model_config == d.cs_model.model_config /\
    Sig.same d t /\ t.cs_model.model_handshake.hs_server_selection == Some sel /\ B.length raw <= 1215) =
  let sh = Send.hybrid_server_hello_witness d rnd share in let hs = M.ServerHello sh in
  let msg = M.TlsHandshake hs in let raw = CS.serialized_cleartext_tls_message msg in
  let t = CM.sent_server_hello_state d sh raw in
  CM.lemma_server_selected_suite_supported d;
  TLS13.Impl.Serializer.Handshake.lemma_poc_canonical_sh_hybrid rnd share (CM.stored_client_hello_session_id d) (CM.server_selected_suite d);
  Wire.lemma_serialize_tls_message_handshake hs;
  Wire.lemma_parse_record_serialize_record TLS13.Types.Handshake (Wire.serialize_handshake hs);
  let ev = CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=msg} in
  Atlas.KeySchedule.ActiveServerSelection.cleartext d.cs_model sh;
  assert (CS.legal_event d.cs_model ev);
  CM.lemma_sent_server_hello_state_evolves d sh raw;
  let delta = {CS.delta_event=ev;delta_raw_sent=raw;delta_raw_received=B.empty} in
  CSL.lemma_step_model_preserves_config d.cs_model ev t.cs_model;
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint d delta t;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent d delta t;
  CSL.lemma_connection_state_protected_raw_segmented_replay t;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent d delta t;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent d delta t

private let consistent_share (sel:CS.server_handshake_selection) (seed:B.bytes_of_len 64)
  (peer:B.bytes_of_len 1216) (share:B.bytes_of_len 1120)
  : Lemma (requires sel.server_key_share_private == None /\ sel.server_p256_private == None /\
      sel.server_hybrid_private == Some seed /\ sel.server_hybrid_share == share /\
      CS.client_hello_hybrid_key_share sel.server_selected_client_hello == Some peer /\
      KX.kex_server_share C.KexX25519MLKEM768 seed peer == Some share)
    (ensures CS.server_selection_key_share_consistent sel) = ()

private let derive_legal (st:CS.connection_state) (sel:CS.server_handshake_selection)
  (seed:B.bytes_of_len 64) (peer:B.bytes_of_len 1216) (ss:C.kex_shared_secret_any)
  : Lemma (requires CM.can_select_server_parameters st sel /\ sel.server_key_share_private == None /\
      CS.server_selects_hybrid sel /\ sel.server_hybrid_private == Some seed /\
      CS.client_hello_hybrid_key_share sel.server_selected_client_hello == Some peer /\
      KX.kex_server_shared C.KexX25519MLKEM768 seed peer == Some ss)
    (ensures CS.legal_event (CM.selected_server_parameters_state st sel).cs_model
      (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret ss))) = ()

let evolves (st:CS.connection_state) (id:B.bytes{enabled st id}) (p:F.material) (cap:nat)
  : Lemma (let result,t,raw = F.flight st p cap in
    ST.server_end_to_end_invariant t /\ t.cs_model.model_config == st.cs_model.model_config /\ Sig.same st t /\
    BH.selection_payload_transition st t p /\ B.length raw <= 1215 /\
    ((result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) ==>
      (match t.cs_model.model_handshake.hs_server_selection with
      | Some sel -> sel.server_selected_group == TLS13.Types.X25519mlkem768 | None -> False))) =
  let Some ch = st.cs_model.model_handshake.hs_client_hello in
  let Some peer = CS.client_hello_hybrid_key_share ch in let seed = CL.raw_slice p 64 128 in
  let rnd = CL.raw_slice p 0 32 in let g = C.KexX25519MLKEM768 in
  F.correct st p cap;
  match KX.kex_server_shared g seed peer with
  | None -> ()
  | Some ss ->
    let Some share = KX.kex_server_share g seed peer in
    let sel = BH.hybrid_selection_of st rnd seed share in
    let s = CM.selected_server_parameters_state st sel in let d = CM.derived_shared_secret_state s ss in
    CM.lemma_cipher_suite_offered_b (TLS13.Wire.Semantics.clientHello_cipher_suites ch) TLS13.Types.TLS_CHACHA20_POLY1305_SHA256;
    consistent_share sel seed peer share;
    assert (CS.server_selection_acceptable (Some?.v st.cs_model.model_config.config_server) sel);
    CM.lemma_selected_server_parameters_state_evolves st sel;
    Gen.invariant st s (CS.LocalSelectServerParameters sel);
    derive_legal st sel seed peer ss;
    CM.lemma_derived_shared_secret_state_evolves s ss;
    Gen.invariant s d (CS.LocalDeriveSharedSecret ss);
    if None? st.cs_model.model_handshake.hs_server_hello &&
      B.length st.cs_model.model_handshake.hs_transcript + 1210 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len
    then sends d rnd share sel

private let fits (n:nat{n <= 1215}) : Lemma (SZ.fits n) = assert (SZ.v 1215sz == 1215)

let step (st:CS.connection_state) (id:B.bytes{enabled st id}) (sk:B.bytes) (p:F.material) (cap:nat)
  : GTot (a:H.step{let result,t,raw = F.flight st p cap in
    a.before == st /\ a.after == t /\ H.valid id sk a /\ ST.server_end_to_end_invariant t /\
    (match a.action with | H.Flight r sample out -> r == result /\ sample == p /\ out.network == raw /\
      SZ.v out.requested == B.length raw /\ SZ.v out.written == min cap (B.length raw) | _ -> False)}) =
  F.correct st p cap; evolves st id p cap;
  let result,t,raw = F.flight st p cap in let n = B.length raw in
  fits n; fits (min cap n);
  let out = {BH.network=raw;requested=SZ.uint_to_t n;written=SZ.uint_to_t (min cap n)} in
  Seq.lemma_eq_intro (Seq.slice raw 0 n) raw;
  Seq.lemma_eq_elim (Seq.slice raw 0 n) raw;
  assert (BH.hybrid_flight_correct st t p result);
  (match result with
   | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady ->
     let Some ch = st.cs_model.model_handshake.hs_client_hello in
     let Some peer = CS.client_hello_hybrid_key_share ch in
     (match KX.kex_server_shared C.KexX25519MLKEM768 (CL.raw_slice p 64 128) peer with | Some _ | None -> assert (n == 0))
   | BH.ServerFlightOk | BH.ServerFlightTransportFailed -> ());
  assert (BH.flight_output_correct st t result out);
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  assert (BH.server_hello_produced st t p result);
  {H.before=st;after=t;action=H.Flight result p out}

module A = Atlas.KeySchedule.ActiveAuthBranches
module Source = Atlas.KeySchedule.ActiveSigningSource
module J = Atlas.KeySchedule.ActiveServerJournal
module MS = Atlas.KeySchedule.ActiveServerMilestone
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module P = Atlas.KeySchedule.ActiveTraceProjection

let action (src:A.source) (st:CS.connection_state{enabled st src.cred.identity /\ st.cs_model.model_config == src.cfg})
  (p:F.material) (fuel:pos) (available cap:nat)
  : Lemma (let pc,q = F.quantum st p fuel available cap in
    Source.acts src st q /\ ST.server_end_to_end_invariant q.local' /\ q.local'.cs_model.model_config == src.cfg /\
    q.local'.cs_wire_log.raw_received == st.cs_wire_log.raw_received) =
  let a = step st src.cred.identity src.cred.scalar p cap in
  let H.Flight r _ out = a.action in
  F.tick src.cred.identity src.cred.scalar a p r out fuel available cap;
  F.correct st p cap; evolves st src.cred.identity p cap;
  let pc,q = F.quantum st p fuel available cap in
  (match r with | BH.ServerFlightOk | BH.ServerFlightTransportFailed | BH.ServerFlightSendNotReady | BH.ServerFlightDeriveFailed -> ());
  introduce exists (s:H.step). H.valid src.cred.identity src.cred.scalar s /\ s.before == st /\ s.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer s) == q.attempts /\ MS.milestones src.cred src.signer s == q.milestones /\
    (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action /\ s.after.cs_model.model_config == src.cfg)
    with a and ()

let buffered (src:A.source) (fuel:pos) (x:E.local{x.pc == E.Server (K.Tick fuel) /\ E.synchronized x /\
    enabled x.conn src.cred.identity /\ x.conn.cs_model.model_config == src.cfg})
  (p:F.material) (available cap:nat)
  : GTot (q:N.quantum E.local N.Server available cap{let pc,base = F.quantum x.conn p fuel available cap in
    P.quantum E.project q == base /\ q.local'.pc == E.Server pc /\ E.synchronized q.local' /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.outcome == E.status q.local'.pc /\
    Source.acts src x.conn base /\ ST.server_end_to_end_invariant q.local'.conn /\ q.local'.conn.cs_model.model_config == src.cfg}) =
  action src x.conn p fuel available cap;
  E.retain_server x (F.quantum x.conn p fuel available cap)
