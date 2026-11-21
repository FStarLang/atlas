module Atlas.KeySchedule.ActiveServerHelloWrite

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module Send = TLS13.Impl.Server.Send
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module ST = TLS13.Impl.Server.Types
module H = TLS13.Impl.Server.HandshakeTrace
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module CPI = Common.ProtocolImplementation
module Seq = FStar.Seq
module SZ = FStar.SizeT
module CR = TLS13.Impl.ConnectionState.Repr
module Q = TLS13.Impl.ConnectionState.Queries
module Sem = TLS13.Wire.Semantics
module T = TLS13.Types
module RT = TLS13.Crypto.RandomTrace
module Refresh = Atlas.KeySchedule.ServerHelloSampling

let selection (st:CS.connection_state) (payload:B.bytes_of_len 128) : GTot (option CS.server_handshake_selection) =
  match st.cs_model.model_handshake.hs_client_hello,st.cs_model.model_config.config_server with
  | Some ch,Some cfg ->
    let seed = CL.raw_slice payload 32 64 in
    Some {CS.server_selected_client_hello=ch; server_selected_cipher_suite=CM.server_selected_suite st;
      server_selected_group=CM.named_group_of_kex_group (CM.client_hello_kex_group_for ch);
      server_selected_signature_scheme=C.credential_signature_scheme cfg.CS.server_credential_identity;
      server_random=CL.raw_slice payload 0 32; server_key_share_private=Some seed;
      server_key_share_public=C.x25519_public_from_private seed; server_p256_private=Some seed;
      server_p256_public=C.p256_public_from_private seed; server_hybrid_private=None;
      server_hybrid_share=CS.server_hybrid_absent; server_selected_credential=cfg.CS.server_credential_identity}
  | _ -> None

let produce (before:CS.connection_state) (payload:B.bytes_of_len 128)
  : GTot (option (CS.connection_state & B.bytes)) =
  match selection before payload with
  | None -> None
  | Some sel ->
    let ch = sel.server_selected_client_hello in
    let group = CM.client_hello_kex_group_for ch in
    let seed = CL.raw_slice payload 32 64 in
    match CS.client_hello_kex ch group with
    | None -> None
    | Some peer -> match C.kex_shared group seed peer with
      | None -> None
      | Some shared ->
        let derived = CM.derived_shared_secret_state (CM.selected_server_parameters_state before sel) shared in
        let sh = Send.mk_server_hello_witness (CM.stored_client_hello_named_group derived)
          (CL.raw_slice payload 0 32) (C.kex_public_from_private (CM.stored_client_hello_kex_group derived) seed)
          (CM.stored_client_hello_session_id derived) (CM.server_selected_suite derived) in
        let wire = CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello sh)) in
        Some (CM.sent_server_hello_state derived sh wire,wire)

private let exact (before after:CS.connection_state) (payload:B.bytes_of_len 128)
  : Lemma (requires BH.classical_server_hello_produced before after payload)
    (ensures (match produce before payload with
      | Some (st,wire) -> st == after /\ after.cs_wire_log.raw_sent == B.append before.cs_wire_log.raw_sent wire
      | None -> False)) =
  eliminate exists (selected derived:CS.connection_state) (r:ST.server_response).
    BH.selection_from_payload_correct before selected payload /\ r.status == ST.StepOk /\
    BH.derive_shared_secret_from_payload_correct selected derived r payload /\ BH.server_hello_from_payload_correct derived after payload
  with (
    Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
    Seq.lemma_eq_elim (B.append selected.cs_wire_log.raw_sent B.empty) selected.cs_wire_log.raw_sent;
    match selection before payload with
    | None -> false_elim ()
    | Some sel ->
      assert (selected == CM.selected_server_parameters_state before sel);
      let ch = sel.server_selected_client_hello in
      let g = CM.client_hello_kex_group_for ch in
      match CS.client_hello_kex ch g with
      | None -> false_elim ()
      | Some peer -> (match C.kex_shared g (CL.raw_slice payload 32 64) peer with
        | None -> false_elim ()
        | Some shared -> assert (derived == CM.derived_shared_secret_state selected shared)))

let quantum (before:CS.connection_state) (payload:B.bytes_of_len 128) (fuel:pos) (available cap:nat)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Server available cap)) =
  match produce before payload with
  | None -> None
  | Some (after,wire) ->
    let sent = min cap (B.length wire) in
    let pc = if sent = B.length wire then K.boundary (fuel-1) after else K.Stop W.HandshakeTransportFailed in
    Some (pc,{N.local'=after; consumed=0; emitted=Seq.slice wire 0 sent; outcome=K.public_status pc;
      draws=[(128,true)]; attempts=[]; milestones=[]})

let native (identity secret:B.bytes) (s:H.step{H.valid identity secret s}) (payload:B.bytes_of_len 128)
  (status:BH.server_flight_result) (out:BH.flight_output) (fuel:pos) (available cap:nat)
  : Lemma (requires s.action == H.Flight status payload out /\
      not (CR.client_hello_offers_hybrid s.before.cs_model.model_handshake.hs_client_hello) /\
      (BH.classical_flight_ready s.before payload \/ status == BH.ServerFlightOk \/ status == BH.ServerFlightTransportFailed) /\
      SZ.v out.written == min cap (SZ.v out.requested))
    (ensures (match quantum s.before payload fuel available cap with
      | Some (pc,q) -> K.advance (K.Tick fuel) s == Some pc /\ q.local' == s.after /\
        q.emitted == CPI.output_prefix out.network out.written /\ q.consumed == 0 /\
        q.draws == [(128,true)] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == K.public_status pc
      | None -> False)) =
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  exact s.before s.after payload;
  match produce s.before payload with
  | None -> false_elim ()
  | Some (_,wire) ->
    let raw = s.before.cs_wire_log.raw_sent in
    let requested = CPI.output_prefix out.network out.requested in
    Seq.lemma_eq_elim s.after.cs_wire_log.raw_sent (B.append raw requested);
    FStar.Seq.Properties.lemma_append_inj raw wire raw requested;
    Seq.lemma_eq_elim (Seq.slice wire 0 (SZ.v out.written)) (CPI.output_prefix out.network out.written)

let rejected_share (identity secret:B.bytes) (s:H.step{H.valid identity secret s}) (payload:B.bytes_of_len 128)
  (status:BH.server_flight_result) (out:BH.flight_output) (fuel:pos)
  : Lemma (requires s.action == H.Flight status payload out /\ produce s.before payload == None /\
      not (CR.client_hello_offers_hybrid s.before.cs_model.model_handshake.hs_client_hello))
    (ensures status <> BH.ServerFlightOk /\ status <> BH.ServerFlightTransportFailed /\
      SZ.v out.requested == 0 /\ SZ.v out.written == 0 /\ K.advance (K.Tick fuel) s == Some (K.Stop W.HandshakeStepFailed)) =
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  if status = BH.ServerFlightOk || status = BH.ServerFlightTransportFailed then exact s.before s.after payload

private let rec offered (xs:list T.signature_scheme) (scheme:T.signature_scheme)
  : Tot (b:bool{b <==> CS.signature_scheme_offered xs scheme}) (decreases xs) =
  match xs with | [] -> false | hd::tl -> hd = scheme || offered tl scheme

let ready (st:CS.connection_state) : GTot (b:bool{b <==> Q.server_parameters_ready st}) =
  let m = st.cs_model in
  let h = m.model_handshake in
  m.model_config.config_role = CS.ServerEndpoint && m.model_control = CS.ControlHandshaking CS.HsClientHelloReceived &&
  None? h.hs_server_selection && None? h.hs_keys.ks_shared_secret &&
  (match h.hs_client_hello,m.model_config.config_server with
   | Some ch,Some cfg ->
     let suites = Sem.clientHello_cipher_suites ch in
     CM.lemma_cipher_suite_offered_b suites T.TLS_CHACHA20_POLY1305_SHA256;
     CM.lemma_cipher_suite_offered_b suites T.TLS_AES_128_GCM_SHA256;
     (CM.cipher_suite_offered_b suites T.TLS_CHACHA20_POLY1305_SHA256 ||
      CM.cipher_suite_offered_b suites T.TLS_AES_128_GCM_SHA256) &&
     (match Sem.clientHello_sig_algs ch with
      | Some xs -> offered xs (C.credential_signature_scheme cfg.CS.server_credential_identity)
      | None -> false)
   | _ -> false)

let stopped (reason:H.refresh_stop) : K.cursor =
  K.Stop (match reason with | H.RefreshRandomFailed -> W.HandshakeRandomFailed
    | H.RefreshSelectionNotReady -> W.HandshakeSelectionNotReady | H.RefreshSentinelCollision -> W.HandshakeSentinelCollision)

let refresh (before:CS.connection_state) (draw:option (B.bytes_of_len 128)) (fuel:pos) (available cap:nat)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Server available cap)) =
  match Refresh.decide (ready before) draw with
  | Some reason -> Some (stopped reason,{N.local'=before; consumed=0; emitted=B.empty; outcome=N.Failure;
      draws=[(128,Some? draw)]; attempts=[]; milestones=[]})
  | None -> quantum before (Some?.v draw) fuel available cap

let refresh_native (identity secret:B.bytes) (s:H.step{H.valid identity secret s}) (fuel:pos) (available cap:nat)
  : Lemma (requires (match s.action with
       | H.StoppedRefresh _ _ -> True
       | H.Flight status material out ->
         not (CR.client_hello_offers_hybrid s.before.cs_model.model_handshake.hs_client_hello) /\
         (BH.classical_flight_ready s.before material \/ status == BH.ServerFlightOk \/ status == BH.ServerFlightTransportFailed) /\
         SZ.v out.written == min cap (SZ.v out.requested)
       | _ -> False))
    (ensures (match H.step_draws s.action with
       | [e] -> e.RT.width == 128 /\ (if e.width = 128 then
         (match refresh s.before e.value fuel available cap with
          | Some (pc,q) -> K.advance (K.Tick fuel) s == Some pc /\ q.local' == s.after /\ q.consumed == 0 /\
            q.outcome == K.public_status pc /\ q.draws == [(128,Some? e.value)] /\ q.milestones == [] /\ q.attempts == [] /\
            (match s.action with | H.Flight _ _ out -> q.emitted == CPI.output_prefix out.network out.written
             | H.StoppedRefresh _ _ -> q.emitted == B.empty | _ -> False)
          | None -> False) else False)
       | _ -> False)) =
  let _ = Refresh.actual identity secret s (ready s.before) in
  match s.action with
  | H.StoppedRefresh reason e -> (match reason with | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision -> ())
  | H.Flight status material out -> native identity secret s material status out fuel available cap
  | _ -> false_elim ()
