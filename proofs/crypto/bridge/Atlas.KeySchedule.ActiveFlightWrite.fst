module Atlas.KeySchedule.ActiveFlightWrite

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module F = Atlas.KeySchedule.ServerFlightReplay
module Delta = Atlas.KeySchedule.ActiveServerReadQuantum
module Write = Atlas.KeySchedule.WriteReplay
module Records = Atlas.KeySchedule.Records
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module Wire = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module Sch = TLS13.Impl.Server.Schedule
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module Send = TLS13.Impl.Server.Send
module CM = TLS13.Impl.ConnectionState.Model
module CPI = Common.ProtocolImplementation
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module SZ = FStar.SizeT

type phase = p:F.phase{p = 0 \/ p = 1 \/ p = 3}

let message (p:phase) (st:CS.connection_state) : GTot (option M.handshake_msg) =
  match p with
  | 0 -> Some (M.EncryptedExtensions [])
  | 1 -> (match st.cs_model.model_config.config_server with
    | Some cfg -> Some (M.Certificate (Send.mk_cert_witness cfg.CS.server_certificate_chain))
    | None -> None)
  | _ -> (match st.cs_model.model_handshake.hs_certificate_verify with
    | Some cv -> Some (M.CertificateVerify cv) | None -> None)

let change (before:CS.connection_state) (traffic:C.secret) (msg:M.handshake_msg) : GTot CS.connection_delta =
  let w = before.cs_model.model_record.record_write in
  {CS.delta_event=CS.ConnNetworkEvent {CL.message_direction=CL.Sent; message_value=M.TlsHandshake msg};
   delta_raw_sent=Records.packet w.alg w.seq traffic (Wire.serialize_handshake msg); delta_raw_received=B.empty}

let enabled (p:phase) (st:CS.connection_state) (traffic:C.secret) : prop =
  let w = st.cs_model.model_record.record_write in
  F.at_phase p st /\ F.phase_gate p st /\ not (BL.certificate_guard_failed st) /\
  (match st.cs_model.model_config.config_server with | Some cfg -> B.length cfg.CS.server_certificate_chain > 0 | None -> False) /\
  w == Records.traffic_state R.Handshake w.alg w.seq traffic

let quantum (p:phase) (before:CS.connection_state) (traffic:C.secret) (fuel:pos) (available cap:nat)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Server available cap)) =
  match message p before with
  | None -> None
  | Some msg ->
    let d = change before traffic msg in
    match Delta.apply_delta before d with
    | None -> None
    | Some after ->
      let wire = d.delta_raw_sent in
      let n = min cap (B.length wire) in
      let pc = if n = B.length wire then K.boundary (fuel-1) after else K.Stop W.HandshakeTransportFailed in
      Some (pc,{N.local'=after; consumed=0; emitted=Seq.slice wire 0 n; attempts=[]; draws=[];
        outcome=K.public_status pc; milestones=[]})

private let local (p:phase) (id sk:B.bytes) (s:LT.step{LT.valid id sk s})
  (traffic:C.secret{enabled p s.before traffic})
  : Lemma (s.entropy == [] /\ s.response.status == ST.StepOk /\
    (match message p s.before with
     | Some msg -> let d = change s.before traffic msg in
       CS.legal_connection_delta s.before d s.after /\
       d.delta_raw_sent == CPI.output_prefix s.network s.response.network_out_len /\
       B.length d.delta_raw_sent == SZ.v s.response.network_out_len
     | None -> False)) =
  F.next_kind p id s;
  (match p with | 0 | 1 | _ -> LT.flight_sent id sk s);
  eliminate exists (ev:CS.conn_event) (sent received:B.bytes).
    ST.legal_local_response s.before s.after s.response s.kind B.empty ev sent received s.network s.application
  with (
    let event (msg:M.handshake_msg) = CS.ConnNetworkEvent {CL.message_direction=CL.Sent; message_value=M.TlsHandshake msg} in
    (match p with
     | 0 -> eliminate exists wire. s.after == CM.sent_encrypted_extensions_state s.before [] wire
       with (FStar.List.Tot.Properties.append_inv_head s.before.cs_event_log [ev] [event (M.EncryptedExtensions [])])
     | 1 ->
       let cfg = Some?.v s.before.cs_model.model_config.config_server in
       let cert = Send.mk_cert_witness cfg.server_certificate_chain in
       eliminate exists wire. s.after == CM.sent_certificate_state s.before cert wire
       with (FStar.List.Tot.Properties.append_inv_head s.before.cs_event_log [ev] [event (M.Certificate cert)])
     | _ -> (match ev with
       | CS.ConnNetworkEvent n -> (match n.message_value with
         | M.TlsHandshake (M.CertificateVerify cv) ->
           assert (CS.legal_handshake_message s.before.cs_model CL.Sent (M.CertificateVerify cv));
           assert (s.before.cs_model.model_handshake.hs_certificate_verify == Some cv)
         | _ -> false_elim ())
       | _ -> false_elim ()));
    let msg = Some?.v (message p s.before) in
    let w = s.before.cs_model.model_record.record_write in
    Write.packet_matches R.Handshake w.alg w.seq traffic s msg sent received;
    E.bytes_inverse (change s.before traffic msg).delta_raw_sent;
    Seq.lemma_eq_elim (ST.response_network_out s.response s.network) sent;
    Seq.lemma_eq_elim received B.empty)

private let supported (p:F.phase) (st:CS.connection_state{F.at_phase p st}) : Lemma (~(BL.unsupported st)) =
  if BL.unsupported st then (
    eliminate exists (a:ST.next_local_action).
      ST.next_local_action_sound st a /\ Sch.flight_decision st a /\
      a.next_local_ready /\ not (BL.supported_kind a.next_local_kind)
    with (F.scheduled p st a; match p with | 0 | 1 | 2 | 3 | _ -> ()))

let native (p:phase) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) (traffic:C.secret{enabled p s.before traffic})
  (fuel:pos) (available cap:nat)
  : Lemma (requires (match s.action with | H.Local _ [l] ->
      SZ.v l.written == min cap (SZ.v l.response.network_out_len) | _ -> True))
    (ensures (match quantum p s.before traffic fuel available cap with
      | Some (pc,q) -> q.local' == s.after /\ q.consumed == 0 /\ K.advance (K.Tick fuel) s == Some pc /\
        q.outcome == K.public_status pc /\ q.milestones == Mil.milestones c f s /\
        q.attempts == [] /\ q.draws == [] /\ H.step_draws s.action == [] /\
        (match s.action with | H.Local _ [l] -> q.emitted == CPI.output_prefix l.network l.written | _ -> False)
      | None -> False)) =
  supported p s.before;
  match s.action with
  | H.Local status [l] ->
    local p c.identity c.scalar l traffic;
    let d = change s.before traffic (Some?.v (message p s.before)) in
    Delta.applied s.before s.after d;
    Seq.lemma_eq_elim (Seq.slice d.delta_raw_sent 0 (SZ.v l.written)) (CPI.output_prefix l.network l.written);
    F.next_kind p c.identity l;
    F.advance_phase p c.identity c.scalar l;
    supported (p+1) s.after;
    assert (s.after.cs_model.model_config == s.before.cs_model.model_config);
    assert (not (BL.certificate_guard_failed s.after));
    (match p with | 0 | 1 | _ -> assert (J.receipt_of c f l == None));
    assert (Mil.milestones c f s == []);
    assert (W.entry_active s.before);
    LT.single c.identity c.scalar l;
    assert (B.length d.delta_raw_sent == SZ.v l.response.network_out_len);
    (match status with
     | BL.LocalProcessed -> assert (SZ.v l.written == B.length d.delta_raw_sent);
       assert (K.advance (K.Tick fuel) s == Some (K.boundary (fuel-1) s.after))
     | BL.LocalTransportFailed ->
       assert (not (LT.complete [l]));
       assert (not (SZ.eq l.written l.response.network_out_len));
       assert (SZ.v l.written <> SZ.v l.response.network_out_len);
       assert (min cap (B.length d.delta_raw_sent) <> B.length d.delta_raw_sent);
       assert (K.advance (K.Tick fuel) s == Some (K.Stop W.HandshakeTransportFailed))
     | _ -> false_elim ())
  | H.Local _ [] | H.Local _ _ | _ -> (match p with | 0 | 1 | _ -> false_elim ())
