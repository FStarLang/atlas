module Atlas.KeySchedule.ActiveFinishedWrite

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module F = Atlas.KeySchedule.ServerFlightReplay
module Delta = Atlas.KeySchedule.ActiveServerReadQuantum
module Records = Atlas.KeySchedule.Records
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module Keys = TLS13.Keys
module Wire = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module Sch = TLS13.Impl.Server.Schedule
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module CPI = Common.ProtocolImplementation
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module SZ = FStar.SizeT

let tag (before:CS.connection_state) (traffic:C.secret) =
  Keys.finished_verify_data traffic (C.sha256 before.cs_model.model_handshake.hs_transcript)

let packet (before:CS.connection_state) (traffic:C.secret) =
  let w = before.cs_model.model_record.record_write in
  Records.packet w.alg w.seq traffic (Wire.serialize_handshake (M.Finished (tag before traffic)))

let change (before:CS.connection_state) (traffic:C.secret) : GTot CS.connection_delta =
  {CS.delta_event=CS.ConnNetworkEvent {CL.message_direction=CL.Sent; message_value=M.TlsHandshake (M.Finished (tag before traffic))};
   delta_raw_sent=packet before traffic; delta_raw_received=B.empty}

let quantum (point:N.point) (before:CS.connection_state) (traffic:C.secret) (fuel:pos) (available cap:nat)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Server available cap)) =
  match Delta.apply_delta before (change before traffic) with
  | None -> None
  | Some after ->
    let wire = packet before traffic in
    let n = min cap (B.length wire) in
    let pc = if n = B.length wire then K.boundary (fuel-1) after else K.Stop W.HandshakeTransportFailed in
    let events = match Mil.observation point before.cs_model.model_handshake (tag before traffic) with
      | None -> [] | Some obs -> [N.ProducedServerFinished obs] in
    Some (pc,{N.local'=after; consumed=0; emitted=Seq.slice wire 0 n; attempts=[]; draws=[];
      outcome=K.public_status pc; milestones=events})

let enabled (st:CS.connection_state) (traffic:C.secret) : prop =
  let w = st.cs_model.model_record.record_write in
  F.at_phase 4 st /\ F.phase_gate 4 st /\ not (BL.certificate_guard_failed st) /\
  st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret w.alg traffic) /\
  w == Records.traffic_state R.Handshake w.alg w.seq traffic

private let local (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:LT.step{LT.valid c.identity c.scalar s}) (traffic:C.secret{enabled s.before traffic})
  : Lemma (let wire = packet s.before traffic in
    CS.legal_connection_delta s.before (change s.before traffic) s.after /\
    SZ.v s.response.network_out_len == B.length wire /\ wire == CPI.output_prefix s.network s.response.network_out_len /\
    s.entropy == [] /\ s.response.status == ST.StepOk /\
    J.receipt_of c f s == Some (J.Production s.before.cs_model.model_handshake.hs_transcript (tag s.before traffic))) =
  F.next_kind 4 c.identity s;
  let w = s.before.cs_model.model_record.record_write in
  F.finished_step c.identity c.scalar R.Handshake w.alg w.seq traffic s;
  let wire = packet s.before traffic in
  E.bytes_inverse wire;
  let fin = tag s.before traffic in
  (match J.receipt_of c f s with
   | Some (J.Production _ _) -> ()
   | _ -> false_elim ());
  eliminate exists (ev:CS.conn_event) (sent received:B.bytes).
    ST.legal_local_response s.before s.after s.response s.kind B.empty ev sent received s.network s.application
  with (
    Seq.lemma_eq_elim (ST.response_network_out s.response s.network) sent;
    match ev with
    | CS.ConnNetworkEvent n -> (match n.message_value with
      | M.TlsHandshake (M.Finished actual) ->
        let expected = (change s.before traffic).delta_event in
        FStar.List.Tot.Properties.append_inv_head s.before.cs_event_log [ev] [expected];
        Seq.lemma_eq_elim received B.empty
      | _ -> false_elim ())
    | _ -> false_elim ())

let native (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) (traffic:C.secret{enabled s.before traffic})
  (fuel:pos) (available cap:nat)
  : Lemma (requires (match s.action with | H.Local _ [l] ->
      SZ.v l.written == min cap (SZ.v l.response.network_out_len) | _ -> True))
    (ensures (match quantum c.verification_point s.before traffic fuel available cap with
      | Some (pc,q) -> q.local' == s.after /\ q.consumed == 0 /\ K.advance (K.Tick fuel) s == Some pc /\
        q.outcome == K.public_status pc /\ q.milestones == Mil.milestones c f s /\
        q.attempts == [] /\ q.draws == [] /\ H.step_draws s.action == [] /\
        (match s.action with | H.Local _ [l] -> q.emitted == CPI.output_prefix l.network l.written | _ -> False)
      | None -> False)) =
  if BL.unsupported s.before then (
    eliminate exists (a:ST.next_local_action).
      ST.next_local_action_sound s.before a /\ Sch.flight_decision s.before a /\
      a.next_local_ready /\ not (BL.supported_kind a.next_local_kind)
    with (F.scheduled 4 s.before a));
  match s.action with
  | H.Local status steps ->
    (match steps with
     | [l] ->
       local c f l traffic;
       Delta.applied s.before s.after (change s.before traffic);
       Seq.lemma_eq_elim (Seq.slice (packet s.before traffic) 0 (SZ.v l.written)) (CPI.output_prefix l.network l.written);
       F.next_kind 4 c.identity l;
       F.advance_phase 4 c.identity c.scalar l;
       (match status with | BL.LocalProcessed | BL.LocalTransportFailed -> () | _ -> false_elim ())
     | [] -> false_elim ()
     | _ -> false_elim ())
  | _ -> false_elim ()
