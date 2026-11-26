module Atlas.KeySchedule.ActiveHybridFlight

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module Q = TLS13.Impl.ConnectionState.Queries
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module Hy = TLS13.Crypto.Hybrid.Spec
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Send = TLS13.Impl.Server.Send
module M = TLS13.Messages
module GSH = TLS13.Wire.Generated.ServerHello_body
module H = TLS13.Impl.Server.HandshakeTrace
module Clock = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module CPI = Common.ProtocolImplementation
module SZ = FStar.SizeT
module Seq = FStar.Seq

let enabled (before:CS.connection_state) = Q.server_parameters_ready before /\ BH.uses_hybrid_flight before
type material = b:B.bytes_of_len 128{CL.raw_slice b 0 32 <> GSH.serverHello_body_cst}

private let share_present (seed peer:B.bytes) : Lemma
  (Some? (KX.kex_server_shared C.KexX25519MLKEM768 seed peer) ==>
   Some? (KX.kex_server_share C.KexX25519MLKEM768 seed peer)) =
  if Hy.x25519mlkem768_client_share_ok peer then () else ()

let flight (before:CS.connection_state{enabled before}) (payload:material) (cap:nat)
  : GTot (p:(BH.server_flight_result & CS.connection_state & B.bytes){
      let result,_,raw = p in result == BH.ServerFlightTransportFailed <==> cap < B.length raw}) =
  let rnd = CL.raw_slice payload 0 32 in let seed = CL.raw_slice payload 64 128 in
  let Some ch = before.cs_model.model_handshake.hs_client_hello in
  let Some peer = CS.client_hello_hybrid_key_share ch in
  let g = C.KexX25519MLKEM768 in
  match KX.kex_server_shared g seed peer with
  | None -> BH.ServerFlightDeriveFailed,before,B.empty
  | Some ss ->
    share_present seed peer;
    let Some share = KX.kex_server_share g seed peer in
    let sel = BH.hybrid_selection_of before rnd seed share in
    let d = CM.derived_shared_secret_state (CM.selected_server_parameters_state before sel) ss in
    if Some? before.cs_model.model_handshake.hs_server_hello ||
      B.length before.cs_model.model_handshake.hs_transcript + 1210 > TLS13.Impl.ConnectionState.Bounds.max_transcript_len
    then BH.ServerFlightSendNotReady,d,B.empty
    else let sh = Send.hybrid_server_hello_witness d rnd share in
      let raw = CS.serialized_cleartext_tls_message (M.TlsHandshake (M.ServerHello sh)) in
      (if cap < B.length raw then BH.ServerFlightTransportFailed else BH.ServerFlightOk),
      CM.sent_server_hello_state d sh raw, raw

let correct (before:CS.connection_state{enabled before}) (payload:material) (cap:nat)
  : Lemma (let result,t,raw = flight before payload cap in
    BH.hybrid_flight_correct before t payload result /\
    t.cs_wire_log.raw_sent == B.append before.cs_wire_log.raw_sent raw /\
    t.cs_wire_log.raw_received == before.cs_wire_log.raw_received) =
  let Some ch = before.cs_model.model_handshake.hs_client_hello in
  let Some peer = CS.client_hello_hybrid_key_share ch in let seed = CL.raw_slice payload 64 128 in
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  match KX.kex_server_shared C.KexX25519MLKEM768 seed peer with
  | None -> ()
  | Some ss ->
    share_present seed peer;
    let Some share = KX.kex_server_share C.KexX25519MLKEM768 seed peer in
    let sel = BH.hybrid_selection_of before (CL.raw_slice payload 0 32) seed share in
    let s = CM.selected_server_parameters_state before sel in let d = CM.derived_shared_secret_state s ss in
    assert (s.cs_wire_log == before.cs_wire_log /\ d.cs_wire_log == before.cs_wire_log);
    assert (Q.hybrid_server_hello_send_ready d <==>
      None? before.cs_model.model_handshake.hs_server_hello /\
      B.length before.cs_model.model_handshake.hs_transcript + 1210 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len)

private let unique (before:CS.connection_state{enabled before}) (p:material)
  (t1 t2:CS.connection_state) (r1 r2:BH.server_flight_result)
  : Lemma (requires BH.hybrid_flight_correct before t1 p r1 /\ BH.hybrid_flight_correct before t2 p r2)
    (ensures t1 == t2 /\ (r1 == BH.ServerFlightDeriveFailed <==> r2 == BH.ServerFlightDeriveFailed) /\
      (r1 == BH.ServerFlightSendNotReady <==> r2 == BH.ServerFlightSendNotReady)) =
  let Some ch = before.cs_model.model_handshake.hs_client_hello in
  let Some peer = CS.client_hello_hybrid_key_share ch in let seed = CL.raw_slice p 64 128 in
  match KX.kex_server_shared C.KexX25519MLKEM768 seed peer with
  | None -> ()
  | Some _ ->
    let Some _ = KX.kex_server_share C.KexX25519MLKEM768 seed peer in
    (match r1 with | BH.ServerFlightOk | BH.ServerFlightTransportFailed | BH.ServerFlightSendNotReady ->
      match r2 with | BH.ServerFlightOk | BH.ServerFlightTransportFailed | BH.ServerFlightSendNotReady -> ())

let native (id sk:B.bytes) (s:H.step{H.valid id sk s /\ BH.uses_hybrid_flight s.before})
  (payload:B.bytes_of_len 128) (status:BH.server_flight_result) (out:BH.flight_output) (cap:nat)
  : Lemma (requires s.action == H.Flight status payload out /\ SZ.v out.written == min cap (SZ.v out.requested))
    (ensures enabled s.before /\ CL.raw_slice payload 0 32 <> GSH.serverHello_body_cst /\
      (let result,t,raw = flight s.before payload cap in
       s.after == t /\ status == result /\ SZ.v out.requested == B.length raw /\
       CPI.output_prefix out.network out.written == B.take (min cap (B.length raw)) raw)) =
  let before = s.before in
  assert (BH.hybrid_flight_correct before s.after payload status);
  correct before payload cap;
  let result,t,raw = flight before payload cap in
  unique before payload t s.after result status;
  let initial = before.cs_wire_log.raw_sent in let requested = CPI.output_prefix out.network out.requested in
  Seq.lemma_eq_elim t.cs_wire_log.raw_sent (B.append initial requested);
  FStar.Seq.Properties.lemma_append_inj initial raw initial requested;
  Seq.lemma_eq_elim raw requested;
  assert (B.length raw == SZ.v out.requested);
  Seq.lemma_eq_intro (CPI.output_prefix out.network out.written) (B.take (min cap (B.length raw)) raw);
  Seq.lemma_eq_elim (CPI.output_prefix out.network out.written) (B.take (min cap (B.length raw)) raw);
  match result with
  | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> ()
  | BH.ServerFlightOk | BH.ServerFlightTransportFailed ->
    assert (status == BH.ServerFlightTransportFailed <==> not (SZ.eq out.written out.requested));
    assert (not (SZ.eq out.written out.requested) <==> cap < B.length raw);
    (match status with | BH.ServerFlightOk | BH.ServerFlightTransportFailed -> ())

let quantum (before:CS.connection_state{enabled before}) (p:material) (fuel:pos) (available cap:nat)
  : GTot (Clock.cursor & N.quantum CS.connection_state N.Server available cap) =
  let result,t,raw = flight before p cap in
  let pc = match result with
    | BH.ServerFlightOk -> Clock.boundary (fuel-1) t
    | BH.ServerFlightTransportFailed -> Clock.Stop W.HandshakeTransportFailed
    | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> Clock.Stop W.HandshakeStepFailed in
  pc,{N.local'=t; consumed=0;emitted=B.take (min cap (B.length raw)) raw;
    outcome=Clock.public_status pc; draws=[(128,true)];attempts=[];milestones=[]}

let tick (id sk:B.bytes) (s:H.step{H.valid id sk s /\ BH.uses_hybrid_flight s.before})
  (payload:B.bytes_of_len 128) (status:BH.server_flight_result) (out:BH.flight_output) (fuel:pos) (available cap:nat)
  : Lemma (requires s.action == H.Flight status payload out /\ SZ.v out.written == min cap (SZ.v out.requested))
    (ensures enabled s.before /\ CL.raw_slice payload 0 32 <> GSH.serverHello_body_cst /\
      (let pc,q = quantum s.before payload fuel available cap in
       Clock.advance (Clock.Tick fuel) s == Some pc /\ q.local' == s.after /\ q.consumed == 0 /\
       q.emitted == CPI.output_prefix out.network out.written /\ q.outcome == Clock.public_status pc /\
       q.draws == [(128,true)] /\ q.attempts == [] /\ q.milestones == [])) =
  native id sk s payload status out cap;
  match status with | BH.ServerFlightOk | BH.ServerFlightTransportFailed | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> ()
