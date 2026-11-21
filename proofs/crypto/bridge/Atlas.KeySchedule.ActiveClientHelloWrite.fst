module Atlas.KeySchedule.ActiveClientHelloWrite

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module Q = Atlas.KeySchedule.ActiveClientQuantum
module J = Atlas.KeySchedule.ActiveClientJournal
module P = Atlas.KeySchedule.ClientHelloProduction
module H = TLS13.Impl.Client.HandshakeTrace
module Offer = Atlas.KeySchedule.ActiveOfferHistory
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module DS = TLS13.Impl.Client.Driver.State
module W = TLS13.Impl.Client.HandshakeTrace.Workflow
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module B = TLS13.Bytes
module Seq = FStar.Seq
module SZ = FStar.SizeT
module CPI = Common.ProtocolImplementation

let state_wire (before:CS.connection_state) (capacity:nat) : GTot (CS.connection_state & B.bytes & bool) =
  if CLH.client_hello_ready before capacity then
    let start = Some?.v before.cs_model.model_handshake.hs_start in
    let wire = P.packet start in
    CM.sent_client_hello_state before (CM.client_hello_of_start start) wire,wire,true
  else CM.local_fail_state before CM.tls_unexpected_message_error,B.empty,false

let generated (before:CS.connection_state) (capacity:nat)
  : Lemma (requires Offer.history before.cs_event_log /\
      (match before.cs_model.model_handshake.hs_start with | Some s -> s.start_client_hybrid_private == None | None -> True))
    (ensures (let after,_,_ = state_wire before capacity in Offer.history after.cs_event_log)) =
  if CLH.client_hello_ready before capacity then (
    let start = Some?.v before.cs_model.model_handshake.hs_start in
    let ch = CM.client_hello_of_start start in
    introduce exists (s:CS.handshake_start). CM.valid_start s /\ s.start_client_hybrid_private == None /\
      ch == CM.client_hello_of_start s with start and ();
    Offer.append before.cs_event_log [CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.ClientHello ch)}])
  else Offer.append before.cs_event_log [CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error)]

let issue (before:CS.connection_state) (capacity:nat) (fuel:pos) (available cap:nat)
  : GTot (K.cursor & N.quantum CS.connection_state N.Client available cap) =
  let after,wire,ok = state_wire before capacity in
  let n = min cap (B.length wire) in
  let pc = if ok && n = B.length wire then K.Drain fuel else K.Stop DS.DriverWorkflowStepFailed in
  pc,{N.local'=after;consumed=0;emitted=Seq.slice wire 0 n;attempts=[];draws=[];milestones=[];outcome=K.public_status pc}

private let silent (s:H.step{J.exact s.before /\ J.exact s.after}) (capacity:nat)
  : Lemma (requires (let after,_,_ = state_wire s.before capacity in s.after == after))
    (ensures Q.new_milestones s == []) =
  let before = s.before in
  let event =
    if CLH.client_hello_ready before capacity then
      let start = Some?.v before.cs_model.model_handshake.hs_start in
      CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=M.TlsHandshake (M.ClientHello (CM.client_hello_of_start start))}
    else CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error) in
  J.append_event before s.after event;
  match J.journal before with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()

let native (s:H.step{H.valid s /\ J.exact s.before /\ J.exact s.after})
  (capacity:nat) (fuel:pos) (available cap:nat)
  : Lemma (requires W.entry_active s.before /\ Client.local_action_enabled s.before capacity 0 CT.LocalSendClientHello /\
      (match s.action with | H.Local r network _ -> B.length network == capacity /\
        SZ.v r.ready_local_written == min cap (SZ.v r.ready_local_resp.network_out_len) | _ -> False))
    (ensures (let pc,q = issue s.before capacity fuel available cap in
      K.advance (K.Tick fuel) s == Some pc /\ q.local' == s.after /\ q.outcome == K.public_status pc /\
      q.consumed == 0 /\ q.draws == [] /\ s.final_history == s.history /\
      q.attempts == [] /\ q.milestones == Q.new_milestones s /\
      (match s.action with | H.Local r network _ -> q.emitted == CPI.output_prefix network r.ready_local_written | _ -> False))) =
  P.actual s capacity;
  match s.action with
  | H.Local r network _ ->
    let requested = r.ready_local_resp.network_out_len in
    let written = r.ready_local_written in
    SZ.size_v_inj requested;
    SZ.size_v_inj written;
    if r.ready_local_resp.status = CT.StepOk then (
      let start = Some?.v s.before.cs_model.model_handshake.hs_start in
      Atlas.KeySchedule.ClientHelloTransport.prefix_written (P.packet start) network requested written;
      silent s capacity)
    else (
      Seq.lemma_eq_elim (CPI.output_prefix network written) B.empty;
      silent s capacity)
  | _ -> false_elim ()
