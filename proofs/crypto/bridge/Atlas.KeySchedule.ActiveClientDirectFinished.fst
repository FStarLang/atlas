module Atlas.KeySchedule.ActiveClientDirectFinished

open FStar.List.Tot
module P = Atlas.KeySchedule.ActiveClientProtectedDrain
module A = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientReadQuantum
module D = Atlas.KeySchedule.ActiveDirect
module G = Atlas.KeySchedule.ActiveFragment
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ClientInput
module R = TLS13.Record.Spec
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module B = TLS13.Bytes
module S = TLS13.Spec.StateMachine
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module Reach = TLS13.Spec.StateMachine.Reachability

let receive (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (tag:TLS13.Crypto.Spec.digest32)
  (fragment:B.bytes{W.parse_tls_message TLS13.Types.Handshake fragment == Some (M.TlsHandshake (M.Finished tag)) \/
    fragment == W.serialize_handshake (M.Finished tag)})
  (raw:B.bytes) :
  Tot (v:(CT.client_status & S.connection_state & list (N.milestone N.Client)){
    let code,after,marks = v in let parsed = Some (M.TlsHandshake (M.Finished tag)) in
    code == D.status (I.structural st) (P.gate f st) (D.hello st) parsed (B.length fragment) /\
    after == D.next st code parsed raw /\
    (Reach.connection_state_consistent st ==> Q.events st after == Some marks) /\
    (code == CT.IllegalTransition ==> marks == []) /\
    (code == CT.StepOk ==> B.length after.cs_model.model_handshake.hs_transcript <= n /\
      marks == [A.mark f.installs f.point st.cs_model.model_handshake after.cs_model.model_handshake.hs_transcript] /\
      P.finished_shape st after)}) =
  let msg = M.Finished tag in let accept = P.gate f st in let size = B.length fragment in
  eliminate forall m k. accept m k <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m k with msg size;
  if not (accept msg size) then (
    let after = CM.local_fail_state st CM.tls_unexpected_message_error in
    let quiet () : Lemma (Reach.connection_state_consistent st ==> Q.events st after == Some []) =
      if Reach.connection_state_consistent st then (
        Atlas.KeySchedule.ActivePairReaderReceipt.unread st;
        CM.lemma_local_fail_state_evolves st CM.tls_unexpected_message_error;
        J.append_event st after (S.ConnLocalEvent (S.LocalFail CM.tls_unexpected_message_error))) in
    quiet (); CT.IllegalTransition,after,[])
  else (
    (if fragment =!= W.serialize_handshake msg then W.lemma_parse_handshake_serialize_round_trip fragment msg);
    TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len tag;
    let m = st.cs_model in let h = m.model_handshake in let Some master = h.hs_keys.ks_master_secret in
    let through = B.append h.hs_transcript fragment in let alg = S.negotiated_aead_alg h in
    let mat = f.installs S.TrafficApplication S.TrafficWrite alg master through in
    let recs = {m.model_record with S.record_read=R.install_keys m.model_record.record_read R.Application alg mat.traffic_key mat.traffic_iv} in
    let post = {h with S.hs_transcript=through;hs_server_finished=Some tag;hs_server_finished_verified=true;
      hs_keys={h.hs_keys with S.ks_server_application_traffic=Some mat}} in
    let e = S.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=M.TlsHandshake msg} in
    let after = {S.cs_model=S.with_handshake_stage {m with S.model_record=recs} post S.HsServerFinishedVerified;
      cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received raw};
      cs_event_log=st.cs_event_log @ [e]} in
    let mark = A.mark f.installs f.point h through in
    assert (m.model_control == S.ControlHandshaking S.HsCertificateVerifyVerified);
    assert (S.step_handshake_message m CL.Received msg == Some after.cs_model);
    assert (S.step_tls_message m CL.Received (M.TlsHandshake msg) == Some after.cs_model);
    let first () : Lemma (Reach.connection_state_consistent st ==> Q.events st after == Some [mark]) =
      if Reach.connection_state_consistent st then (
        Atlas.KeySchedule.ActivePairReaderReceipt.unread st;
        Atlas.KeySchedule.ActiveHelloBuffers.reachable st;
        J.append_event st after e; A.mark_post f.installs f.point h post) in
    first (); CT.StepOk,after,[mark])

module Rd = Atlas.KeySchedule.ActiveClientRecord
module DR = TLS13.Impl.Client.DrainReplay
module Client = TLS13.Impl.Client
module En = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT

let network (#n #leaf:nat) (f:P.tools n leaf)
  (st:S.connection_state{P.selected n leaf st /\ Reach.connection_state_consistent st})
  (after:S.connection_state) (wire:B.bytes) (open_record:Rd.opener{Rd.opens (B.length wire) st.cs_model.model_record.record_read open_record})
  (tag:TLS13.Crypto.Spec.digest32) (pt:M.plaintext{pt.content_type == TLS13.Types.Handshake})
  (count:nat) (resp:CT.client_buffer_response) (net app:B.bytes) :
  Lemma (requires DR.network st after resp wire net net app app /\
    Rd.choose open_record (P.gate f st) (I.structural st) st.cs_model.model_record.record_read.seq (G.project st.cs_model)
      (En.from_bytes wire) == Rd.Direct count pt (Some (M.TlsHandshake (M.Finished tag))))
    (ensures count <= B.length wire /\ W.parse_tls_message TLS13.Types.Handshake pt.fragment == Some (M.TlsHandshake (M.Finished tag)) /\
      (let code,mid,marks = receive f st tag pt.fragment (B.take count wire) in
       resp.response.status == code /\ SZ.v resp.consumed_len == D.consumed code count /\ after == mid /\
       Q.events st after == Some marks)) =
  let gate = P.gate f st in let msg = M.TlsHandshake (M.Finished tag) in
  eliminate exists mid. Client.coalesced_execution st mid resp wire net net app app /\ DR.completed mid after with (
    Rd.exact (B.length wire) st mid open_record gate resp wire net net app app;
    let code,post,marks = receive f st tag pt.fragment (B.take count wire) in
    assert (post == mid);
    let g = G.native_gate mid in G.completed f.parse mid after g;
    match G.drain f.parse g (G.project mid.cs_model) with
    | G.Deliver m k ->
      eliminate forall m' k'. g m' k' <==> TLS13.Impl.Handle.Handshake.protected_receive_ready mid m' k' with m k;
      (match m with | M.Certificate _ | M.CertificateVerify _ | M.Finished _ | _ -> false_elim ())
    | _ -> ())

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveClientClock
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module In = Atlas.KeySchedule.ActiveClientIngress
module CR = Atlas.KeySchedule.ActiveClientReadStep
module DS = TLS13.Impl.Client.Driver.State

let read (#n #leaf:nat) (f:P.tools n leaf)
  (ep:E.local{P.selected n leaf ep.conn /\ E.reads ep /\ (match ep.pc with | E.Client (Clock.Read _) -> True | _ -> False)})
  (hist:TLS13.Crypto.RandomTrace.trace) (offered:B.bytes) (width:nat -> nat) (cap:nat) (other:SZ.t{SZ.v other > 0})
  (net app:B.bytes) (open_record:Rd.opener{Rd.opens In.capacity ep.conn.cs_model.model_record.record_read open_record})
  (count:nat) (tag:TLS13.Crypto.Spec.digest32) (pt:M.plaintext{pt.content_type == TLS13.Types.Handshake}) :
  Lemma (let E.Client (Clock.Read ticks) = ep.pc in let st = ep.conn in
    let fifo = FIFO.receive offered ep.physical ep.ahead In.capacity ticks width in
    fifo.left > 0 /\ Rd.choose open_record (P.gate f st) (I.structural st) st.cs_model.model_record.record_read.seq
      (G.project st.cs_model) (En.from_bytes fifo.buffered) == Rd.Direct count pt (Some (M.TlsHandshake (M.Finished tag))) ==>
    count <= B.length fifo.buffered /\ W.parse_tls_message TLS13.Types.Handshake pt.fragment == Some (M.TlsHandshake (M.Finished tag)) /\
    (let code,after,marks = receive f st tag pt.fragment (B.take count fifo.buffered) in
     let q = E.read ep hist offered cap width other net app in
     q.local'.conn == after /\ q.milestones == marks /\ q.consumed == fifo.used /\ q.local'.physical == fifo.physical /\
     q.local'.ahead == B.drop (D.consumed code count) fifo.buffered /\
     q.local'.pc == E.Client (if code = CT.StepOk then Clock.boundary (ticks-1) after else Clock.Stop DS.DriverWorkflowStepFailed))) =
  let E.Client (Clock.Read ticks) = ep.pc in let st = ep.conn in let fuel = SZ.uint_to_t ticks in
  let fifo = FIFO.receive offered ep.physical ep.ahead In.capacity ticks width in
  let how = Rd.choose open_record (P.gate f st) (I.structural st) st.cs_model.model_record.record_read.seq
    (G.project st.cs_model) (En.from_bytes fifo.buffered) in
  if fifo.left > 0 /\ how == Rd.Direct count pt (Some (M.TlsHandshake (M.Finished tag))) then (
    let pc,left,base = CR.client_quantum st hist offered ep.ahead width fuel net app cap in
    let q = E.read ep hist offered cap width other net app in
    assert (q.local'.conn == base.local' /\ q.local'.pc == E.Client pc /\ q.local'.ahead == left /\ q.milestones == base.milestones);
    CR.receipt st hist offered ep.ahead width fuel net app cap;
    eliminate exists (r:CT.client_buffer_response). DR.network st base.local' r fifo.buffered net net app app /\
      SZ.v r.consumed_len <= B.length fifo.buffered /\ base.consumed == fifo.used /\ left == B.drop (SZ.v r.consumed_len) fifo.buffered /\
      pc == (if r.response.status = CT.StepOk then Clock.boundary (ticks-1) base.local' else Clock.Stop DS.DriverWorkflowStepFailed)
    with (network f st base.local' fifo.buffered open_record tag pt count r net app))

module Open = Atlas.KeySchedule.ActiveProtectedOpening
module Dist = SSProve.Distribution
module RT = TLS13.Crypto.RandomTrace

let enabled (n leaf:nat) (ep:E.local) =
  (match ep.pc with | E.Client (Clock.Read _) -> true | _ -> false) &&
  P.selected n leaf ep.conn && Open.bounded ep.conn.cs_model.model_record.record_read

let issue (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{enabled n leaf ep}) (offered:B.bytes) (cap:nat) :
  Tot (out:option (N.quantum E.local N.Client (B.length offered) cap){
    match out with | None -> True | Some q -> q.attempts == [] /\
      (E.reads ep ==> (forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
        q == E.read ep hist offered cap width other net app))}) =
  let E.Client (Clock.Read ticks) = ep.pc in let st = ep.conn in
  let fifo = FIFO.receive offered ep.physical ep.ahead In.capacity ticks width in
  let pack (pc:Clock.cursor) (after:S.connection_state) (used:nat{used <= B.length fifo.buffered}) (marks:list (N.milestone N.Client)) :
    N.quantum E.local N.Client (B.length offered) cap =
    {N.local'={E.pc=E.Client pc;conn=after;physical=fifo.physical;ahead=B.drop used fifo.buffered};
     consumed=fifo.used;emitted=B.empty;draws=[];attempts=[];milestones=marks;outcome=Clock.public_status pc} in
  if fifo.left = 0 then (
    let q = pack (Clock.Stop DS.DriverWorkflowExhausted) st 0 [] in
    let exact () : Lemma (E.reads ep ==> (forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
      q == E.read ep hist offered cap width other net app)) =
      if E.reads ep then
        introduce forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
          q == E.read ep hist offered cap width other net app
        with (CR.receipt st hist offered ep.ahead width (SZ.uint_to_t ticks) net app cap;
          let pc,left,base = CR.client_quantum st hist offered ep.ahead width (SZ.uint_to_t ticks) net app cap in
          FStar.Seq.lemma_eq_intro (B.drop 0 fifo.buffered) fifo.buffered) in
    exact (); Some q)
  else (
    let r = st.cs_model.model_record.record_read in let op = decode r in let wire = fifo.buffered in
    let x = En.from_bytes wire in En.bytes_inverse wire;
    let how = Rd.choose op (P.gate f st) (I.structural st) r.seq (G.project st.cs_model) x in
    match how with
    | Rd.Direct count pt (Some (M.TlsHandshake (M.Finished tag))) ->
      if pt.content_type <> TLS13.Types.Handshake || count > B.length wire then None else (
        assert (op x == Rd.opening r wire);
        (match op x with | None -> false_elim () | Some (_,_,_,_,_) -> ());
        let code,after,marks = receive f st tag pt.fragment (B.take count wire) in
        let pc = if code = CT.StepOk then Clock.boundary (ticks-1) after else Clock.Stop DS.DriverWorkflowStepFailed in
        let q = pack pc after (D.consumed code count) marks in
        let exact () : Lemma (E.reads ep ==> (forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
          q == E.read ep hist offered cap width other net app)) =
          if E.reads ep then
            introduce forall (hist:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes).
              q == E.read ep hist offered cap width other net app
            with (read f ep hist offered width cap other net app op count tag pt;
              let _ = E.read ep hist offered cap width other net app in ()) in
        exact (); Some q)
    | _ -> None)

let handled (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{enabled n leaf ep /\ E.reads ep}) (offered:B.bytes) (cap:nat)
  (count:nat) (tag:TLS13.Crypto.Spec.digest32) (pt:M.plaintext{pt.content_type == TLS13.Types.Handshake}) :
  Lemma (let E.Client (Clock.Read ticks) = ep.pc in let st = ep.conn in let r = st.cs_model.model_record.record_read in
    let fifo = FIFO.receive offered ep.physical ep.ahead In.capacity ticks width in
    fifo.left = 0 \/ Rd.choose (decode r) (P.gate f st) (I.structural st) r.seq (G.project st.cs_model)
      (En.from_bytes fifo.buffered) == Rd.Direct count pt (Some (M.TlsHandshake (M.Finished tag))) ==>
    Some? (issue f decode width ep offered cap)) =
  let E.Client (Clock.Read ticks) = ep.pc in let st = ep.conn in let r = st.cs_model.model_record.record_read in
  let fifo = FIFO.receive offered ep.physical ep.ahead In.capacity ticks width in
  if fifo.left > 0 then read f ep [] offered width cap 1sz B.empty B.empty (decode r) count tag pt

let select (n leaf:nat) (budget:SZ.t) (ep:E.local) =
  enabled n leaf ep && (match ep.pc with | E.Client (Clock.Read ticks) -> ticks <= SZ.v budget | _ -> false)

let exhausted (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ticks:pos) (ep:E.local{enabled n leaf ep /\ ep.pc == E.Client (Clock.Read ticks)}) (bs:B.bytes) (cap:nat) :
  Lemma ((FIFO.receive bs ep.physical ep.ahead In.capacity ticks width).left == 0 ==> Some? (issue f decode width ep bs cap)) = ()
