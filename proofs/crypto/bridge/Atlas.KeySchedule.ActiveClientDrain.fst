module Atlas.KeySchedule.ActiveClientDrain

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module D = TLS13.Impl.Client.Drain
module DR = TLS13.Impl.Client.DrainReplay
module H = TLS13.Impl.Client.HandshakeTrace
module K = Atlas.KeySchedule.ActiveClientClock
module F = Atlas.KeySchedule.ActiveFragment
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module RT = TLS13.Crypto.RandomTrace
module R = TLS13.Spec.StateMachine.Reachability
module J = Atlas.KeySchedule.ActiveClientJournal
module Read = Atlas.KeySchedule.ActiveClientReadQuantum
module Q = Atlas.KeySchedule.ActiveClientQuantum
module N = Atlas.KeySchedule.ActiveHandshake

let next (st:CS.connection_state) : GTot CS.connection_state =
  match C.pending_prefix st with
  | Some (m,n) -> if C.protected_drain_ready st m n
    then CM.protected_handshake_state st (C.pending_step st m n) B.empty else st
  | None -> st

private let response (status:CT.client_status) : CT.client_response =
  {CT.network_out_len=0sz;app_out_len=0sz;status}

// The driver always makes a terminal probe, including after a delivery.
// Incomplete plaintext and a complete but currently blocked message are
// distinct native results; neither may erase the buffered fragment.
private let terminal (st:CS.connection_state{~(C.pending_dispatch_ready st)})
  : Ghost (option CT.client_response) (requires True) (ensures fun r ->
    DR.operation st st r /\ DR.terminal r) =
  let b = F.project st.cs_model in
  if b.parsed >= B.length b.bytes then None
  else if None? (C.pending_prefix st) then Some (response CT.NeedMoreInput)
  else Some (response CT.IllegalTransition)

private let deliver (st:CS.connection_state{R.connection_state_consistent st}) (m:M.handshake_msg) (n:nat)
  : Lemma (requires C.pending_prefix st == Some (m,n) /\ C.protected_drain_ready st m n)
    (ensures DR.operation st (next st) (Some (response CT.StepOk)) /\ R.connection_state_consistent (next st)) =
  let b = F.project st.cs_model in let rem = F.leftover b in
  W.lemma_parse_handshake_stream_def rem;
  W.lemma_parse_handshake_stream_bounds rem (M.TlsHandshake m) n;
  let op = C.pending_step st m n in
  (match m with | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ()
   | _ -> false_elim ());
  assert (CS.legal_event st.cs_model (CS.ConnProtectedHandshake op));
  CT.lemma_legal_protected_handshake_step_some st.cs_model op;
  CT.lemma_protected_handshake_step_correct_intro st (response CT.StepOk) op B.empty B.empty B.empty;
  CM.lemma_protected_handshake_state_evolves st op B.empty;
  introduce exists s. CT.protected_handshake_step_correct st (next st) (response CT.StepOk) s B.empty B.empty B.empty
    with op and ()

let step (st:CS.connection_state) (h:RT.trace) : GTot H.step =
  {H.before=st;after=next st;history=h;final_history=h;action=H.Drained}

let first (st:CS.connection_state{R.connection_state_consistent st})
  : Lemma (requires (match J.journal st,J.journal (next st) with
      | Some (_,None),Some (_,Some _) -> True | _ -> False))
    (ensures st.cs_model.model_control <> CS.ControlHandshaking CS.HsServerFinishedVerified /\
      (next st).cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified) =
  J.reachable st;
  match C.pending_prefix st with | None -> false_elim () | Some (m,n) ->
    if C.protected_drain_ready st m n then (
      let op = C.pending_step st m n in
      deliver st m n;
      CM.lemma_protected_handshake_state_evolves st op B.empty;
      J.append_event st (next st) (CS.ConnProtectedHandshake op))
    else false_elim ()

let generates (st:CS.connection_state{R.connection_state_consistent st}) (h:RT.trace) (fuel:pos)
  : Lemma (let s = step st h in H.valid s /\ R.connection_state_consistent s.after /\
    K.advance (K.Drain fuel) s == Some (K.boundary (fuel-1) s.after) /\
    H.step_received B.empty s.action == B.empty /\ H.step_sent B.empty s.action == B.empty /\
    s.final_history == h /\ F.drained (F.concrete 16640) (F.native_gate st) st == Some s.after) =
  let after = next st in
  let calls = if C.pending_dispatch_ready st then (
    let m,n = Some?.v (C.pending_prefix st) in
    deliver st m n;
    introduce exists r. DR.operation st after (Some r) /\ r.CT.status == CT.StepOk
      with (response CT.StepOk) and ();
    introduce exists r. CT.pending_protected_handshake_result_correct st after (Some r) /\ r.CT.status == CT.StepOk
      with (response CT.StepOk) and ();
    DR.accepted_blocks st after;
    D.lemma_drained_refl after;
    D.lemma_drained_step st after after;
    2)
  else (assert (after == st); D.lemma_drained_refl st; 1) in
  let r = terminal after in
  let quiet = None? r in
  introduce exists n result. DR.receipt n st after quiet result with calls r and ();
  introduce exists q. DR.completion st after q with quiet and ();
  F.completed (F.concrete 16640) st after (F.native_gate st)

let issue (st:CS.connection_state{R.connection_state_consistent st}) (fuel:pos) (available cap:nat)
  : GTot (K.cursor & N.quantum CS.connection_state N.Client available cap) =
  let after = next st in let pc = K.boundary (fuel-1) after in
  generates st [] fuel;
  J.reachable st; J.reachable after; Read.event_law (step st []);
  pc,{N.local'=after; consumed=0; emitted=B.empty; draws=[]; attempts=[];
    milestones=Some?.v (Read.events st after);outcome=K.public_status pc}

let actual (s:H.step{H.valid s /\ H.Drained? s.action /\ R.connection_state_consistent s.before})
  (fuel:pos) (available cap:nat) : Lemma
  (let pc,q = issue s.before fuel available cap in J.exact s.before /\ J.exact s.after /\
    s.after == q.local' /\ s.final_history == s.history /\ K.advance (K.Drain fuel) s == Some pc /\
    q.milestones == Q.new_milestones s /\ q.draws == [] /\ q.attempts == [] /\
    q.consumed == 0 /\ q.emitted == B.empty /\ q.outcome == K.public_status pc) =
  generates s.before s.history fuel;
  F.completed (F.concrete 16640) s.before s.after (F.native_gate s.before);
  J.reachable s.before; J.reachable s.after; Read.event_law s
