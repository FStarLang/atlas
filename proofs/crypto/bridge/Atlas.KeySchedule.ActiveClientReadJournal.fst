module Atlas.KeySchedule.ActiveClientReadJournal

module J = Atlas.KeySchedule.ActiveClientJournal
module Drain = Atlas.KeySchedule.ActiveClientDrain
module G = Atlas.KeySchedule.ActiveFragment
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module B = TLS13.Bytes
module CSL = TLS13.ConnectionState.Lemmas

#set-options "--z3rlimit 10"

let new_receipt (before after:CS.connection_state) =
  match J.journal before,J.journal after with
  | Some (_,None),Some (_,Some _) -> True | _ -> False

private let accepted (s:CS.connection_state) =
  s.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified

let current (s:CS.connection_state) =
  match J.journal s with
  | Some (_,Some (_,m)) -> m == s.cs_model /\ accepted s /\ m.model_config.config_role == CS.ClientEndpoint
  | _ -> False

private let one (st mid:CS.connection_state) (ev:CS.conn_event) (tx rx:B.bytes)
  : Lemma (requires R.connection_state_consistent st /\ CT.legal_delta st mid ev tx rx)
    (ensures R.connection_state_consistent mid /\ (new_receipt st mid ==> current mid)) =
  let d = {CS.delta_event=ev;delta_raw_sent=tx;delta_raw_received=rx} in
  CSL.lemma_legal_connection_delta_consistent st d mid;
  CSL.lemma_step_model_preserves_config st.cs_model ev mid.cs_model;
  J.reachable st;
  J.append_event st mid ev

private let middle (st mid:CS.connection_state) (r:CT.client_buffer_response) (input onw nw oa app:B.bytes)
  : Lemma (requires R.connection_state_consistent st /\
      CT.coalesced_network_bytes_end_to_end_correct st mid r input onw nw oa app)
    (ensures R.connection_state_consistent mid /\ (new_receipt st mid ==> current mid)) =
  if mid == st then () else (
    assert (CT.some_legal_response st mid r.response nw app);
    eliminate exists ev tx rx. CT.legal_response_for_event st mid r.response ev tx rx nw app
      with (one st mid ev tx rx))

let drain (st:CS.connection_state{R.connection_state_consistent st})
  : Lemma (requires new_receipt st (Drain.next st)) (ensures current (Drain.next st)) =
  Drain.first st;
  J.reachable st;
  Drain.generates st [] 1;
  match G.drain (G.concrete 16640) (G.native_gate st) (G.project st.cs_model) with
  | G.Deliver m n ->
    let ev = CS.ConnProtectedHandshake (TLS13.Impl.Client.pending_step st m n) in
    CSL.lemma_step_model_preserves_config st.cs_model ev (Drain.next st).cs_model;
    J.append_event st (Drain.next st) ev
  | _ -> false_elim ()

private let finish (st mid after:CS.connection_state) (r:CT.client_buffer_response) (input onw nw oa app:B.bytes)
  : Lemma (requires R.connection_state_consistent st /\ new_receipt st after /\
      CT.coalesced_network_bytes_end_to_end_correct st mid r input onw nw oa app /\ DR.completed mid after)
    (ensures R.connection_state_consistent after /\ current after) =
  middle st mid r input onw nw oa app;
  Drain.generates mid [] 1;
  G.completed (G.concrete 16640) mid after (G.native_gate mid);
  assert (after == Drain.next mid);
  J.reachable mid;
  match J.journal mid with
  | Some (_,None) -> drain mid
  | Some (_,Some _) ->
    assert (accepted mid);
    (match TLS13.Impl.Client.pending_prefix mid with
    | None -> () | Some (m,n) ->
      match m with | TLS13.Messages.Certificate _ | TLS13.Messages.CertificateVerify _ | TLS13.Messages.Finished _ | _ -> ())
  | None -> false_elim ()

let network (st after:CS.connection_state) (r:CT.client_buffer_response) (input onw nw oa app:B.bytes)
  : Lemma (requires R.connection_state_consistent st /\ new_receipt st after /\ DR.network st after r input onw nw oa app)
    (ensures R.connection_state_consistent after /\ current after /\
      after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified) =
  eliminate exists mid. CT.coalesced_network_bytes_end_to_end_correct st mid r input onw nw oa app /\
    TLS13.Impl.Client.coalesced_execution st mid r input onw nw oa app /\ DR.completed mid after
  with (finish st mid after r input onw nw oa app)
