module Atlas.KeySchedule.ActiveClientFinishedStep

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CM = TLS13.Impl.ConnectionState.Model
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module HL = TLS13.Impl.Handle.Local
module K = Atlas.KeySchedule.ActiveClientClock
module RT = TLS13.Crypto.RandomTrace
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module M = Atlas.KeySchedule.ActiveClientMilestone

let action = {CT.next_local_ready=true; next_local_kind=CT.LocalVerifyFinished;
              next_local_payload=CT.LocalPayloadNone}

let step (st:CS.connection_state) (history:RT.trace) (network:B.bytes) : GTot H.step =
  let status,after = HL.server_finished_result st in
  let resp = {CT.status=status; network_out_len=0sz; app_out_len=0sz} in
  let result = {DS.ready_local_action=action; ready_local_processed=true;
                ready_local_resp=resp; ready_local_written=0sz} in
  {H.before=st; after; history; final_history=history; action=H.Local result network B.empty}

private let legal (st after:CS.connection_state) (resp:CT.client_response)
  (network:B.bytes) (ev:CS.conn_event)
  : Lemma (requires CS.legal_connection_delta st {CS.delta_event=ev; delta_raw_sent=B.empty;
      delta_raw_received=B.empty} after /\ resp.network_out_len == 0sz /\ resp.app_out_len == 0sz /\
      (match ev with
       | CS.ConnLocalEvent (CS.LocalVerifyFinished _) -> resp.status == CT.StepOk
       | CS.ConnLocalEvent (CS.LocalFail err) -> resp.status == CT.ConnectionFailed /\ err == CM.tls_bad_finished_error
       | _ -> False))
    (ensures CT.local_event_end_to_end_correct st after resp CT.LocalVerifyFinished B.empty network B.empty) =
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice network 0 0) B.empty;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice B.empty 0 0) B.empty;
  (match ev with
   | CS.ConnLocalEvent (CS.LocalVerifyFinished _) -> assert (CT.event_api_app_out ev == B.empty)
   | CS.ConnLocalEvent (CS.LocalFail _) -> assert (CT.event_api_app_out ev == B.empty)
   | _ -> false_elim ());
  assert (CT.legal_response_for_event st after resp ev B.empty B.empty network B.empty);
  introduce exists e sent recv. CT.legal_response_for_event st after resp e sent recv network B.empty
    with ev B.empty B.empty and ();
  (match ev with
   | CS.ConnLocalEvent (CS.LocalVerifyFinished _) ->
     introduce exists e sent recv. CT.legal_local_response st after resp CT.LocalVerifyFinished
       B.empty e sent recv network B.empty with ev B.empty B.empty and ()
   | CS.ConnLocalEvent (CS.LocalFail _) -> assert (CT.bad_finished_response st after resp network B.empty)
   | _ -> false_elim ());
  CT.lemma_local_event_step_correct_end_to_end st after resp CT.LocalVerifyFinished B.empty network B.empty

let unchanged_wire (st after:CS.connection_state) (ev:CS.conn_event)
  : Lemma (requires CS.legal_connection_delta st {CS.delta_event=ev; delta_raw_sent=B.empty;
      delta_raw_received=B.empty} after)
    (ensures after.cs_wire_log == st.cs_wire_log) =
  FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r st.cs_wire_log.raw_sent;
  FStar.Seq.append_empty_r st.cs_wire_log.raw_received;
  assert (after.cs_wire_log.raw_received == st.cs_wire_log.raw_received);
  assert (after.cs_wire_log.raw_sent == st.cs_wire_log.raw_sent);
  match after.cs_wire_log, st.cs_wire_log with
  | {TLS13.ConnectionLog.raw_sent=_}, {TLS13.ConnectionLog.raw_sent=_} -> ()

let generates (st:CS.connection_state{R.connection_state_consistent st}) (history:RT.trace)
  (network:B.bytes{C.local_action_enabled st (B.length network) 0 CT.LocalVerifyFinished})
  (fuel:pos) : Lemma
  (let s = step st history network in
   H.valid s /\ R.connection_state_consistent s.after /\
   s.before.cs_wire_log == s.after.cs_wire_log /\ s.final_history == history /\
   K.advance (K.Tick fuel) s ==
     Some (if fst (HL.server_finished_result st) = CT.StepOk then K.Drain fuel
           else K.Stop DS.DriverWorkflowStepFailed)) =
  let one (k:CT.local_event_kind) : Lemma
    (C.local_action_enabled st (B.length network) 0 k ==> k == CT.LocalVerifyFinished) =
    match k with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
    | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
    | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
    | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
    | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
    | CT.LocalFail | CT.LocalProcessPendingHandshake -> () in
  FStar.Classical.forall_intro one;
  assert (C.next_local_action_exact st (B.length network) 0 action);
  let s = step st history network in
  let H.Local res _ _ = s.action in
  let resp = res.ready_local_resp in
  let hs = st.cs_model.model_handshake in
  let fin = Some?.v hs.hs_server_finished in
  let key = Some?.v hs.hs_keys.ks_server_handshake_traffic in
  let ev = if TLS13.Handshake.Spec.verify_finished key.traffic_secret
                (TLS13.Transcript.hash hs.hs_transcript) fin then (
      CM.lemma_verified_server_finished_state_evolves st fin;
      CS.ConnLocalEvent (CS.LocalVerifyFinished fin))
    else (CM.lemma_local_fail_state_evolves st CM.tls_bad_finished_error;
      CS.ConnLocalEvent (CS.LocalFail CM.tls_bad_finished_error)) in
  assert (CS.legal_connection_delta st {CS.delta_event=ev; delta_raw_sent=B.empty;
    delta_raw_received=B.empty} s.after);
  unchanged_wire st s.after ev;
  legal st s.after resp network ev;
  TLS13.Impl.Client.StartPreservation.local st s.after resp CT.LocalVerifyFinished B.empty network B.empty;
  AT.from_payload st s.after res B.empty network B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (AT.internal_processed res);
  assert (AT.trace history st s.after res history);
  assert (H.valid s);
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.entry_active st);
  assert (H.write_complete s.action);
  assert (resp.status == fst (HL.server_finished_result st))

let receipt (st:CS.connection_state{R.connection_state_consistent st}) (history:RT.trace)
  (network:B.bytes{C.local_action_enabled st (B.length network) 0 CT.LocalVerifyFinished})
  : Lemma
  (let s = step st history network in
   J.exact st /\ J.exact s.after /\
   (match J.journal st with
    | Some (_,None) ->
      (if fst (HL.server_finished_result st) = CT.StepOk then
         let hs = s.after.cs_model.model_handshake in
         Some? hs.hs_keys.ks_master_secret /\ Q.new_milestones s == [M.milestone hs]
       else Q.new_milestones s == [])
    | _ -> Q.new_milestones s == [])) =
  let s = step st history network in
  generates st history network 1;
  J.reachable st; J.reachable s.after;
  let hs = st.cs_model.model_handshake in
  let fin = Some?.v hs.hs_server_finished in
  let key = Some?.v hs.hs_keys.ks_server_handshake_traffic in
  if TLS13.Handshake.Spec.verify_finished key.traffic_secret (TLS13.Transcript.hash hs.hs_transcript) fin then (
    CM.lemma_verified_server_finished_state_evolves st fin;
    J.append_event st s.after (CS.ConnLocalEvent (CS.LocalVerifyFinished fin));
    match J.journal st with
    | Some (_,None) ->
      let _ = M.first s.after (FStar.List.Tot.length st.cs_event_log + 1) s.after.cs_model in ()
    | _ -> ())
  else (
    CM.lemma_local_fail_state_evolves st CM.tls_bad_finished_error;
    J.append_event st s.after (CS.ConnLocalEvent (CS.LocalFail CM.tls_bad_finished_error)))
