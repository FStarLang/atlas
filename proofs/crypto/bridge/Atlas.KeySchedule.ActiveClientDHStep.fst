module Atlas.KeySchedule.ActiveClientDHStep

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CM = TLS13.Impl.ConnectionState.Model
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module DS = TLS13.Impl.Client.Driver.State
module HL = TLS13.Impl.Handle.Local
module K = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module P = Atlas.KeySchedule.ClientDerivationPrefix

let enabled (st:CS.connection_state) =
  let h = st.cs_model.model_handshake in
  P.pending st /\ h.hs_keys.ks_shared_secret == None /\
  (match h.hs_start,h.hs_server_hello with
   | Some start,Some sh -> CS.handshake_start_key_share_consistent start /\
     (None? (CS.server_hello_kex sh) ==> None? start.CS.start_client_hybrid_private)
   | _ -> False)

let shared (f:X.functions) (st:CS.connection_state{enabled st}) : GTot (option C.kex_shared_secret) =
  let h = st.cs_model.model_handshake in
  // A ServerHello without a usable share leaves nothing to derive: the
  // native step fails (client_dh_derivable is false).
  match CS.server_hello_kex (Some?.v h.hs_server_hello) with
  | None -> None
  | Some (|g,peer|) ->
  match CS.start_kex_private (Some?.v h.hs_start) g with
  | None -> None
  | Some seed -> if g = C.KexX25519 then f.shared seed peer else C.p256_shared seed peer

let result (st:CS.connection_state) (v:option C.x25519_shared_secret) =
  match v with
  | Some secret -> CT.StepOk, CM.derived_shared_secret_state st secret
  | None -> CT.IllegalTransition, CM.local_fail_state st CM.tls_unexpected_message_error

let action = {CT.next_local_ready=true; next_local_kind=CT.LocalDeriveSharedSecret; next_local_payload=CT.LocalPayloadNone}

let step (st:CS.connection_state) (v:option C.x25519_shared_secret) (h:RT.trace) (net:B.bytes) : GTot H.step =
  let code,after = result st v in
  let resp = {CT.status=code;network_out_len=0sz;app_out_len=0sz} in
  let res = {DS.ready_local_action=action;ready_local_processed=true;ready_local_resp=resp;ready_local_written=0sz} in
  {H.before=st;after;history=h;final_history=h;action=H.Local res net B.empty}

private let decision (f:X.functions{X.realizes f}) (st:CS.connection_state{enabled st})
  : Lemma ((Some? (shared f st) <==> TLS13.Impl.ConnectionState.LocalHandshake.client_dh_derivable st) /\
    (match shared f st with | None -> True | Some v ->
      CS.legal_event st.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret v)))) =
  let h = st.cs_model.model_handshake in let start = Some?.v h.hs_start in
  match CS.server_hello_kex (Some?.v h.hs_server_hello) with | None -> () | Some (|g,peer|) ->
  match CS.start_kex_private start g with
  | None -> ()
  | Some seed ->
    CS.lemma_start_kex_public_from_private start g;
    C.lemma_widen_secret (C.kex_shared g seed peer);
    (match g with | C.KexX25519 -> (match f.shared seed peer with | None | Some _ -> ())
     | C.KexP256 -> (match C.p256_shared seed peer with | None | Some _ -> ()))

private let legal (st after:CS.connection_state) (resp:CT.client_response) (net:B.bytes) (ev:CS.conn_event)
  : Lemma (requires CS.legal_connection_delta st {CS.delta_event=ev; delta_raw_sent=B.empty; delta_raw_received=B.empty} after /\
    resp.network_out_len == 0sz /\ resp.app_out_len == 0sz /\
    (match ev with | CS.ConnLocalEvent (CS.LocalDeriveSharedSecret _) -> resp.status == CT.StepOk
     | CS.ConnLocalEvent (CS.LocalFail err) -> resp.status == CT.IllegalTransition /\ err == CM.tls_unexpected_message_error
     | _ -> False))
    (ensures CT.local_event_end_to_end_correct st after resp CT.LocalDeriveSharedSecret B.empty net B.empty) =
  let k = CT.LocalDeriveSharedSecret in
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice net 0 0) B.empty;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice B.empty 0 0) B.empty;
  (match ev with | CS.ConnLocalEvent (CS.LocalDeriveSharedSecret _) | CS.ConnLocalEvent (CS.LocalFail _) ->
    assert (CT.event_api_app_out ev == B.empty) | _ -> false_elim ());
  assert (CT.legal_response_for_event st after resp ev B.empty B.empty net B.empty);
  introduce exists a sent recv. CT.legal_response_for_event st after resp a sent recv net B.empty
    with ev B.empty B.empty and ();
  (match ev with
   | CS.ConnLocalEvent (CS.LocalDeriveSharedSecret _) ->
     introduce exists a sent recv. CT.legal_local_response st after resp k B.empty a sent recv net B.empty
       with ev B.empty B.empty and ()
   | CS.ConnLocalEvent (CS.LocalFail _) -> assert (CT.unexpected_message_response st after resp net B.empty)
   | _ -> false_elim ());
  CT.lemma_local_event_step_correct_end_to_end st after resp k B.empty net B.empty

private let executed (st after:CS.connection_state) (resp:CT.client_response) (n:nat)
  (key:C.kex_shared_secret_any)
  : Lemma (requires resp.network_out_len == 0sz /\ resp.app_out_len == 0sz /\ resp.status == CT.StepOk /\
    after == CM.derived_shared_secret_state st key /\
    CS.legal_event st.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret key)))
    (ensures HL.local_execution_result st after CT.LocalDeriveSharedSecret resp n) =
  introduce exists (secret:C.kex_shared_secret_any). after == CM.derived_shared_secret_state st secret /\
    CS.legal_event st.cs_model (CS.ConnLocalEvent (CS.LocalDeriveSharedSecret secret)) with key and ()

let generates (f:X.functions{X.realizes f}) (st:CS.connection_state{R.connection_state_consistent st /\ enabled st})
  (h:RT.trace) (net:B.bytes) (fuel:pos)
  : Lemma (let v = shared f st in let s = step st v h net in H.valid s /\ R.connection_state_consistent s.after /\
    s.after.cs_wire_log == st.cs_wire_log /\ K.advance (K.Tick fuel) s ==
      Some (if Some? v then K.Drain fuel else K.Stop DS.DriverWorkflowStepFailed) /\
    J.exact st /\ J.exact s.after /\ Q.new_milestones s == []) =
  let k = CT.LocalDeriveSharedSecret in
  let one (other:CT.local_event_kind) : Lemma (Client.local_action_enabled st (B.length net) 0 other ==> other == k) =
    match other with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
    | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
    | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
    | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
    | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
    | CT.LocalFail | CT.LocalProcessPendingHandshake -> () in
  FStar.Classical.forall_intro one;
  assert (Client.next_local_action_exact st (B.length net) 0 action);
  decision f st;
  let v = shared f st in let s = step st v h net in let H.Local res _ _ = s.action in
  let resp = res.ready_local_resp in
  let ev = match v with
    | None -> CM.lemma_local_fail_state_evolves st CM.tls_unexpected_message_error;
      CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error)
    | Some key -> CM.lemma_derived_shared_secret_state_evolves st key;
      CS.ConnLocalEvent (CS.LocalDeriveSharedSecret key) in
  Atlas.KeySchedule.ActiveClientFinishedStep.unchanged_wire st s.after ev;
  assert (resp.network_out_len == 0sz /\ resp.app_out_len == 0sz);
  (match v with
   | Some key ->
     legal st s.after resp net ev;
     executed st s.after resp (B.length net) key
   | None -> legal st s.after resp net ev;
     assert (HL.local_execution_result st s.after k resp (B.length net)));
  TLS13.Impl.Client.StartPreservation.local st s.after resp k B.empty net B.empty;
  AT.from_payload st s.after res B.empty net B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (AT.internal_processed res);
  assert (AT.trace h st s.after res h);
  assert (H.valid s);
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.entry_active st);
  assert (H.write_complete s.action);
  assert (resp.status == fst (result st v));
  (match v with | Some _ | None -> assert (K.advance (K.Tick fuel) s ==
    Some (if Some? v then K.Drain fuel else K.Stop DS.DriverWorkflowStepFailed)));
  J.reachable st; J.reachable s.after; J.append_event st s.after ev;
  match v with | Some _ | None ->
    (match J.journal st with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ())

let actual (f:X.functions{X.realizes f}) (s:H.step{H.valid s /\ H.Local? s.action /\ enabled s.before})
  : Lemma (let v = shared f s.before in s.after == snd (result s.before v) /\
    H.continuing s.action == Some? v /\ s.final_history == s.history /\ H.write_complete s.action) =
  let st = s.before in let h = st.cs_model.model_handshake in
  let sh = Some?.v h.hs_server_hello in let start = Some?.v h.hs_start in
  decision f st;
  if Some? (shared f st) then P.succeeds s;
  match CS.server_hello_kex sh with | None -> (match P.selected s with | None | Some _ -> ()) | Some (|g,peer|) ->
  match P.selected s with
  | None -> ()
  | Some key ->
    let seed = Some?.v (CS.start_kex_private start g) in
    assert (C.widen_secret (C.kex_shared g seed peer) == Some key);
    C.lemma_widen_secret (C.kex_shared g seed peer);
    match g with | C.KexX25519 | C.KexP256 -> ()
