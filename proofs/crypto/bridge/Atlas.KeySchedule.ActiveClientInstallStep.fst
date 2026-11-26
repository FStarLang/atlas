module Atlas.KeySchedule.ActiveClientInstallStep

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module DS = TLS13.Impl.Client.Driver.State
module HL = TLS13.Impl.Handle.Local
module K = TLS13.Keys
module Clock = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module Native = Atlas.KeySchedule.ClientKeyInstallation

let kind (e:CS.traffic_epoch) (d:CS.traffic_direction) = match e,d with
  | CS.TrafficHandshake,CS.TrafficWrite -> CT.LocalInstallClientHandshakeTrafficKeys
  | CS.TrafficHandshake,CS.TrafficRead -> CT.LocalInstallServerHandshakeTrafficKeys
  | CS.TrafficApplication,CS.TrafficWrite -> CT.LocalInstallClientApplicationTrafficKeys
  | CS.TrafficApplication,CS.TrafficRead -> CT.LocalInstallServerApplicationTrafficKeys

let action e d = {CT.next_local_ready=true; next_local_kind=kind e d; next_local_payload=CT.LocalPayloadNone}

let install (st:CS.connection_state) (e:CS.traffic_epoch) (d:CS.traffic_direction)
  (n:nat{C.local_action_enabled st n 0 (kind e d)}) : GTot CS.traffic_key_install =
  let hs = st.cs_model.model_handshake in let th = TLS13.Transcript.hash hs.hs_transcript in
  let ts = match e,d with
    | CS.TrafficHandshake,CS.TrafficWrite -> K.client_handshake_traffic_secret (Some?.v hs.hs_keys.ks_handshake_secret) th
    | CS.TrafficHandshake,CS.TrafficRead -> K.server_handshake_traffic_secret (Some?.v hs.hs_keys.ks_handshake_secret) th
    | CS.TrafficApplication,CS.TrafficWrite -> K.client_application_traffic_secret (Some?.v hs.hs_keys.ks_master_secret) th
    | CS.TrafficApplication,CS.TrafficRead -> K.server_application_traffic_secret (Some?.v hs.hs_keys.ks_master_secret) th in
  {CS.install_epoch=e; install_direction=d; install_material=CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs) ts}

private let selected (st:CS.connection_state) (e:CS.traffic_epoch) (d:CS.traffic_direction)
  (n:nat{C.local_action_enabled st n 0 (kind e d)})
  : Lemma (C.next_local_action_exact st n 0 (action e d) /\
    CS.legal_event st.cs_model (CS.ConnLocalEvent (CS.LocalInstallTrafficKeys (install st e d n)))) =
  let one (k:CT.local_event_kind) : Lemma (C.local_action_enabled st n 0 k ==> k == kind e d) =
    match k with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
    | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
    | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
    | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
    | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
    | CT.LocalFail | CT.LocalProcessPendingHandshake ->
      (match e,d with | CS.TrafficHandshake,CS.TrafficWrite | CS.TrafficHandshake,CS.TrafficRead
       | CS.TrafficApplication,CS.TrafficWrite | CS.TrafficApplication,CS.TrafficRead -> ()) in
  FStar.Classical.forall_intro one;
  let m = st.cs_model in let keys = m.model_handshake.hs_keys in
  match e,d with
  | CS.TrafficHandshake,CS.TrafficWrite -> CM.lemma_client_handshake_traffic_install_legal m (Some?.v keys.ks_handshake_secret)
  | CS.TrafficHandshake,CS.TrafficRead -> CM.lemma_server_handshake_traffic_install_legal m (Some?.v keys.ks_handshake_secret)
  | CS.TrafficApplication,CS.TrafficWrite -> CM.lemma_client_application_traffic_install_legal m (Some?.v keys.ks_master_secret)
  | CS.TrafficApplication,CS.TrafficRead -> CM.lemma_server_application_traffic_install_legal m (Some?.v keys.ks_master_secret)

let step (st:CS.connection_state) (e:CS.traffic_epoch) (d:CS.traffic_direction) (h:RT.trace)
  (network:B.bytes{C.local_action_enabled st (B.length network) 0 (kind e d)}) : GTot H.step =
  let resp = {CT.status=CT.StepOk;network_out_len=0sz;app_out_len=0sz} in
  let res = {DS.ready_local_action=action e d; ready_local_processed=true;ready_local_resp=resp;ready_local_written=0sz} in
  {H.before=st;after=CM.installed_traffic_keys_state st (install st e d (B.length network));
   history=h;final_history=h;action=H.Local res network B.empty}

let generates (st:CS.connection_state{R.connection_state_consistent st}) (e:CS.traffic_epoch) (d:CS.traffic_direction)
  (h:RT.trace) (network:B.bytes{C.local_action_enabled st (B.length network) 0 (kind e d)}) (fuel:pos)
  : Lemma (let s = step st e d h network in H.valid s /\ R.connection_state_consistent s.after /\
    s.after.cs_wire_log == st.cs_wire_log /\ Clock.advance (Clock.Tick fuel) s == Some (Clock.Drain fuel) /\
    J.exact st /\ J.exact s.after /\ Q.new_milestones s == []) =
  let n = B.length network in let i = install st e d n in
  let s = step st e d h network in let H.Local res _ _ = s.action in
  let resp = res.ready_local_resp in let k = kind e d in
  let ev = CS.ConnLocalEvent (CS.LocalInstallTrafficKeys i) in
  selected st e d n; CM.lemma_installed_traffic_keys_state_evolves st i;
  Atlas.KeySchedule.ActiveClientFinishedStep.unchanged_wire st s.after ev;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice network 0 0) B.empty;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice B.empty 0 0) B.empty;
  assert (CT.event_api_app_out ev == B.empty);
  assert (CT.legal_response_for_event st s.after resp ev B.empty B.empty network B.empty);
  introduce exists a sent recv. CT.legal_response_for_event st s.after resp a sent recv network B.empty
    with ev B.empty B.empty and ();
  (match e,d with
   | CS.TrafficHandshake,CS.TrafficWrite | CS.TrafficHandshake,CS.TrafficRead
   | CS.TrafficApplication,CS.TrafficWrite | CS.TrafficApplication,CS.TrafficRead ->
     assert (CT.legal_local_response st s.after resp k B.empty ev B.empty B.empty network B.empty);
     assert (HL.installation_ready st e);
     assert (TLS13.Impl.Client.HandshakeTrace.Workflow.entry_active st);
     introduce exists mat. s.after == CM.installed_traffic_keys_state st
       {CS.install_epoch=e;install_direction=d;install_material=mat} with i.install_material and ();
     assert (HL.local_event_trace h st s.after k resp h));
  introduce exists a sent recv. CT.legal_local_response st s.after resp k B.empty a sent recv network B.empty
    with ev B.empty B.empty and ();
  CT.lemma_local_event_step_correct_end_to_end st s.after resp k B.empty network B.empty;
  TLS13.Impl.Client.StartPreservation.local st s.after resp k B.empty network B.empty;
  AT.from_payload st s.after res B.empty network B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (H.valid s);
  assert (H.write_complete s.action);
  assert (Clock.advance (Clock.Tick fuel) s == Some (Clock.Drain fuel));
  J.reachable st; J.reachable s.after; J.append_event st s.after ev;
  match J.journal st with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()

let actual (s:H.step{H.valid s /\ R.connection_state_consistent s.before})
  (e:CS.traffic_epoch) (d:CS.traffic_direction) (fuel:pos)
  : Lemma (requires (match s.action with | H.Local _ net _ -> C.local_action_enabled s.before (B.length net) 0 (kind e d)
    | _ -> False))
    (ensures (match s.action with | H.Local _ net _ ->
      let generated = step s.before e d s.history net in
      s.after == generated.after /\ s.final_history == generated.final_history /\
      Clock.advance (Clock.Tick fuel) s == Some (Clock.Drain fuel) /\
      H.step_sent B.empty s.action == B.empty /\ H.step_received B.empty s.action == B.empty /\
      J.exact s.before /\ J.exact s.after /\ Q.new_milestones s == []
    | _ -> False)) =
  match s.action with
  | H.Local res net _ ->
    let n = B.length net in selected s.before e d n;
    assert (Native.kind s == kind e d);
    (match e,d with | CS.TrafficHandshake,CS.TrafficWrite | CS.TrafficHandshake,CS.TrafficRead
     | CS.TrafficApplication,CS.TrafficWrite | CS.TrafficApplication,CS.TrafficRead ->
       assert (Native.installation (Native.kind s)));
    Native.succeeds s;
    let i = Native.recorded s in
    Atlas.KeySchedule.ClientInstallationPrefix.legal_material s.before i;
    (match e,d with | CS.TrafficHandshake,CS.TrafficWrite | CS.TrafficHandshake,CS.TrafficRead
     | CS.TrafficApplication,CS.TrafficWrite | CS.TrafficApplication,CS.TrafficRead ->
       assert (i.install_epoch == e /\ i.install_direction == d);
       assert (i == install s.before e d n);
       assert (TLS13.Impl.Client.HandshakeTrace.Workflow.entry_active s.before));
    generates s.before e d s.history net fuel;
    FStar.Seq.lemma_eq_intro (Common.ProtocolImplementation.output_prefix net 0sz) B.empty;
    FStar.Seq.append_empty_r B.empty
  | _ -> false_elim ()
