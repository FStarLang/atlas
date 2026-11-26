module Atlas.KeySchedule.ActiveClientChainStep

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
module K = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module X = TLS13.X509.Spec
module Guard = Atlas.KeySchedule.ActiveClientAuthReject

let checked (st:CS.connection_state) (capacity:nat) =
  match st.cs_model.model_handshake.hs_buffers.hb_certificate_leaf_der with
  | Some leaf -> B.length leaf <= capacity /\ AT.certificate_decision st (B.length leaf)
  | None -> False

let ready (st:CS.connection_state) (capacity network:nat)
  : Lemma (requires C.local_action_enabled st network 0 CT.LocalValidateCertificate /\ checked st capacity /\
      capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len)
    (ensures HL.validation_ready st) =
  let hs = st.cs_model.model_handshake in let cfg = st.cs_model.model_config in
  let entries = TLS13.Wire.Semantics.certificate_entries (Some?.v hs.hs_certificate) in
  let n = B.length (Some?.v hs.hs_buffers.hb_certificate_leaf_der) in
  let ok = TLS13.Impl.X509.Validate.validate_into_checked cfg.config_server_name
    cfg.config_validation_time.seconds_since_epoch cfg.config_trust_store.anchors entries n in
  assert ok

let step (st:CS.connection_state{HL.validation_ready st}) (h:RT.trace) (network:B.bytes) : GTot H.step =
  let peer = Some?.v (HL.validation_peer st) in
  let resp = {CT.status=CT.StepOk; network_out_len=0sz; app_out_len=0sz} in
  let local = {DS.ready_local_action=Guard.action Guard.Chain; ready_local_processed=true;
               ready_local_resp=resp; ready_local_written=0sz} in
  {H.before=st;after=CM.validated_certificate_state st peer;history=h;final_history=h;
   action=H.Local local network B.empty}

private let identity (st:CS.connection_state{HL.validation_ready st})
  : Lemma (let p = Some?.v (HL.validation_peer st) in p == CT.local_validation_peer st p.leaf_public_key) =
  let cfg = st.cs_model.model_config in
  let chain = TLS13.Wire.Semantics.certificate_entries (Some?.v st.cs_model.model_handshake.hs_certificate) in
  TLS13.X509.Spec.Def.validate_chain_def cfg.config_server_name cfg.config_validation_time cfg.config_trust_store chain;
  match chain with | [] -> false_elim () | _::_ -> ()

private let executed (st:CS.connection_state{HL.validation_ready st}) (resp:CT.client_response)
  (n:nat) (peer:X.peer_identity{HL.validation_peer st == Some peer})
  : Lemma (requires resp.network_out_len == 0sz /\ resp.app_out_len == 0sz /\ resp.status == CT.StepOk)
    (ensures HL.local_execution_result st (CM.validated_certificate_state st peer) CT.LocalValidateCertificate resp n) =
  let after = CM.validated_certificate_state st peer in
  introduce exists (p:X.peer_identity). HL.validation_peer st == Some p /\ after == CM.validated_certificate_state st p
    with peer and ()

private let workspace (st:CS.connection_state) (cap:nat{checked st cap})
  (local:DS.ready_local_action_result{local.ready_local_processed})
  : Lemma (AT.certificate_checked st local cap) =
  reveal_opaque (`%AT.certificate_checked) AT.certificate_checked;
  match st.cs_model.model_handshake.hs_buffers.hb_certificate_leaf_der with
  | Some _ -> () | None -> false_elim ()

let generates (st:CS.connection_state{R.connection_state_consistent st /\ HL.validation_ready st})
  (h:RT.trace) (network:B.bytes{C.local_action_enabled st (B.length network) 0 CT.LocalValidateCertificate})
  (capacity:nat{checked st capacity}) (fuel:pos)
  : Lemma (let s = step st h network in H.valid s /\ H.certificate_checks capacity [s] /\
    R.connection_state_consistent s.after /\ s.after.cs_wire_log == st.cs_wire_log /\
    K.advance (K.Tick fuel) s == Some (K.Drain fuel) /\ J.exact st /\ J.exact s.after /\ Q.new_milestones s == []) =
  Guard.selected Guard.Chain st network;
  let peer = Some?.v (HL.validation_peer st) in let payload = peer.leaf_public_key in
  let k = CT.LocalValidateCertificate in let ev = CS.ConnLocalEvent (CS.LocalValidateCertificate peer) in
  let s = step st h network in let H.Local local _ _ = s.action in let resp = local.ready_local_resp in
  identity st;
  CM.lemma_validated_certificate_state_evolves st peer;
  Atlas.KeySchedule.ActiveClientFinishedStep.unchanged_wire st s.after ev;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice network 0 0) B.empty;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice B.empty 0 0) B.empty;
  assert (CT.event_api_app_out ev == B.empty);
  assert (CT.legal_response_for_event st s.after resp ev B.empty B.empty network B.empty);
  introduce exists e sent recv. CT.legal_response_for_event st s.after resp e sent recv network B.empty
    with ev B.empty B.empty and ();
  introduce exists e sent recv. CT.legal_local_response st s.after resp k payload e sent recv network B.empty
    with ev B.empty B.empty and ();
  CT.lemma_local_event_step_correct_end_to_end st s.after resp k payload network B.empty;
  executed st resp (B.length network) peer;
  TLS13.Impl.Client.StartPreservation.local st s.after resp k payload network B.empty;
  AT.from_payload st s.after local payload network B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  workspace st capacity local;
  assert (H.certificate_checks capacity [s]);
  assert (H.valid s);
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.entry_active st);
  assert (H.write_complete s.action);
  assert (K.advance (K.Tick fuel) s == Some (K.Drain fuel));
  J.reachable st; J.reachable s.after; J.append_event st s.after ev;
  match J.journal st with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()

let actual (s:H.step{H.valid s}) (cap:nat{cap <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len})
  : Lemma (requires H.certificate_checks cap [s] /\ checked s.before cap /\
    (match s.action with | H.Local _ net _ -> C.local_action_enabled s.before (B.length net) 0 CT.LocalValidateCertificate
     | _ -> False))
    (ensures HL.validation_ready s.before /\ s.after == CM.validated_certificate_state s.before (Some?.v (HL.validation_peer s.before)) /\
      H.continuing s.action /\ H.write_complete s.action /\ s.final_history == s.history) =
  reveal_opaque (`%AT.certificate_checked) AT.certificate_checked;
  let st = s.before in
  match s.action with
  | H.Local local net app ->
    assert (local.ready_local_action.next_local_kind == CT.LocalValidateCertificate);
    assert (local.ready_local_processed);
    ready st cap (B.length net);
    assert (local.ready_local_resp.status == CT.StepOk);
    assert (local.ready_local_resp.network_out_len == 0sz);
    assert (FStar.SizeT.v local.ready_local_written <= FStar.SizeT.v local.ready_local_resp.network_out_len);
    Atlas.KeySchedule.ClientCertificate.zero_write local.ready_local_written local.ready_local_resp.network_out_len
  | _ -> false_elim ()
