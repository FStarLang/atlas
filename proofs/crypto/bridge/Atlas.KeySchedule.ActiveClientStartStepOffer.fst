module Atlas.KeySchedule.ActiveClientStartStepOffer

(* The startup step of [ActiveClientStartStep] for the offer of either build
   (classical: three draws; hybrid: three draws and the 96-byte hybrid seed). *)

module S = Atlas.KeySchedule.ActiveClientStartOffer
module A = Atlas.KeySchedule.ActiveClientStart
module Old = Atlas.KeySchedule.ActiveClientStartStep
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module R = TLS13.Spec.StateMachine.Reachability
module Q = TLS13.Impl.ConnectionState.Queries
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module W = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module HL = TLS13.Impl.Handle.Local
module J = Atlas.KeySchedule.ActiveClientJournal
module Mil = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module L = FStar.List.Tot
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module D = SSProve.Distribution

let action = {CT.next_local_ready=true;next_local_kind=CT.LocalStartHandshake;next_local_payload=CT.LocalPayloadNone}

private let no_signature (before:CS.connection_state) (res:DS.ready_local_action_result{res.ready_local_action == action})
  : Lemma (AT.signature_checked before res) =
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (res.ready_local_action.next_local_kind <> CT.LocalVerifyCertificateSignature)

let step (x:X.functions) (p:Hello.p256_public_function) (before:CS.connection_state) (h:RT.trace)
  (r sk:S.draw) (aux:S.draw) (hy:S.hybrid_draw) (network:B.bytes) : H.step =
  let after,resp = S.result x p before r sk aux hy in
  let result = {DS.ready_local_action=action;ready_local_processed=true;ready_local_resp=resp;ready_local_written=0sz} in
  {H.before=before;after;history=h;final_history=L.append h (S.samples r sk aux hy);
   action=H.Local result network B.empty}

private let enabled (before:CS.connection_state{Q.client_start_ready before}) (len:nat)
  : Lemma (C.next_local_action_exact before len 0 action) =
  let one (k:CT.local_event_kind) : Lemma (C.local_action_enabled before len 0 k ==> k == CT.LocalStartHandshake) =
    match k with
    | CT.LocalStartHandshake | CT.LocalDeriveSharedSecret | CT.LocalInstallClientHandshakeTrafficKeys
    | CT.LocalInstallServerHandshakeTrafficKeys | CT.LocalInstallClientApplicationTrafficKeys
    | CT.LocalInstallServerApplicationTrafficKeys | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature
    | CT.LocalVerifyFinished | CT.LocalDeliverApplicationData | CT.LocalSendClientHello | CT.LocalSendClientFinished
    | CT.LocalSendApplicationData | CT.LocalSendKeyUpdate | CT.LocalSendKeyUpdateRequested | CT.LocalSendCloseNotify
    | CT.LocalFail | CT.LocalProcessPendingHandshake -> () in
  FStar.Classical.forall_intro one

private let legal (before after:CS.connection_state) (resp:CT.client_response)
  (ev:CS.conn_event) (network:B.bytes) : Lemma
  (requires resp.network_out_len == 0sz /\ resp.app_out_len == 0sz /\
    CS.legal_connection_delta before {CS.delta_event=ev;delta_raw_sent=B.empty;delta_raw_received=B.empty} after /\
    (match ev with
      | CS.ConnLocalEvent (CS.LocalStartHandshake _) -> resp.status == CT.StepOk
      | CS.ConnLocalEvent (CS.LocalFail err) -> err == CM.tls_unexpected_message_error /\ resp.status == CT.IllegalTransition
      | _ -> False))
  (ensures CT.local_event_end_to_end_correct before after resp CT.LocalStartHandshake B.empty network B.empty) =
  let kind = CT.LocalStartHandshake in
  FStar.Seq.lemma_eq_elim (CT.response_network_out resp network) B.empty;
  assert (CT.legal_response_for_event before after resp ev B.empty B.empty network B.empty);
  introduce exists e s r. CT.legal_response_for_event before after resp e s r network B.empty
    with ev B.empty B.empty and ();
  (match ev with
   | CS.ConnLocalEvent (CS.LocalStartHandshake _) ->
     introduce exists e s r. CT.legal_local_response before after resp kind B.empty e s r network B.empty
       with ev B.empty B.empty and ()
   | CS.ConnLocalEvent (CS.LocalFail _) -> ()
   | _ -> false_elim ());
  CT.lemma_local_event_step_correct_end_to_end before after resp kind B.empty network B.empty

let generates (x:X.functions{X.realizes x}) (p:Hello.p256_public_function{Hello.realizes_p256 p})
  (before:CS.connection_state{R.connection_state_consistent before /\ Q.client_start_ready before})
  (h:RT.trace) (r sk:S.draw) (aux:S.draw) (hy:S.hybrid_draw) (network:B.bytes)
  (fuel:pos) (available cap:nat) : Lemma
  (let s = step x p before h r sk aux hy network in let pc,q = S.issue x p before fuel available cap r sk aux hy in
   H.valid s /\ H.write_complete s.action /\ K.advance (K.Tick fuel) s == Some pc /\ s.after == q.local' /\
   (J.exact before ==> J.exact s.after /\ Mil.new_milestones s == q.milestones) /\
   q.draws == RT.public_history (S.samples r sk aux hy) /\ q.consumed == 0 /\ q.emitted == B.empty) =
  let s = step x p before h r sk aux hy network in let after,resp = S.result x p before r sk aux hy in
  let ds = S.samples r sk aux hy in
  enabled before (B.length network); S.response x p before r sk aux hy;
  let ev = match r,sk,aux,S.filler hy with
    | Some a,Some b,Some c,Some d ->
      let start = S.start x p before.cs_model.model_config a b c d in
      CM.lemma_started_handshake_state_evolves before start;
      CS.ConnLocalEvent (CS.LocalStartHandshake start)
    | _,_,_,_ -> CM.lemma_local_fail_state_evolves before CM.tls_unexpected_message_error;
      CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error) in
  legal before after resp ev network;
  introduce exists draws. s.final_history == L.append h draws /\ HL.startup_response before after resp draws with ds and ();
  let res = {DS.ready_local_action=action;ready_local_processed=true;ready_local_resp=resp;ready_local_written=0sz} in
  assert (s.action == H.Local res network B.empty);
  assert (HL.local_execution_result before after CT.LocalStartHandshake resp (B.length network));
  AT.from_payload before after res B.empty network B.empty;
  assert (s.before == before /\ s.after == after /\ s.history == h);
  no_signature before res;
  assert (AT.trace h before after res s.final_history);
  assert (H.valid s);
  assert (W.entry_active before);
  assert (H.write_complete s.action);
  let pc,q = S.issue x p before fuel available cap r sk aux hy in
  if resp.status = CT.StepOk then assert (pc == K.Drain fuel)
  else assert (pc == K.Stop DS.DriverWorkflowStepFailed);
  assert (K.advance (K.Tick fuel) s == Some pc);
  J.reachable after;
  if J.exact before then (
    J.append_event before after ev;
    match J.journal before with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ())

let witnessed (before:CS.connection_state) (h:RT.trace) (fuel:pos) (#available #cap:nat)
  (out:K.cursor & N.quantum CS.connection_state N.Client available cap) : prop =
  let pc,q = out in
  exists (s:H.step) ds. H.valid s /\ H.write_complete s.action /\ s.before == before /\ s.history == h /\
    s.after == q.local' /\ K.advance (K.Tick fuel) s == Some pc /\
    s.final_history == L.append h ds /\ q.draws == RT.public_history ds /\
    R.connection_state_consistent s.after /\ s.after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
    q.outcome == K.public_status pc /\ q.attempts == [] /\
    J.exact before /\ J.exact s.after /\ Mil.new_milestones s == q.milestones /\
    q.consumed == 0 /\ q.emitted == B.empty

let per_draw (x:X.functions{X.realizes x})
  (p:Hello.p256_public_function{Hello.realizes_p256 p}) (before:CS.connection_state{
    R.connection_state_consistent before /\ Q.client_start_ready before})
  (h:RT.trace) (network:B.bytes) (fuel:pos) (available cap:nat) (r sk aux:S.draw) (hy:S.hybrid_draw)
  : Lemma (witnessed before h fuel (S.issue x p before fuel available cap r sk aux hy)) =
    generates x p before h r sk aux hy network fuel available cap;
    J.reachable before;
    let s = step x p before h r sk aux hy network in let ds = S.samples r sk aux hy in
    let pc,q = S.issue x p before fuel available cap r sk aux hy in
    FStar.Seq.append_empty_r before.cs_wire_log.raw_received;
    (match r,sk,aux,S.filler hy with
     | Some a,Some b,Some c,Some d -> S.response x p before r sk aux hy;
       CM.lemma_started_handshake_state_evolves before (S.start x p before.cs_model.model_config a b c d)
     | _,_,_,_ -> CM.lemma_local_fail_state_evolves before CM.tls_unexpected_message_error);
    introduce exists (a:H.step) t. H.valid a /\ H.write_complete a.action /\ a.before == before /\ a.history == h /\
      a.after == q.local' /\ K.advance (K.Tick fuel) a == Some pc /\
      a.final_history == L.append h t /\ q.draws == RT.public_history t /\
      R.connection_state_consistent a.after /\ a.after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
      q.outcome == K.public_status pc /\ q.attempts == [] /\
      J.exact before /\ J.exact a.after /\ Mil.new_milestones a == q.milestones /\
      q.consumed == 0 /\ q.emitted == B.empty with s ds and ()

let sampled (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (x:X.functions{X.realizes x})
  (p:Hello.p256_public_function{Hello.realizes_p256 p}) (before:CS.connection_state{
    R.connection_state_consistent before /\ Q.client_start_ready before})
  (h:RT.trace) (network:B.bytes) (fuel:pos) (available cap:nat)
  : Lemma (D.supported (S.run policy (RT.public_history h) x p before fuel available cap) (witnessed before h fuel)) =
  let one (o:Sampling.outcome) : Lemma (witnessed before h fuel (S.emit x p before fuel available cap o)) =
    let r,sk,aux,hy = S.unpack o in per_draw x p before h network fuel available cap r sk aux hy in
  FStar.Classical.forall_intro one;
  D.supported_all (A.sample policy (RT.public_history h))
    (fun o -> witnessed before h fuel (S.emit x p before fuel available cap o));
  D.supported_map (A.sample policy (RT.public_history h)) (S.emit x p before fuel available cap) (witnessed before h fuel)

let actual (x:X.functions{X.realizes x}) (p:Hello.p256_public_function{Hello.realizes_p256 p})
  (s:H.step{H.valid s /\ H.Local? s.action /\ Q.client_start_ready s.before /\
    R.connection_state_consistent s.before})
  (fuel:pos) (available cap:nat)
  : Ghost Sampling.outcome (requires True) (ensures fun o ->
    let pc,q = S.emit x p s.before fuel available cap o in
    s.final_history == L.append s.history o.draws /\ q.draws == RT.public_history o.draws /\
    s.after == q.local' /\ K.advance (K.Tick fuel) s == Some pc /\ H.write_complete s.action /\
    J.exact s.before /\ J.exact s.after /\ Mil.new_milestones s == q.milestones /\
    q.emitted == H.step_sent B.empty s.action /\ q.consumed == B.length (H.step_received B.empty s.action)) =
  let o = Sampling.actual s in
  let r,sk,aux,hy = S.unpack o in
  let ds = Atlas.KeySchedule.ClientStartup.actual s in
  FStar.List.Tot.Properties.append_injective s.history s.history o.draws ds;
  match s.action with
  | H.Local local network _ ->
    S.unique x p s.before s.after local.ready_local_resp r sk aux hy;
    generates x p s.before s.history r sk aux hy network fuel available cap;
    J.reachable s.before;
    assert (W.entry_active s.before);
    FStar.Seq.lemma_eq_elim (H.step_sent B.empty s.action) B.empty;
    o
  | _ -> false_elim ()

(* In the classical build the step and the run coincide with [ActiveClientStartStep]. *)
let step_classical (x:X.functions) (p:Hello.p256_public_function) (before:CS.connection_state) (h:RT.trace)
  (r sk:S.draw) (aux:S.draw{not TLS13.KEX.client_offers_hybrid}) (hy:S.hybrid_draw) (network:B.bytes)
  : Lemma (step x p before h r sk aux hy network == Old.step x p before h r sk aux network) =
  S.result_classical x p before r sk aux hy
