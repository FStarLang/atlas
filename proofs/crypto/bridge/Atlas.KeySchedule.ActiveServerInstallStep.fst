module Atlas.KeySchedule.ActiveServerInstallStep

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module KP = Atlas.KeySchedule.ServerKeyInstallation
module Sch = TLS13.Impl.Server.Schedule
module ST = TLS13.Impl.Server.Types
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module H = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module B = TLS13.Bytes
module LT = TLS13.Impl.Server.LocalTrace
module CSL = TLS13.ConnectionState.Lemmas

open Atlas.KeySchedule.ActiveServerInstall

let enabled (st:CS.connection_state) = ST.server_end_to_end_invariant st /\ Some? (Sch.installation_kind st)

private let scheduled (st:CS.connection_state{enabled st}) (identity:B.bytes) : Lemma
  (let k = Some?.v (Sch.installation_kind st) in
   KP.installation k /\ Some? (event st) /\ not (BL.certificate_guard_failed st) /\
   st.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived /\
   ST.server_local_event_input_ready_with_credentials st k B.empty B.empty identity /\
   CS.legal_event st.cs_model (CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole (Some?.v (event st)))) /\
   ST.local_event_kind_matches k B.empty (CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole (Some?.v (event st))))) =
  let keys = st.cs_model.model_handshake.hs_keys in
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloSent ->
    (match keys.ks_handshake_secret,keys.ks_server_handshake_traffic,keys.ks_client_handshake_traffic with
     | Some _,None,_ | Some _,Some _,None -> () | _ -> false_elim ())
  | CS.ControlHandshaking CS.HsServerFinishedSent ->
    (match keys.ks_master_secret,keys.ks_server_application_traffic with | Some _,None -> () | _ -> false_elim ())
  | CS.ControlHandshaking CS.HsClientFinishedReceived ->
    (match keys.ks_master_secret,keys.ks_client_application_traffic with | Some _,None -> () | _ -> false_elim ())
  | _ -> false_elim ()

let local_step (st:CS.connection_state{enabled st}) : GTot LT.step =
  scheduled st B.empty;
  let ev = Some?.v (event st) in
  {before=st;after=CM.installed_traffic_keys_for_role_state st ev;kind=Some?.v (Sch.installation_kind st);
   response={ST.status=ST.StepOk;network_out_len=0sz;app_out_len=0sz};entropy=[];network=B.empty;application=B.empty;written=0sz}

let step (st:CS.connection_state{enabled st}) : GTot H.step =
  let l = local_step st in {before=st;after=l.after;action=H.Local BL.LocalProcessed [l]}

let generates (st:CS.connection_state{enabled st}) (identity secret:B.bytes) : Lemma
  (let s = step st in H.valid identity secret s /\ ST.server_end_to_end_invariant s.after /\
   s.before.cs_wire_log == s.after.cs_wire_log /\ s.after.cs_model.model_config == st.cs_model.model_config /\
   H.continuing s.action /\ H.write_complete s.action) =
  scheduled st identity;
  let i = Some?.v (event st) in let ev = CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole i) in
  let delta = {CS.delta_event=ev;delta_raw_sent=B.empty;delta_raw_received=B.empty} in
  let l = local_step st in let k = l.kind in
  CM.lemma_installed_traffic_keys_for_role_state_evolves st i;
  Atlas.KeySchedule.ActiveClientFinishedStep.unchanged_wire st l.after ev;
  CSL.lemma_step_model_preserves_config st.cs_model ev l.after.cs_model;
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st delta l.after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st delta l.after;
  CSL.lemma_connection_state_protected_raw_segmented_replay l.after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st delta l.after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st delta l.after;
  assert (ST.server_end_to_end_invariant l.after);
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice B.empty 0 0) B.empty;
  assert (ST.legal_response_for_event st l.after l.response ev B.empty B.empty B.empty B.empty);
  (match k with | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
   | ST.LocalInstallServerApplicationTrafficKeys | ST.LocalInstallClientApplicationTrafficKeys ->
      assert (ST.legal_local_response st l.after l.response k B.empty ev B.empty B.empty B.empty B.empty)
   | _ -> false_elim ());
  introduce exists a sent recv. ST.legal_local_response st l.after l.response k B.empty a sent recv B.empty B.empty
    with ev B.empty B.empty and ();
  introduce exists chain. ST.server_local_event_input_ready_with_credentials st k B.empty chain identity
    with B.empty and ();
  assert (LT.valid identity secret l);
  LT.single identity secret l

let issue (st:CS.connection_state{enabled st}) (fuel:pos) (available cap:nat)
  : GTot (out:(K.cursor & N.quantum CS.connection_state N.Server available cap){
    quantum st fuel available cap == Some out /\
    (let pc,q = out in let s = step st in q.local' == s.after /\ ST.server_end_to_end_invariant s.after /\
      s.after.cs_wire_log == st.cs_wire_log /\ q.consumed == 0 /\ q.emitted == B.empty /\
      q.attempts == [] /\ q.draws == [] /\ q.milestones == [] /\
      pc == K.boundary (fuel-1) s.after /\ q.outcome == K.public_status pc)}) =
  scheduled st B.empty;
  generates st B.empty B.empty;
  Some?.v (quantum st fuel available cap)

let action (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (st:CS.connection_state{enabled st /\ st.cs_model.model_config == src.cfg}) (fuel:pos) (available cap:nat)
  : Lemma (let pc,q = issue st fuel available cap in
    K.advance (K.Tick fuel) (step st) == Some pc /\ Atlas.KeySchedule.ActiveSigningSource.acts src st q) =
  let s = step st in let pc,q = issue st fuel available cap in
  scheduled st src.cred.identity;
  generates st src.cred.identity src.cred.scalar;
  native src.cred src.signer s fuel available cap;
  introduce exists (a:H.step). H.valid src.cred.identity src.cred.scalar a /\ a.before == st /\ a.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer a) == q.attempts /\ Mil.milestones src.cred src.signer a == q.milestones /\
    (q.outcome == N.Running ==> H.continuing a.action /\ H.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
    with s and ()
