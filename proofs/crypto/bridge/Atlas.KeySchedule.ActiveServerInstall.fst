module Atlas.KeySchedule.ActiveServerInstall

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module KP = Atlas.KeySchedule.ServerKeyInstallation
module IP = Atlas.KeySchedule.ServerInstallationPrefix
module Sch = TLS13.Impl.Server.Schedule
module ST = TLS13.Impl.Server.Types
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module H = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module B = TLS13.Bytes

let label (kind:ST.local_event_kind) : option (CS.traffic_epoch & CS.traffic_direction) =
  match kind with
  | ST.LocalInstallServerHandshakeTrafficKeys -> Some (CS.TrafficHandshake, CS.TrafficWrite)
  | ST.LocalInstallClientHandshakeTrafficKeys -> Some (CS.TrafficHandshake, CS.TrafficRead)
  | ST.LocalInstallServerApplicationTrafficKeys -> Some (CS.TrafficApplication, CS.TrafficWrite)
  | ST.LocalInstallClientApplicationTrafficKeys -> Some (CS.TrafficApplication, CS.TrafficRead)
  | _ -> None

let event (before:CS.connection_state) : GTot (option CS.role_traffic_key_install) =
  let h = before.cs_model.model_handshake in
  match Sch.installation_kind before with
  | None -> None
  | Some kind -> match label kind with
    | None -> None
    | Some (epoch,dir) -> match CS.expected_traffic_secret_for_role CS.ServerEndpoint h epoch dir with
      | None -> None
      | Some secret -> Some {CS.install_role=CS.ServerEndpoint;
          install_payload={CS.install_epoch=epoch; install_direction=dir;
            install_material=CS.traffic_key_material_for_secret (CS.negotiated_aead_alg h) secret}}

let quantum (before:CS.connection_state) (fuel:pos) (available cap:nat)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Server available cap)) =
  match event before with
  | None -> None
  | Some ev ->
    let after = CM.installed_traffic_keys_for_role_state before ev in
    let pc = K.boundary (fuel-1) after in
    Some (pc,{N.local'=after; consumed=0; emitted=B.empty; attempts=[]; draws=[];
      outcome=K.public_status pc; milestones=[]})

private let unique (before:CS.connection_state) (kind:ST.local_event_kind{KP.installation kind})
  (ev:CS.role_traffic_key_install) : Lemma
    (requires Sch.installation_kind before == Some kind /\
      ST.local_event_kind_matches kind B.empty (CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole ev)) /\
      CS.traffic_install_matches_key_schedule_for_role CS.ServerEndpoint before.cs_model.model_handshake ev.install_payload)
    (ensures event before == Some ev) =
  (match kind with
   | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
   | ST.LocalInstallServerApplicationTrafficKeys | ST.LocalInstallClientApplicationTrafficKeys ->
     assert (label kind == Some (ev.install_payload.install_epoch,ev.install_payload.install_direction))
   | _ -> false_elim ());
  match CS.expected_traffic_secret_for_role CS.ServerEndpoint before.cs_model.model_handshake
          ev.install_payload.install_epoch ev.install_payload.install_direction with
  | Some _ -> () | None -> false_elim ()

let native (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s /\ Some? (Sch.installation_kind s.before) /\
    not (BL.certificate_guard_failed s.before)}) (fuel:pos) (available cap:nat)
  : Lemma (match quantum s.before fuel available cap with
    | Some (pc,q) -> q.local' == s.after /\ K.advance (K.Tick fuel) s == Some pc /\
      q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\ H.step_draws s.action == [] /\
      q.attempts == J.signing_attempts (J.quantum c f s) /\ q.attempts == [] /\
      q.milestones == Mil.milestones c f s /\ q.milestones == [] /\ q.outcome == K.public_status pc
    | None -> False) =
  let l = IP.next c.identity c.scalar s in
  KP.next_kind c.identity c.scalar l;
  let ev = KP.recorded c.identity c.scalar l in
  assert (CS.traffic_install_matches_key_schedule_for_role CS.ServerEndpoint
    s.before.cs_model.model_handshake ev.install_payload);
  unique s.before l.kind ev;
  (match s.before.cs_model.model_control with | CS.ControlHandshaking _ -> () | _ -> false_elim ())
