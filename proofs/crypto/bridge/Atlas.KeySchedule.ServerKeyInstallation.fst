module Atlas.KeySchedule.ServerKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module Output = TLS13.Impl.Server.Driver.LocalOutput
module Schedule = TLS13.Impl.Server.Schedule

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let recorded identity secret step =
  let ev = ID.indefinite_description_ghost CS.conn_event
    (fun ev -> exists sent received.
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application) in
  let sent = ID.indefinite_description_ghost B.bytes
    (fun sent -> exists received.
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application) in
  let received = ID.indefinite_description_ghost B.bytes
    (fun received ->
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application) in
  assert (ST.local_event_kind_matches step.kind B.empty ev);
  match ev with
  | CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole install) ->
    assert (CS.event_raw_delta_legal step.before.cs_model ev sent received);
    Seq.lemma_eq_elim sent B.empty;
    Seq.lemma_eq_elim received B.empty;
    CM.lemma_installed_traffic_keys_for_role_state_evolves step.before install;
    install
  | _ -> false_elim ()

let next_kind identity secret step =
  match step.before.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloSent -> ()
  | CS.ControlHandshaking CS.HsServerFinishedSent -> ()
  | CS.ControlHandshaking CS.HsClientFinishedReceived -> ()
  | _ -> ()

let silent identity secret step =
  Output.lemma_empty step.before step.after step.response step.kind B.empty step.network step.application

let frame identity secret step =
  let _ = recorded identity secret step in
  Seq.append_empty_r step.before.cs_wire_log.raw_sent;
  Seq.append_empty_r step.before.cs_wire_log.raw_received;
  silent identity secret step

let handshake_write identity secret step traffic =
  let install = recorded identity secret step in
  assert (CS.traffic_install_matches_key_schedule_for_role CS.ServerEndpoint
    step.before.cs_model.model_handshake install.install_payload)

let handshake_read_frame (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ step.kind == ST.LocalInstallClientHandshakeTrafficKeys /\
        step.response.status == ST.StepOk)
      (ensures
        step.after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          step.before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        step.after.cs_model.model_record.record_write == step.before.cs_model.model_record.record_write)
  =
  let _ = recorded identity secret step in
  ()

let handshake_pair identity secret first second traffic =
  next_kind identity secret first;
  let first_install = recorded identity secret first in
  frame identity secret first;
  handshake_write identity secret first traffic;
  assert (Some? (Schedule.installation_kind second.before));
  next_kind identity secret second;
  let second_install = recorded identity secret second in
  frame identity secret second;
  handshake_read_frame identity secret second
