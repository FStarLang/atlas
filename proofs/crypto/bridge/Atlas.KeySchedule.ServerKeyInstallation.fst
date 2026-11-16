module Atlas.KeySchedule.ServerKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module Output = TLS13.Impl.Server.Driver.LocalOutput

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

let frame identity secret step =
  let _ = recorded identity secret step in
  Seq.append_empty_r step.before.cs_wire_log.raw_sent;
  Seq.append_empty_r step.before.cs_wire_log.raw_received;
  Output.lemma_empty step.before step.after step.response step.kind B.empty step.network step.application
