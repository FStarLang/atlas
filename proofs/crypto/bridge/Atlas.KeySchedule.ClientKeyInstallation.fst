module Atlas.KeySchedule.ClientKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module C = TLS13.Impl.Client
module AT = TLS13.Impl.Client.ActionTrace
module HL = TLS13.Impl.Handle.Local
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let succeeds step =
  match step.HT.action with
  | HT.Local result network application ->
    assert (result.DS.ready_local_action.CT.next_local_ready);
    assert (result.DS.ready_local_processed);
    assert (HL.installation_response step.HT.before step.HT.after
      (kind step) result.DS.ready_local_resp);
    (match kind step with
     | CT.LocalInstallClientHandshakeTrafficKeys
     | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalInstallClientApplicationTrafficKeys
     | CT.LocalInstallServerApplicationTrafficKeys -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let installed_model (before:CS.connection_state) (install:CS.traffic_key_install)
  : Lemma
      (requires CS.ControlHandshaking? before.CS.cs_model.CS.model_control)
      (ensures CS.step_local_event before.CS.cs_model (CS.LocalInstallTrafficKeys install) ==
        Some (CM.installed_traffic_keys_state before install).CS.cs_model)
  =
  match before.CS.cs_model.CS.model_control with
  | CS.ControlHandshaking _ -> ()
  | _ -> false_elim ()

let recorded step =
  succeeds step;
  match step.HT.action with
  | HT.Local result network application ->
    let payload = ID.indefinite_description_ghost B.bytes
      (fun payload -> CT.local_event_end_to_end_correct step.HT.before step.HT.after
        result.DS.ready_local_resp (kind step) payload network application) in
    let ev = ID.indefinite_description_ghost CS.conn_event
      (fun ev -> exists sent received.
        CT.legal_local_response step.HT.before step.HT.after result.DS.ready_local_resp
          (kind step) payload ev sent received network application) in
    let sent = ID.indefinite_description_ghost B.bytes
      (fun sent -> exists received.
        CT.legal_local_response step.HT.before step.HT.after result.DS.ready_local_resp
          (kind step) payload ev sent received network application) in
    let received = ID.indefinite_description_ghost B.bytes
      (fun received ->
        CT.legal_local_response step.HT.before step.HT.after result.DS.ready_local_resp
          (kind step) payload ev sent received network application) in
    assert (CT.local_event_kind_matches step.HT.before (kind step) payload ev);
    (match ev with
     | CS.ConnLocalEvent (CS.LocalInstallTrafficKeys install) ->
       assert (CS.event_raw_delta_legal step.HT.before.CS.cs_model ev sent received);
       Seq.lemma_eq_elim sent B.empty;
       Seq.lemma_eq_elim received B.empty;
       assert (CS.ControlHandshaking? step.HT.before.CS.cs_model.CS.model_control);
       installed_model step.HT.before install;
       install
     | _ -> false_elim ())
  | _ -> false_elim ()
