module Atlas.KeySchedule.ClientKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace

let installation (kind:CT.local_event_kind) : bool =
  match kind with
  | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
  | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys -> true
  | _ -> false

let kind (step:HT.step) : CT.local_event_kind =
  match step.HT.action with
  | HT.Local result _ _ -> result.DS.ready_local_action.CT.next_local_kind
  | _ -> CT.LocalFail

val succeeds (step:HT.step)
  : Lemma
      (requires HT.valid step /\ installation (kind step))
      (ensures
        step.HT.final_history == step.HT.history /\
        HT.continuing step.HT.action /\ HT.write_complete step.HT.action /\
        (match step.HT.action with
         | HT.Local result _ _ ->
           result.DS.ready_local_processed /\
           result.DS.ready_local_resp.CT.status == CT.StepOk /\
           result.DS.ready_local_resp.CT.network_out_len == 0sz /\
           result.DS.ready_local_resp.CT.app_out_len == 0sz /\
           result.DS.ready_local_written == 0sz
         | _ -> False))

val recorded
  (step:HT.step{HT.valid step /\ installation (kind step)})
  : GTot (install:CS.traffic_key_install{
      CT.local_event_kind_matches step.HT.before (kind step) B.empty
        (CS.ConnLocalEvent (CS.LocalInstallTrafficKeys install)) /\
      CS.legal_event step.HT.before.CS.cs_model
        (CS.ConnLocalEvent (CS.LocalInstallTrafficKeys install)) /\
      step.HT.after == CM.installed_traffic_keys_state step.HT.before install})
