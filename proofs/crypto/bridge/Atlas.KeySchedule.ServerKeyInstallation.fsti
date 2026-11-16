module Atlas.KeySchedule.ServerKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let installation (kind:ST.local_event_kind) : bool =
  match kind with
  | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
  | ST.LocalInstallServerApplicationTrafficKeys | ST.LocalInstallClientApplicationTrafficKeys -> true
  | _ -> false

val recorded (identity secret:B.bytes)
  (step:LT.step{LT.valid identity secret step /\ installation step.kind /\ step.response.status == ST.StepOk})
  : GTot (install:CS.role_traffic_key_install{
      ST.local_event_kind_matches step.kind B.empty
        (CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole install)) /\
      CS.legal_event step.before.cs_model (CS.ConnLocalEvent (CS.LocalInstallTrafficKeysForRole install)) /\
      step.after == CM.installed_traffic_keys_for_role_state step.before install})

val frame (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ installation step.kind /\ step.response.status == ST.StepOk)
      (ensures
        step.after.cs_model.model_config == step.before.cs_model.model_config /\
        step.after.cs_model.model_control == step.before.cs_model.model_control /\
        step.after.cs_model.model_handshake.hs_transcript == step.before.cs_model.model_handshake.hs_transcript /\
        step.after.cs_wire_log == step.before.cs_wire_log /\
        step.entropy == [] /\ step.response.network_out_len == 0sz /\ SZ.v step.written == 0)
