module Atlas.KeySchedule.ServerKeyInstallation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT
module Schedule = TLS13.Impl.Server.Schedule
module C = TLS13.Crypto.Spec
module Records = Atlas.KeySchedule.Records
module Replay = Atlas.KeySchedule.ServerFlightReplay
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module T = TLS13.Types
module Reach = TLS13.Spec.StateMachine.Reachability
module K = TLS13.Keys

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

val next_kind (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ Some? (Schedule.installation_kind step.before))
      (ensures Some step.kind == Schedule.installation_kind step.before /\ installation step.kind)

val succeeds (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ installation step.kind)
      (ensures step.response.status == ST.StepOk)

val silent (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ installation step.kind)
      (ensures step.entropy == [] /\ step.response.network_out_len == 0sz /\ SZ.v step.written == 0)

val frame (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ installation step.kind /\ step.response.status == ST.StepOk)
      (ensures
        step.after.cs_model.model_config == step.before.cs_model.model_config /\
        step.after.cs_model.model_control == step.before.cs_model.model_control /\
        step.after.cs_model.model_handshake.hs_transcript == step.before.cs_model.model_handshake.hs_transcript /\
        step.after.cs_model.model_handshake.hs_server_hello == step.before.cs_model.model_handshake.hs_server_hello /\
        step.after.cs_model.model_handshake.hs_client_finished == step.before.cs_model.model_handshake.hs_client_finished /\
        step.after.cs_model.model_handshake.hs_keys.ks_master_secret ==
          step.before.cs_model.model_handshake.hs_keys.ks_master_secret /\
        step.after.cs_wire_log == step.before.cs_wire_log /\
        step.entropy == [] /\ step.response.network_out_len == 0sz /\ SZ.v step.written == 0)

val handshake_write (identity secret:B.bytes) (step:LT.step) (traffic:C.secret)
  : Lemma
      (requires LT.valid identity secret step /\ step.kind == ST.LocalInstallServerHandshakeTrafficKeys /\
        step.response.status == ST.StepOk /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint step.before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some traffic)
      (ensures
        (let alg = CS.negotiated_aead_alg step.before.cs_model.model_handshake in
         step.after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
           Some (CS.traffic_key_material_for_secret alg traffic) /\
         step.after.cs_model.model_record.record_write ==
           Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 traffic))

val handshake_read (identity secret:B.bytes) (step:LT.step) (traffic:C.secret)
  : Lemma
      (requires LT.valid identity secret step /\ step.kind == ST.LocalInstallClientHandshakeTrafficKeys /\
        step.response.status == ST.StepOk /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint step.before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficRead == Some traffic)
      (ensures
        (let alg = CS.negotiated_aead_alg step.before.cs_model.model_handshake in
         step.after.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
           Some (CS.traffic_key_material_for_secret alg traffic) /\
         step.after.cs_model.model_record.record_read ==
           Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 traffic))

let handshake_reader (origin current:CS.connection_state) : GTot prop =
  match origin.cs_model.model_handshake.hs_keys.ks_handshake_secret with
  | None -> False
  | Some handshake ->
    let alg = CS.negotiated_aead_alg origin.cs_model.model_handshake in
    let traffic = K.client_handshake_traffic_secret handshake (C.sha256 origin.cs_model.model_handshake.hs_transcript) in
    current.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
      Some (CS.traffic_key_material_for_secret alg traffic) /\
    current.cs_model.model_record.record_read ==
      Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 traffic

let uninstalled (st:CS.connection_state) : prop =
  let hs = st.cs_model.model_handshake in
  hs.hs_keys.ks_client_handshake_traffic == None /\ hs.hs_keys.ks_server_handshake_traffic == None /\
  hs.hs_keys.ks_client_application_traffic == None /\ hs.hs_keys.ks_server_application_traffic == None /\
  hs.hs_encrypted_extensions == None /\ hs.hs_certificate == None /\ hs.hs_certificate_verify == None /\
  not hs.hs_certificate_verify_verified /\
  hs.hs_buffers.hb_certificate_leaf_der == None /\ hs.hs_buffers.hb_certificate_verify_input == None

let application_uninstalled (st:CS.connection_state) : prop =
  let keys = st.cs_model.model_handshake.hs_keys in
  Some? keys.ks_master_secret /\
  keys.ks_client_application_traffic == None /\ keys.ks_server_application_traffic == None

let pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent /\
  Some? st.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
  Some? st.cs_model.model_handshake.hs_keys.ks_master_secret /\
  uninstalled st

let application_pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
  application_uninstalled st

val handshake_pair (identity secret:B.bytes) (first second:LT.step) (traffic:C.secret)
  : Lemma
      (requires LT.valid identity secret first /\ LT.valid identity secret second /\
        first.after == second.before /\ pending first.before /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint first.before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some traffic)
      (ensures
        first.kind == ST.LocalInstallServerHandshakeTrafficKeys /\
        second.kind == ST.LocalInstallClientHandshakeTrafficKeys /\
        first.response.status == ST.StepOk /\ second.response.status == ST.StepOk /\
        Replay.at_phase 0 second.after /\
        handshake_reader first.before second.after /\
        application_uninstalled second.after /\
        second.after.cs_model.model_handshake.hs_keys.ks_master_secret ==
          first.before.cs_model.model_handshake.hs_keys.ks_master_secret /\
        second.after.cs_model.model_config == first.before.cs_model.model_config /\
        second.after.cs_model.model_handshake.hs_transcript == first.before.cs_model.model_handshake.hs_transcript /\
        second.after.cs_model.model_handshake.hs_server_hello == first.before.cs_model.model_handshake.hs_server_hello /\
        second.after.cs_model.model_handshake.hs_client_finished == first.before.cs_model.model_handshake.hs_client_finished /\
        second.after.cs_wire_log == first.before.cs_wire_log /\
        first.entropy == [] /\ second.entropy == [] /\
        (let alg = CS.negotiated_aead_alg first.before.cs_model.model_handshake in
         second.after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
           Some (CS.traffic_key_material_for_secret alg traffic) /\
         second.after.cs_model.model_record.record_write ==
           Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 traffic))

val application_write (identity secret:B.bytes) (step:LT.step) (traffic:C.secret)
  : Lemma
      (requires LT.valid identity secret step /\ application_pending step.before /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint step.before.cs_model.model_handshake
          CS.TrafficApplication CS.TrafficWrite == Some traffic)
      (ensures
        step.kind == ST.LocalInstallServerApplicationTrafficKeys /\ step.response.status == ST.StepOk /\
        not (Schedule.local_available step.after) /\
        step.after.cs_model.model_record.record_read == step.before.cs_model.model_record.record_read /\
        (let alg = CS.negotiated_aead_alg step.before.cs_model.model_handshake in
         step.after.cs_model.model_handshake.hs_keys ==
           {step.before.cs_model.model_handshake.hs_keys with
            ks_server_application_traffic=Some (CS.traffic_key_material_for_secret alg traffic)} /\
         step.after.cs_model.model_record.record_write ==
           Records.traffic_state (CS.traffic_record_epoch CS.TrafficApplication) alg 0 traffic))

val completed_pending (chain:Atlas.KeySchedule.ServerFlight.chain) (hello:B.bytes)
  (signature:Atlas.KeySchedule.ServerFlight.signature) (epoch:TLS13.Record.Spec.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (before after:CS.connection_state)
  : Lemma
      (requires application_uninstalled before /\
        before.cs_model.model_config.config_role == CS.ServerEndpoint /\
        Replay.completed_state chain hello signature epoch alg sequence traffic before after)
      (ensures application_pending after /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
        after.cs_model.model_config == before.cs_model.model_config /\
        after.cs_model.model_handshake.hs_server_hello == before.cs_model.model_handshake.hs_server_hello /\
        after.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
        after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
        after.cs_model.model_handshake.hs_keys.ks_master_secret ==
          before.cs_model.model_handshake.hs_keys.ks_master_secret)

val uninstalled_at_client_hello (st:CS.connection_state)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        st.cs_model.model_config.config_role == CS.ServerEndpoint /\
        st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived)
      (ensures uninstalled st)

val from_server_hello (before after:CS.connection_state) (payload:B.bytes)
  (result:BH.server_flight_result)
  : Lemma
      (requires
        BH.server_hello_produced before after payload result /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        Some? after.cs_model.model_handshake.hs_server_selection /\
        (Some?.v after.cs_model.model_handshake.hs_server_selection).server_selected_group == T.X25519 /\
        before.cs_model.model_config.config_role == CS.ServerEndpoint /\
        before.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived)
      (ensures pending after /\ after.cs_model.model_config == before.cs_model.model_config)
