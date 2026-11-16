module Atlas.KeySchedule.ServerInstallationPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module Schedule = TLS13.Impl.Server.Schedule
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Prefix = Atlas.KeySchedule.ServerLocalPrefix
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Records = Atlas.KeySchedule.Records
module C = TLS13.Crypto.Spec
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

val next (identity secret:B.bytes)
  (mixed:HT.step{HT.valid identity secret mixed /\
    Some? (Schedule.installation_kind mixed.before) /\
    not (BL.certificate_guard_failed mixed.before)})
  : GTot (local:LT.step{
      mixed.action == HT.Local BL.LocalProcessed [local] /\
      local.before == mixed.before /\ local.after == mixed.after /\
      LT.valid identity secret local /\
      Some local.kind == Schedule.installation_kind mixed.before /\
      local.response.status == ST.StepOk /\ local.entropy == [] /\
      mixed.after.cs_model.model_config == mixed.before.cs_model.model_config /\
      mixed.after.cs_model.model_handshake.hs_client_finished == mixed.before.cs_model.model_handshake.hs_client_finished /\
      mixed.after.cs_wire_log == mixed.before.cs_wire_log /\
      HT.step_draws mixed.action == [] /\
      HT.step_sent mixed.before.cs_wire_log.raw_sent mixed.action == mixed.before.cs_wire_log.raw_sent})

val extract (identity secret:B.bytes) (traffic:C.secret)
  (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step)
  : Lemma
      (requires Install.pending before /\ not (BL.certificate_guard_failed before) /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint before.cs_model.model_handshake
          CS.TrafficHandshake CS.TrafficWrite == Some traffic /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures
        (let budget = if fuel < 2 then fuel else 2 in
         let part = Prefix.cut budget before steps in
         L.length part.front == budget /\ L.length part.local_steps == budget /\
         part.last == BL.LocalProcessed /\
         steps == L.append part.front part.remaining /\
         HT.follows identity secret part.middle after part.remaining /\ HT.ordered part.remaining /\
         HT.draws part.front == [] /\
         HT.sent before.cs_wire_log.raw_sent part.front == before.cs_wire_log.raw_sent /\
         HT.received before.cs_wire_log.raw_received part.front == before.cs_wire_log.raw_received /\
         part.middle.cs_model.model_config == before.cs_model.model_config /\
         part.middle.cs_model.model_handshake.hs_transcript == before.cs_model.model_handshake.hs_transcript /\
         part.middle.cs_model.model_handshake.hs_server_hello == before.cs_model.model_handshake.hs_server_hello /\
         part.middle.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
         part.middle.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
         part.middle.cs_model.model_handshake.hs_keys.ks_master_secret ==
           before.cs_model.model_handshake.hs_keys.ks_master_secret /\
         Workflow.replay_status (fuel - budget) after part.remaining == Some last /\
         (fuel < 2 ==> part.remaining == [] /\ after == part.middle /\ last == Workflow.HandshakeExhausted) /\
         (fuel >= 2 ==>
           Replay.at_phase 0 part.middle /\
           Install.handshake_reader before part.middle /\
           Install.application_uninstalled part.middle /\
           (let alg = CS.negotiated_aead_alg before.cs_model.model_handshake in
            part.middle.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
              Some (CS.traffic_key_material_for_secret alg traffic) /\
            part.middle.cs_model.model_record.record_write ==
              Records.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 traffic))))

val application (identity secret:B.bytes) (traffic:C.secret)
  (fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step) (initial:B.bytes)
  : Lemma
      (requires Install.application_pending before /\ not (BL.certificate_guard_failed before) /\
        CS.expected_traffic_secret_for_role CS.ServerEndpoint before.cs_model.model_handshake
          CS.TrafficApplication CS.TrafficWrite == Some traffic /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures
        (let budget = if fuel = 0 then 0 else 1 in
         let part = Prefix.cut budget before steps in
         L.length part.front == budget /\ L.length part.local_steps == budget /\
         part.last == BL.LocalProcessed /\
         steps == L.append part.front part.remaining /\
         HT.follows identity secret part.middle after part.remaining /\ HT.ordered part.remaining /\
         HT.draws part.front == [] /\
         HT.sent initial part.front == initial /\
         HT.received before.cs_wire_log.raw_received part.front == before.cs_wire_log.raw_received /\
         part.middle.cs_model.model_config == before.cs_model.model_config /\
         part.middle.cs_model.model_control == before.cs_model.model_control /\
         part.middle.cs_model.model_handshake.hs_server_hello == before.cs_model.model_handshake.hs_server_hello /\
         part.middle.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
         part.middle.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
         part.middle.cs_model.model_handshake.hs_transcript == before.cs_model.model_handshake.hs_transcript /\
         part.middle.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
         Workflow.replay_status (fuel-budget) after part.remaining == Some last /\
         (fuel = 0 ==> part.remaining == [] /\ after == before /\ last == Workflow.HandshakeExhausted) /\
         (fuel > 0 ==>
           not (Schedule.local_available part.middle) /\
           (let alg = CS.negotiated_aead_alg before.cs_model.model_handshake in
            part.middle.cs_model.model_handshake.hs_keys ==
              {before.cs_model.model_handshake.hs_keys with
                ks_server_application_traffic=Some (CS.traffic_key_material_for_secret alg traffic)} /\
            part.middle.cs_model.model_record.record_write ==
              Records.traffic_state (CS.traffic_record_epoch CS.TrafficApplication) alg 0 traffic))))
