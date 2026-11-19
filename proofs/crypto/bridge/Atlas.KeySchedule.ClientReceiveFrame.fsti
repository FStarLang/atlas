module Atlas.KeySchedule.ClientReceiveFrame

module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Run = Atlas.KeySchedule.ClientReceiveController
module Flight = Atlas.KeySchedule.ClientFlight
module Finished = Atlas.KeySchedule.ClientFinished
module Stream = Atlas.KeySchedule.ClientFlightStream
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix

let frame (alg:C.aead_alg) (traffic:C.secret) (st:CS.connection_state) : prop =
  Finished.completion_frame st /\ Finished.receiving_exit st /\
  Some? st.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
  CS.protected_handshake_buffer_empty st.cs_model /\
  Stream.read_alignment alg traffic st /\
  (match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
   | None -> False
   | Some material -> material.traffic_secret == traffic)

val installed (origin:CS.connection_state{Prefix.pending origin})
  : Lemma
      (requires origin.cs_model.model_handshake.hs_client_finished == None /\
        CS.protected_handshake_buffer_empty origin.cs_model)
      (ensures frame (CS.negotiated_aead_alg origin.cs_model.model_handshake)
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret (Prefix.state origin 2))

val step (alg:C.aead_alg) (traffic:C.secret) (step:HT.step)
  : Lemma
      (requires frame alg traffic step.before /\ Finished.receiving_control step.before /\
        HT.valid step /\ Flight.whole_network step)
      (ensures frame alg traffic step.after /\
        step.after.cs_model.model_config == step.before.cs_model.model_config /\
        step.final_history == step.history /\ HT.write_complete step.action /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent /\
        step.after.cs_wire_log.raw_sent == step.before.cs_wire_log.raw_sent)

val projection (alg:C.aead_alg) (traffic:C.secret) (st:CS.connection_state)
  : Lemma
      (requires frame alg traffic st /\ Finished.receiving_control st)
      (ensures
        (Receive.project st).sequence < 4 /\
        Run.position (Receive.project st).metadata.control == Some (Receive.project st).sequence /\
        Input.reading st alg (Receive.project st).sequence traffic /\
        CT.connection_control_not_failed st)

let rec prefix_frames (alg:C.aead_alg) (traffic:C.secret) (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | first::rest ->
    if Finished.receiving_control first.before then
      frame alg traffic first.before /\ prefix_frames alg traffic rest
    else True

val prefix (alg:C.aead_alg) (traffic:C.secret) (before after middle:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires frame alg traffic before /\ Flight.whole_networks (fst (Finished.receiving_split steps)) /\
        HT.follows before after history final_history steps /\
        Finished.receiving_prefix_receipt before after history final_history steps middle)
      (ensures frame alg traffic middle /\ prefix_frames alg traffic steps /\
        middle.cs_model.model_config == before.cs_model.model_config /\
        HT.complete (fst (Finished.receiving_split steps)) /\
        HT.sent before.cs_wire_log.raw_sent (fst (Finished.receiving_split steps)) == before.cs_wire_log.raw_sent /\
        middle.cs_wire_log.raw_sent == before.cs_wire_log.raw_sent)
      (decreases steps)
