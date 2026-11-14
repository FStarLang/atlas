module TLS13.Impl.Client.StartPreservation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module D = TLS13.Impl.Client.Drain

let same_start (before after:CS.connection_state) : prop =
  after.cs_model.model_handshake.hs_start == before.cs_model.model_handshake.hs_start

val model_step (before after:CS.connection_model) (event:CS.conn_event)
  : Lemma
      (requires CS.step_model before event == Some after /\
        (match event with
         | CS.ConnLocalEvent (CS.LocalStartHandshake _) -> False
         | _ -> True))
      (ensures after.model_handshake.hs_start == before.model_handshake.hs_start)

val local (before after:CS.connection_state) (resp:CT.client_response)
  (kind:CT.local_event_kind) (payload network_out app_out:B.bytes)
  : Lemma
      (requires kind <> CT.LocalStartHandshake /\
        CT.local_event_end_to_end_correct before after resp kind payload network_out app_out)
      (ensures same_start before after)

val drained (before after:CS.connection_state)
  : Lemma
      (requires D.drained before after)
      (ensures same_start before after)

val network (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input old_network_out network_out old_app_out app_out:B.bytes)
  : Lemma
      (requires D.drained_network_bytes_end_to_end_correct
        before after resp input old_network_out network_out old_app_out app_out)
      (ensures same_start before after)
