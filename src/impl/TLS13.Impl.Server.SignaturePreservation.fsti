module TLS13.Impl.Server.SignaturePreservation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types

let same_model (before after:CS.connection_model) : prop =
  after.CS.model_handshake.CS.hs_certificate_verify ==
    before.CS.model_handshake.CS.hs_certificate_verify /\
  after.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input ==
    before.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input

let same (before after:CS.connection_state) : prop =
  same_model before.CS.cs_model after.CS.cs_model

val started (before:CS.connection_state)
  : Lemma (same before (CM.started_server_state before))

val model_step (before after:CS.connection_model) (event:CS.conn_event)
  : Lemma
      (requires CS.step_model before event == Some after /\
        CS.legal_event before event /\
        before.CS.model_config.CS.config_role == CS.ServerEndpoint /\
        (match event with
         | CS.ConnLocalEvent (CS.LocalSignCertificateVerify _) -> False
         | _ -> True))
      (ensures same_model before after)

val response (before after:CS.connection_state) (resp:ST.server_response)
  (event:CS.conn_event) (sent received network_out app_out:B.bytes)
  : Lemma
      (requires ST.legal_response_for_event
        before after resp event sent received network_out app_out /\
        before.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint /\
        (match event with
         | CS.ConnLocalEvent (CS.LocalSignCertificateVerify _) -> False
         | _ -> True))
      (ensures same before after)

val local (before after:CS.connection_state) (resp:ST.server_response)
  (kind:ST.local_event_kind) (payload network_out app_out:B.bytes)
  : Lemma
      (requires kind <> ST.LocalSignCertificateVerify /\
        before.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint /\
        ST.server_local_event_end_to_end_correct before after resp kind payload network_out app_out)
      (ensures same before after)

val network (before after:CS.connection_state) (resp:ST.server_buffer_response)
  (input network_out app_out:B.bytes)
  : Lemma
      (requires ST.server_network_bytes_end_to_end_correct
        before after resp input network_out app_out /\
        ST.server_network_consumed_input_projection before after resp input network_out app_out)
      (ensures same before after)
