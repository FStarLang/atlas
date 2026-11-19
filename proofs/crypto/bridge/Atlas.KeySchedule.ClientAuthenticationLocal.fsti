module Atlas.KeySchedule.ClientAuthenticationLocal

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module Bounds = TLS13.Impl.ConnectionState.Bounds
module X = TLS13.X509.Spec
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Flight = Atlas.KeySchedule.ClientFinished

let certificate_ready (state:Input.metadata) : bool =
  state.client && state.control = CS.ControlHandshaking CS.HsCertificateReceived &&
  not state.peer_validated && state.certificate_seen && state.leaf_present

let select (public:Receive.state) (auth:Auth.state) : option CT.local_event_kind =
  if certificate_ready public.metadata then Some CT.LocalValidateCertificate
  else if Signature.ready public.metadata auth.signature_verified
  then Some CT.LocalVerifyCertificateSignature
  else None

type result = {
  public: Receive.state;
  authentication: Auth.state;
  selected: bool;
  continuing: bool
}

let run (hostname:B.bytes) (certificate:Certificate.verifier) (signature:Signature.verifier)
  (public:Receive.state) (auth:Auth.state) : result =
  if certificate_ready public.metadata then
    let accepted = Auth.certificate_decision certificate auth in
    {public=Certificate.advance public accepted;
     authentication=Auth.certificate_advance hostname auth accepted;
     selected=true; continuing=accepted}
  else if Signature.ready public.metadata auth.signature_verified then
    let accepted = Auth.signature_decision signature auth in
    {public=Signature.advance public accepted;
     authentication=Auth.signature_advance auth accepted;
     selected=true; continuing=accepted}
  else {public; authentication=auth; selected=false; continuing=true}

let receiving (before:CS.connection_state) : prop =
  Flight.receiving_control before /\
  Some? before.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
  Some? before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
  Some? before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic

val complete (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ receiving step.before)
      (ensures HT.write_complete step.action /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent)

val idle (hostname:B.bytes) (certificate:Certificate.verifier) (signature:Signature.verifier)
  (step:HT.step)
  : Lemma
      (requires HT.valid step /\ receiving step.before /\
        (match step.action with
         | HT.Local local _ _ -> not local.ready_local_action.next_local_ready
         | _ -> False))
      (ensures step.after == step.before /\ step.final_history == step.history /\
        HT.write_complete step.action /\ HT.continuing step.action /\
        not (run hostname certificate signature (Receive.project step.before)
          (Auth.project step.before)).selected)

val actual (hostname anchors:B.bytes) (time:nat)
  (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit input_limit signature_limit signature})
  (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ receiving step.before /\
        HT.certificate_checks capacity [step] /\
        Auth.certificate_consistent (Auth.project step.before) /\
        step.before.cs_model.model_config.config_server_name == hostname /\
        step.before.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        step.before.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        (Signature.ready (Input.structural step.before)
          step.before.cs_model.model_handshake.hs_certificate_verify_verified ==>
          Auth.signature_scope key_limit input_limit signature_limit (Auth.project step.before)))
      (ensures (
        let result = run hostname certificate signature (Receive.project step.before)
          (Auth.project step.before) in
        result.public == Receive.project step.after /\
        result.authentication == Auth.project step.after /\
        result.continuing == HT.continuing step.action /\
        HT.write_complete step.action /\
        (match step.action with
         | HT.Local local _ _ -> result.selected == local.ready_local_action.next_local_ready
         | _ -> False) /\
        step.final_history == step.history /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent))

val consistent (hostname:B.bytes) (certificate:Certificate.verifier) (signature:Signature.verifier)
  (public:Receive.state) (auth:Auth.state)
  : Lemma
      (requires Auth.certificate_consistent auth)
      (ensures Auth.certificate_consistent (run hostname certificate signature public auth).authentication)
