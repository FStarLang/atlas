module Atlas.KeySchedule.ActivePairOfferWrite

module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module LH = TLS13.Impl.ConnectionState.LocalHandshake
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Sample = Atlas.KeySchedule.ClientHelloSampling
module Ser = Atlas.KeySchedule.HelloSerializer
module Hello = Atlas.KeySchedule.ClientHello
module Prod = Atlas.KeySchedule.ClientHelloProduction
module Wire = TLS13.Wire.Spec
module M = TLS13.Messages
module Enc = Atlas.KeySchedule.Encoding
module Payload = Atlas.KeySchedule.ClientHelloTranscript
module Native = Atlas.KeySchedule.ActiveClientHelloWrite
module K = Atlas.KeySchedule.ActiveClientClock
module DS = TLS13.Impl.Client.Driver.State
module B = TLS13.Bytes

#set-options "--z3rlimit 10"

type result = {pc:K.cursor; reply:N.reply; transcript:option B.bytes}

let send (cfg:CS.connection_config) (serialize:Ser.client_serializer) (offer:CS.handshake_start)
  (ticks:pos) (network cap:nat) : result =
  if network < 1766 || not (Sample.metadata_ready cfg) then
    {pc=K.Stop DS.DriverWorkflowStepFailed;reply=N.Output B.empty N.Failure;transcript=None}
  else
    let input = Sample.public_inputs cfg offer.start_client_random offer.start_client_p256_public in
    let packet = serialize input offer.start_client_key_share_public in let wire = Enc.to_bytes packet in
    let pc = if cap < B.length wire then K.Stop DS.DriverWorkflowStepFailed else K.Drain ticks in
    {pc;reply=N.Output (B.take (min cap (B.length wire)) wire) (K.public_status pc);
     transcript=Some (Enc.to_bytes (Payload.payload packet))}

let exact (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (serialize:Ser.client_serializer{Ser.client_agrees cfg serialize})
  (s:CS.handshake_start{s.start_server_name == cfg.config_server_name /\ s.start_cipher_suites == cfg.config_cipher_suites /\
    s.start_signature_schemes == cfg.config_signature_schemes /\ s.start_client_hybrid_private == None /\
    s.start_client_hybrid_public == CS.start_hybrid_absent})
  (ticks:pos) (network av cap:nat) :
  Lemma (let before = CM.started_handshake_state (CS.initial cfg) s in
    let pc,q = Native.issue before network ticks av cap in let out = send cfg serialize (Start.erase s) ticks network cap in
    pc == out.pc /\ out.reply == N.Output q.emitted q.outcome /\
    (match out.transcript with | None -> q.outcome == N.Failure | Some t ->
      q.local'.cs_model.model_handshake.hs_transcript == t /\ q.local'.cs_model.model_handshake.hs_start == Some s /\
      q.local'.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start s))) =
  let before = CM.started_handshake_state (CS.initial cfg) s in
  assert (LH.client_hello_ready before network <==> network >= 1766 /\ Sample.metadata_ready cfg);
  if network >= 1766 && Sample.metadata_ready cfg then (
    let input = Sample.public_inputs cfg s.start_client_random s.start_client_p256_public in
    assert (Ser.client_canonical cfg input);
    assert (Ser.client_realizes serialize input s.start_client_key_share_public);
    assert (input == Hello.of_start s);
    Hello.actual s;
    let msg = M.ClientHello (CM.client_hello_of_start s) in
    Wire.lemma_serialize_tls_message_handshake msg;
    let wire = Prod.packet s in
    assert (Atlas.KeySchedule.CleartextWire.packet msg == wire);
    assert (serialize input s.start_client_key_share_public == Enc.from_bytes wire);
    Enc.bytes_inverse wire; Payload.packet s;
    Enc.bytes_inverse (Wire.serialize_handshake msg);
    let after = CM.sent_client_hello_state before (CM.client_hello_of_start s) wire in
    Prod.state before after s;
    FStar.Seq.lemma_eq_intro (B.append B.empty (Wire.serialize_handshake msg)) (Wire.serialize_handshake msg);
    FStar.Seq.lemma_eq_elim (B.append B.empty (Wire.serialize_handshake msg)) (Wire.serialize_handshake msg);
    let pc,q = Native.issue before network ticks av cap in
    assert (Native.state_wire before network == (after,wire,true));
    let out = send cfg serialize (Start.erase s) ticks network cap in
    assert (out.transcript == Some (Wire.serialize_handshake msg));
    if cap < B.length wire then assert (pc == K.Stop DS.DriverWorkflowStepFailed /\ pc == out.pc)
    else assert (pc == K.Drain ticks /\ pc == out.pc))
