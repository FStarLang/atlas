module Atlas.KeySchedule.ClientHandshakeReplay

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module Bounds = TLS13.Impl.ConnectionState.Bounds
module X = TLS13.X509.Spec
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Round = Atlas.KeySchedule.ClientReceiveRound
module Frame = Atlas.KeySchedule.ClientReceiveFrame
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Finished = Atlas.KeySchedule.Finished
module Flight = Atlas.KeySchedule.ClientFinished
module BufferedFlight = Atlas.KeySchedule.ClientFlight
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Completion = Atlas.KeySchedule.ClientReceiveCompletion
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module L = FStar.List.Tot
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module CM = TLS13.Impl.ConnectionState.Model
module DH = Atlas.KeySchedule.X25519
module SH = TLS13.Wire.Generated.ServerHello
module Hello = Atlas.KeySchedule.ClientServerHelloReplay
module HelloPrefix = Atlas.KeySchedule.ClientServerHelloPrefix
module HelloWire = Atlas.KeySchedule.ClientServerHelloWire
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module History = Common.TCP.History
module Startup = Atlas.KeySchedule.ClientStartup
module Production = Atlas.KeySchedule.ClientHelloProduction
module Stream = Atlas.KeySchedule.ClientFlightStream
module ReceiveBounds = Atlas.KeySchedule.ClientReceiveBounds
module FlightAuthentication = Atlas.KeySchedule.ClientFlightAuthentication

type result = { receiving:Run.result; output:Output.result }

let initial (transcript:TLS.Types.bytes) : Run.state = {
  Run.public={Receive.metadata={
    Input.client=true; Input.control=CS.ControlHandshaking CS.HsClientHelloSent;
    Input.extensions_seen=false; Input.certificate_seen=false; Input.leaf_present=false;
    Input.certificate_verify_seen=false; Input.verify_input_present=false;
    Input.peer_validated=false; Input.finished_seen=false; Input.traffic_present=false; Input.master_present=false};
    Receive.sequence=0; Receive.transcript=transcript};
  Run.authentication={Auth.certificate=None; Auth.leaf=None; Auth.peer=None; Auth.signature=None;
    Auth.verify_input=None; Auth.signature_verified=false};
  Run.received=[]; Run.pending=[]; Run.read_index=0
}

val initial_actual (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (start:CS.handshake_start{CM.valid_start start}) (initialized after:CS.connection_state)
  (draws:RT.trace) (transcript:TLS.Types.bytes)
  : Lemma
      (requires Startup.selected (CS.initial config) initialized draws /\
        initialized.cs_model.model_handshake.hs_start == Some start /\
        after == CM.sent_client_hello_state initialized (CM.client_hello_of_start start) (Production.packet start) /\
        transcript == E.from_bytes (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start))))
      (ensures Round.matches (initial transcript) after /\
        Auth.certificate_consistent (initial transcript).authentication /\
        HelloPrefix.pending after /\
        after.cs_model.model_config == config /\
        after.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        after.cs_model.model_handshake.hs_client_finished == None /\
        after.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        after.cs_wire_log.raw_sent == Production.packet start)

val sent_actual (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (draws:RT.trace) (send:HT.step) (capacity:nat{1766 <= capacity})
  : Lemma
      (requires Startup.selected (CS.initial config) send.before draws /\
        HT.valid send /\ HT.output_capacity capacity [send] /\ HT.write_complete send.action /\
        (match send.action with
         | HT.Local result _ _ -> result.ready_local_resp.status == TLS13.Impl.Client.Types.StepOk
         | _ -> False))
      (ensures (
        let entry = initial (E.from_bytes send.after.cs_model.model_handshake.hs_transcript) in
        Round.matches entry send.after /\ Auth.certificate_consistent entry.authentication /\
        HelloPrefix.pending send.after /\ send.after.cs_model.model_config == config /\
        send.after.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        send.after.cs_model.model_handshake.hs_client_finished == None /\
        send.after.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        B.length send.after.cs_model.model_handshake.hs_transcript <= 16640 /\
        HT.step_sent B.empty send.action == send.after.cs_wire_log.raw_sent /\
        send.final_history == send.history))

let derived (before:Run.state) : Run.state =
  {before with Run.public={before.public with Receive.metadata={before.public.metadata with Input.master_present=true}}}

let installed (public:Receive.state) (authentication:Auth.state)
  (received pending:TLS.Types.bytes) (read_index:nat) : Run.state =
  {Run.public={public with Receive.sequence=0;
     Receive.metadata={public.metadata with Input.traffic_present=true}};
   Run.authentication=authentication; Run.received=received; Run.pending=pending; Run.read_index=read_index}

let run (fuel:nat) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (output:Output.builder)
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:TLS.Secrets.secret) : result =
  let receiving = Run.run fuel hostname certificate signature more read decoders finished build server before in
  {receiving; output=Completion.run receiving output write write_index initial client}

let from_pending (fuel:nat) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (output:Output.builder)
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:TLS.Secrets.secret) : result =
  if fuel < 2 then
    {receiving={Run.final_state=before; Run.remaining=0; Run.stopped=Run.Exhausted};
     output={Output.sent=initial; Output.attempted=0; Output.status=DS.DriverWorkflowExhausted}}
  else
    run (fuel-2) hostname certificate signature more read decoders finished build output write write_index initial
      (installed before.public before.authentication before.received before.pending before.read_index) client server

let from_honest_hello (fuel:nat) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (output:Output.builder)
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:TLS.Secrets.secret) : result =
  if fuel = 0 then
    {receiving={Run.final_state=before; Run.remaining=0; Run.stopped=Run.Exhausted};
     output={Output.sent=initial; Output.attempted=0; Output.status=DS.DriverWorkflowExhausted}}
  else from_pending (fuel-1) hostname certificate signature more read decoders finished build output
    write write_index initial (derived before) client server

let receive_hello (fuel:nat) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (output:Output.builder)
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (packet fragment:TLS.Types.bytes) (seen:bool) (suites:option (list TLS13.Types.cipher_suite))
  (client server:TLS.Secrets.secret) : result =
  if fuel = 0 then
    from_honest_hello 0 hostname certificate signature more read decoders finished build output
      write write_index initial before client server
  else
    let hello = Hello.run fuel more read packet fragment seen suites before in
    if hello.outcome = Run.Proceed then
      from_honest_hello (fuel-1) hostname certificate signature more read decoders finished build output
        write write_index initial hello.next client server
    else
      {receiving={Run.final_state=hello.next; Run.remaining=fuel-1;
         Run.stopped=(if hello.outcome = Run.InputExhausted then Run.Exhausted else Run.AuthenticationOrInputRejected)};
       output={Output.sent=initial; Output.attempted=0;
         Output.status=(if hello.outcome = Run.InputExhausted then DS.DriverWorkflowExhausted
           else DS.DriverWorkflowStepFailed)}}

val derived_actual (origin:CS.connection_state{Derive.pending origin})
  (shared:C.kex_shared_secret_any) (before:Run.state)
  : Lemma
      (requires Round.matches before origin)
      (ensures (
        let next = CM.derived_shared_secret_state origin shared in
        Prefix.pending next /\ Round.matches (derived before) next /\
        Derive.frame origin next /\
        CS.negotiated_aead_alg next.cs_model.model_handshake ==
          CS.negotiated_aead_alg origin.cs_model.model_handshake))

val installed_actual (origin:CS.connection_state{Prefix.pending origin})
  (public:Receive.state) (authentication:Auth.state)
  (received pending:TLS.Types.bytes) (read_index:nat)
  : Lemma
      (requires public == Receive.project origin /\ authentication == Auth.project origin /\
        E.to_bytes received == B.append origin.cs_wire_log.raw_received (E.to_bytes pending) /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        CS.protected_handshake_buffer_empty origin.cs_model)
      (ensures (
        let entry = installed public authentication received pending read_index in
        let after = Prefix.state origin 2 in
        let alg = CS.negotiated_aead_alg origin.cs_model.model_handshake in
        Round.matches entry after /\ not (Run.failed entry) /\
        Frame.frame alg (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret after /\
        Output.writing after alg 0 (Prefix.handshake_install origin CS.TrafficWrite).install_material.traffic_secret))

val actual (fuel:nat) (input_limit transcript_limit:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:Auth.builder{Auth.realizes transcript_limit build})
  (output:Output.builder{Output.realizes transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:C.secret) (st0 after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before st0 /\ Frame.frame alg server st0 /\ Flight.receiving_control st0 /\
        Output.writing st0 alg 0 client /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes st0.cs_wire_log.raw_sent /\
        st0.cs_model.model_config.config_role == CS.ClientEndpoint /\
        st0.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        st0.cs_model.model_config.config_server_name == hostname /\
        st0.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        st0.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        Journal.scope input_limit transcript_limit key_limit signature_input_limit signature_limit steps /\
        Journal.policy read before.read_index before.received steps /\
        Flight.network_room steps /\
        HT.certificate_checks capacity steps /\ HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows st0 after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        Flight.receiving_prefix_receipt st0 after history final_history steps middle /\
        (middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
          B.length middle.cs_model.model_handshake.hs_transcript <= transcript_limit /\
          B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len) /\
        Output.completion_policy write write_index (snd (Flight.receiving_split steps)))
      (ensures (
        let result = run fuel hostname certificate signature more read decoders finished build output
          write write_index initial before (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent st0.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        result.receiving.final_state.read_index == before.read_index + Journal.reads (fst (Flight.receiving_split steps)) /\
        result.output.attempted == (if result.receiving.stopped = Run.FlightReceived && result.receiving.remaining > 1 then 1 else 0) /\
        final_history == history))

val stream_actual (flight:BufferedFlight.server_flight) (wire_initial:B.bytes)
  (fuel:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family ReceiveBounds.input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes ReceiveBounds.transcript_limit finished})
  (build:Auth.builder{Auth.realizes ReceiveBounds.transcript_limit build})
  (output:Output.builder{Output.realizes ReceiveBounds.transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:C.secret) (st0 after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before st0 /\ Frame.frame alg server st0 /\ Flight.receiving_control st0 /\
        Output.writing st0 alg 0 client /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes st0.cs_wire_log.raw_sent /\
        st0.cs_model.model_config.config_role == CS.ClientEndpoint /\
        st0.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        st0.cs_model.model_config.config_server_name == hostname /\
        st0.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        st0.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        Stream.receiving_state flight alg server wire_initial st0 /\
        Stream.causal_reads flight alg server wire_initial steps /\
        FlightAuthentication.matches flight st0 /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= signature_input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Journal.policy read before.read_index before.received steps /\
        Flight.network_room steps /\
        HT.certificate_checks capacity steps /\ HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows st0 after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        Output.completion_policy write write_index (snd (Flight.receiving_split steps)))
      (ensures (
        let result = run fuel hostname certificate signature more read decoders finished build output
          write write_index initial before (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent st0.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        result.receiving.final_state.read_index == before.read_index + Journal.reads (fst (Flight.receiving_split steps)) /\
        result.output.attempted == (if result.receiving.stopped = Run.FlightReceived && result.receiving.remaining > 1 then 1 else 0) /\
        final_history == history))

val pending_actual (fuel:nat) (input_limit transcript_limit:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:Auth.builder{Auth.realizes transcript_limit build})
  (output:Output.builder{Output.realizes transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:C.secret) (origin:CS.connection_state{Prefix.pending origin})
  (after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before origin /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        CS.negotiated_aead_alg origin.cs_model.model_handshake == alg /\
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret == server /\
        (Prefix.handshake_install origin CS.TrafficWrite).install_material.traffic_secret == client /\
        origin.cs_model.model_config.config_server_name == hostname /\
        origin.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        origin.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        (2 <= fuel ==>
          (let rest = snd (L.splitAt 4 steps) in
           Journal.scope input_limit transcript_limit key_limit signature_input_limit signature_limit rest /\
           Journal.policy read before.read_index before.received rest /\
           Flight.network_room rest /\
           HT.certificate_checks capacity rest /\
           Flight.receiving_prefix_receipt (Prefix.state origin 2) after history final_history rest middle /\
           (middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
             B.length middle.cs_model.model_handshake.hs_transcript <= transcript_limit /\
             B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len) /\
           Output.completion_policy write write_index (snd (Flight.receiving_split rest)))))
      (ensures (
        let result = from_pending fuel hostname certificate signature more read decoders finished build output
          write write_index initial before (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        final_history == history))

val pending_stream_actual (flight:BufferedFlight.server_flight) (fuel:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family ReceiveBounds.input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes ReceiveBounds.transcript_limit finished})
  (build:Auth.builder{Auth.realizes ReceiveBounds.transcript_limit build})
  (output:Output.builder{Output.realizes ReceiveBounds.transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:C.secret) (origin:CS.connection_state{Prefix.pending origin})
  (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before origin /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        CS.negotiated_aead_alg origin.cs_model.model_handshake == alg /\
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret == server /\
        (Prefix.handshake_install origin CS.TrafficWrite).install_material.traffic_secret == client /\
        origin.cs_model.model_config.config_server_name == hostname /\
        origin.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        origin.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        origin.cs_model.model_handshake.hs_transcript == flight.hello /\
        FlightAuthentication.matches flight origin /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= signature_input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        (2 <= fuel ==>
          (let rest = snd (L.splitAt 4 steps) in
           Stream.causal_reads flight alg server origin.cs_wire_log.raw_received rest /\
           Journal.policy read before.read_index before.received rest /\
           Flight.network_room rest /\ HT.certificate_checks capacity rest /\
           Output.completion_policy write write_index (snd (Flight.receiving_split rest)))))
      (ensures (
        let result = from_pending fuel hostname certificate signature more read decoders finished build output
          write write_index initial before (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        final_history == history))

val honest_actual (fuel:nat) (input_limit transcript_limit:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:Auth.builder{Auth.realizes transcript_limit build})
  (output:Output.builder{Output.realizes transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:C.secret) (origin:CS.connection_state{Derive.pending origin})
  (x:DH.functions{DH.realizes x}) (start:CS.handshake_start) (hello:SH.serverHello)
  (own peer:C.x25519_private) (shared:C.secret)
  (after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before origin /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        origin.cs_model.model_handshake.hs_start == Some start /\
        origin.cs_model.model_handshake.hs_server_hello == Some hello /\
        origin.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, x.public peer |) /\
        x.shared own (x.public peer) == Some shared /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        CS.negotiated_aead_alg origin.cs_model.model_handshake == alg /\
        origin.cs_model.model_config.config_server_name == hostname /\
        origin.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        origin.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        (let next = CM.derived_shared_secret_state origin shared in
         (Prefix.handshake_install next CS.TrafficRead).install_material.traffic_secret == server /\
         (Prefix.handshake_install next CS.TrafficWrite).install_material.traffic_secret == client /\
         (3 <= fuel ==>
           (let rest = snd (L.splitAt 6 steps) in
            Journal.scope input_limit transcript_limit key_limit signature_input_limit signature_limit rest /\
            Journal.policy read before.read_index before.received rest /\
            Flight.network_room rest /\
            HT.certificate_checks capacity rest /\
            Flight.receiving_prefix_receipt (Prefix.state next 2) after history final_history rest middle /\
            (middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
              B.length middle.cs_model.model_handshake.hs_transcript <= transcript_limit /\
              B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len) /\
            Output.completion_policy write write_index (snd (Flight.receiving_split rest))))))
      (ensures (
        let result = from_honest_hello fuel hostname certificate signature more read decoders finished build output
          write write_index initial before (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        final_history == history))

val honest_stream_actual (flight:BufferedFlight.server_flight) (fuel:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family ReceiveBounds.input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes ReceiveBounds.transcript_limit finished})
  (build:Auth.builder{Auth.realizes ReceiveBounds.transcript_limit build})
  (output:Output.builder{Output.realizes ReceiveBounds.transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (client server:C.secret) (origin:CS.connection_state{Derive.pending origin})
  (x:DH.functions{DH.realizes x}) (start:CS.handshake_start) (hello:SH.serverHello)
  (own peer:C.x25519_private) (shared:C.secret)
  (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before origin /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        origin.cs_model.model_handshake.hs_start == Some start /\
        origin.cs_model.model_handshake.hs_server_hello == Some hello /\
        origin.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, x.public peer |) /\
        x.shared own (x.public peer) == Some shared /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        CS.negotiated_aead_alg origin.cs_model.model_handshake == alg /\
        origin.cs_model.model_config.config_server_name == hostname /\
        origin.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        origin.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        origin.cs_model.model_handshake.hs_transcript == flight.hello /\
        FlightAuthentication.matches flight origin /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= signature_input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        (let next = CM.derived_shared_secret_state origin shared in
         (Prefix.handshake_install next CS.TrafficRead).install_material.traffic_secret == server /\
         (Prefix.handshake_install next CS.TrafficWrite).install_material.traffic_secret == client /\
         (3 <= fuel ==>
           (let rest = snd (L.splitAt 6 steps) in
            Stream.causal_reads flight alg server origin.cs_wire_log.raw_received rest /\
            Journal.policy read before.read_index before.received rest /\
            Flight.network_room rest /\ HT.certificate_checks capacity rest /\
            Output.completion_policy write write_index (snd (Flight.receiving_split rest))))))
      (ensures (
        let result = from_honest_hello fuel hostname certificate signature more read decoders finished build output
          write write_index initial before (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        final_history == history))

val hello_actual (fuel:nat) (input_limit transcript_limit:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:Auth.builder{Auth.realizes transcript_limit build})
  (output:Output.builder{Output.realizes transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (packet fragment:TLS.Types.bytes) (seen:bool) (suites:option (list TLS13.Types.cipher_suite))
  (client server:C.secret) (origin:CS.connection_state{HelloPrefix.pending origin})
  (x:DH.functions{DH.realizes x}) (start:CS.handshake_start)
  (hello:SH.serverHello{HelloWire.profile hello}) (own peer:C.x25519_private) (shared:C.secret)
  (after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status) (tail:B.bytes)
  : Lemma
      (requires Round.matches before origin /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        packet == E.from_bytes (HelloWire.packet hello) /\
        fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        seen == Some? origin.cs_model.model_handshake.hs_server_hello /\
        suites == Some start.start_cipher_suites /\
        origin.cs_model.model_handshake.hs_start == Some start /\
        origin.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, x.public peer |) /\
        x.shared own (x.public peer) == Some shared /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        origin.cs_model.model_config.config_server_name == hostname /\
        origin.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        origin.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (HT.received (E.to_bytes before.received) steps)
          (B.append origin.cs_wire_log.raw_received (B.append (HelloWire.packet hello) tail)) /\
        (match steps with
         | _::network::_ ->
           (match network.action with
            | HT.Network _ _ _ _ execution ->
              Read.policy read before.read_index before.received before.pending
                (Ghost.reveal execution.completed_drive_read_chunks)
            | _ -> True)
         | _ -> True) /\
        (let accepted = CM.received_server_hello_state origin hello (HelloWire.packet hello) in
         let next = CM.derived_shared_secret_state accepted shared in
         CS.negotiated_aead_alg accepted.cs_model.model_handshake == alg /\
         (Prefix.handshake_install next CS.TrafficRead).install_material.traffic_secret == server /\
         (Prefix.handshake_install next CS.TrafficWrite).install_material.traffic_secret == client /\
         (let reception = Hello.run fuel more read packet fragment seen suites before in
          4 <= fuel /\ reception.outcome == Run.Proceed ==>
            (let rest = snd (L.splitAt 8 steps) in
             Journal.scope input_limit transcript_limit key_limit signature_input_limit signature_limit rest /\
             Journal.policy read reception.next.read_index reception.next.received rest /\
             Flight.network_room rest /\
             HT.certificate_checks capacity rest /\
             Flight.receiving_prefix_receipt (Prefix.state next 2) after history final_history rest middle /\
             (middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
               B.length middle.cs_model.model_handshake.hs_transcript <= transcript_limit /\
               B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len) /\
             Output.completion_policy write write_index (snd (Flight.receiving_split rest))))))
      (ensures (
        let result = receive_hello fuel hostname certificate signature more read decoders finished build output
          write write_index initial before packet fragment seen suites (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        final_history == history))

val hello_stream_actual (flight:BufferedFlight.server_flight) (fuel:nat) (alg:C.aead_alg)
  (hostname anchors:B.bytes) (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit signature_input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit signature_input_limit signature_limit signature})
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family ReceiveBounds.input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes ReceiveBounds.transcript_limit finished})
  (build:Auth.builder{Auth.realizes ReceiveBounds.transcript_limit build})
  (output:Output.builder{Output.realizes ReceiveBounds.transcript_limit alg 0 output})
  (write:Write.writer) (write_index:nat) (initial:TLS.Types.bytes) (before:Run.state)
  (packet fragment:TLS.Types.bytes) (seen:bool) (suites:option (list TLS13.Types.cipher_suite))
  (client server:C.secret) (origin:CS.connection_state{HelloPrefix.pending origin})
  (x:DH.functions{DH.realizes x}) (start:CS.handshake_start)
  (hello:SH.serverHello{HelloWire.profile hello}) (own peer:C.x25519_private) (shared:C.secret)
  (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before origin /\ Auth.certificate_consistent before.authentication /\
        initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        packet == E.from_bytes (HelloWire.packet hello) /\
        fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        seen == Some? origin.cs_model.model_handshake.hs_server_hello /\
        suites == Some start.start_cipher_suites /\
        origin.cs_model.model_handshake.hs_start == Some start /\
        origin.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        start.start_client_key_share_private == Some own /\
        CS.server_hello_kex hello == Some (| C.KexX25519, x.public peer |) /\
        x.shared own (x.public peer) == Some shared /\
        origin.cs_model.model_handshake.hs_client_finished == None /\
        origin.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        origin.cs_model.model_config.config_server_name == hostname /\
        origin.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        origin.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        B.append origin.cs_model.model_handshake.hs_transcript
          (W.serialize_handshake (M.ServerHello hello)) == flight.hello /\
        FlightAuthentication.matches flight origin /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= signature_input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (HT.received (E.to_bytes before.received) steps)
          (B.append origin.cs_wire_log.raw_received
            (B.append (HelloWire.packet hello) (Stream.wire_prefix flight alg server 4))) /\
        (match steps with
         | _::network::_ ->
           (match network.action with
            | HT.Network _ _ _ _ execution ->
              Read.policy read before.read_index before.received before.pending
                (Ghost.reveal execution.completed_drive_read_chunks)
            | _ -> True)
         | _ -> True) /\
        (let accepted = CM.received_server_hello_state origin hello (HelloWire.packet hello) in
         let next = CM.derived_shared_secret_state accepted shared in
         CS.negotiated_aead_alg accepted.cs_model.model_handshake == alg /\
         (Prefix.handshake_install next CS.TrafficRead).install_material.traffic_secret == server /\
         (Prefix.handshake_install next CS.TrafficWrite).install_material.traffic_secret == client /\
         (let reception = Hello.run fuel more read packet fragment seen suites before in
          4 <= fuel /\ reception.outcome == Run.Proceed ==>
            (let rest = snd (L.splitAt 8 steps) in
             Journal.policy read reception.next.read_index reception.next.received rest /\
             Flight.network_room rest /\ HT.certificate_checks capacity rest /\
             Output.completion_policy write write_index (snd (Flight.receiving_split rest))))))
      (ensures (
        let result = receive_hello fuel hostname certificate signature more read decoders finished build output
          write write_index initial before packet fragment seen suites (E.encode client) (E.encode server) in
        result.output.status == last /\
        E.to_bytes result.output.sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.receiving.final_state.received == HT.received (E.to_bytes before.received) steps /\
        final_history == history))
