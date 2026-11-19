module Atlas.KeySchedule.ClientReceiveJournal

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Bounds = TLS13.Impl.ConnectionState.Bounds
module X = TLS13.X509.Spec
module BS = Common.BufferedStream
module L = FStar.List.Tot
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Round = Atlas.KeySchedule.ClientReceiveRound
module Frame = Atlas.KeySchedule.ClientReceiveFrame
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Finished = Atlas.KeySchedule.Finished
module Flight = Atlas.KeySchedule.ClientFinished
module BufferedFlight = Atlas.KeySchedule.ClientFlight
module Read = Atlas.KeySchedule.ReadReplay

let rec scope (input_limit transcript_limit key_limit signature_input_limit signature_limit:nat)
  (steps:list HT.step) : GTot prop (decreases steps) =
  match steps with
  | [] -> True
  | first::rest ->
    if Flight.receiving_control first.before then
      (match first.action with
       | HT.Local _ _ _ ->
         Signature.ready (Input.structural first.before)
           first.before.cs_model.model_handshake.hs_certificate_verify_verified ==>
         Auth.signature_scope key_limit signature_input_limit signature_limit (Auth.project first.before)
       | HT.Network _ _ _ _ execution ->
         B.length first.before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
         Input.scope first.before input_limit execution
       | HT.Drained -> True) /\
      scope input_limit transcript_limit key_limit signature_input_limit signature_limit rest
    else True

let rec policy (read:Read.reader) (index:nat) (received:TLS.Types.bytes)
  (steps:list HT.step) : GTot prop (decreases steps) =
  match steps with
  | [] -> True
  | first::rest ->
    if Flight.receiving_control first.before then
      match first.action with
      | HT.Network _ _ _ _ execution ->
        (forall (pending:TLS.Types.bytes).
          E.to_bytes received == B.append first.before.cs_wire_log.raw_received (E.to_bytes pending) ==>
          Read.policy read index received pending (Ghost.reveal execution.completed_drive_read_chunks)) /\
        policy read (index + L.length (Ghost.reveal execution.completed_drive_read_chunks))
          (E.from_bytes (BS.received_after (E.to_bytes received)
            (Ghost.reveal execution.completed_drive_read_chunks))) rest
      | _ -> policy read index received rest
    else True

val scope_networks (input_limit transcript_limit key_limit signature_input_limit signature_limit:nat)
  (steps:list HT.step)
  : Lemma
      (requires scope input_limit transcript_limit key_limit signature_input_limit signature_limit steps /\
        Flight.receiving (fst (Flight.receiving_split steps)))
      (ensures BufferedFlight.whole_networks (fst (Flight.receiving_split steps)))
      (decreases steps)

let stopped (middle:CS.connection_state) (last:DS.driver_workflow_status) : Run.stop =
  if middle.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedVerified
  then Run.FlightReceived
  else if last = DS.DriverWorkflowExhausted then Run.Exhausted
  else Run.AuthenticationOrInputRejected

let rec rounds (steps:list HT.step) : GTot nat =
  match steps with
  | [] -> 0
  | [_] -> 1
  | _::_::rest -> 1 + rounds rest

let rec reads (steps:list HT.step) : GTot nat =
  match steps with
  | [] -> 0
  | first::rest ->
    (match first.action with
     | HT.Network _ _ _ _ execution -> L.length (Ghost.reveal execution.completed_drive_read_chunks)
     | _ -> 0) + reads rest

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
  (build:Auth.builder{Auth.realizes transcript_limit build}) (traffic:C.secret)
  (before:Run.state) (st0 after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before st0 /\ Frame.frame alg traffic st0 /\ not (Run.failed before) /\
        Auth.certificate_consistent before.authentication /\
        st0.cs_model.model_config.config_server_name == hostname /\
        st0.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        st0.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        scope input_limit transcript_limit key_limit signature_input_limit signature_limit steps /\
        policy read before.read_index before.received steps /\
        HT.certificate_checks capacity steps /\
        HT.reads_from (E.to_bytes before.received) steps /\
        HT.follows st0 after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        Flight.receiving_prefix_receipt st0 after history final_history steps middle)
      (ensures (
        let result = Run.run fuel hostname certificate signature more read decoders finished build (E.encode traffic) before in
        Round.matches result.final_state middle /\
        result.final_state.received ==
          E.from_bytes (HT.received (E.to_bytes before.received) (fst (Flight.receiving_split steps))) /\
        result.final_state.read_index == before.read_index + reads (fst (Flight.receiving_split steps)) /\
        rounds (fst (Flight.receiving_split steps)) <= fuel /\
        result.remaining == fuel - rounds (fst (Flight.receiving_split steps)) /\
        result.stopped == stopped middle last /\
        (result.stopped <> Run.FlightReceived ==>
          snd (Flight.receiving_split steps) == [] /\ last <> DS.DriverWorkflowOk)))
      (decreases steps)

val finished_tail (fuel:nat) (alg:C.aead_alg) (traffic:C.secret)
  (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Frame.frame alg traffic before /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        Flight.receiving_prefix_receipt before after history final_history steps middle /\
        middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
      (ensures rounds (fst (Flight.receiving_split steps)) <= fuel /\
        Workflow.replay_status (fuel - rounds (fst (Flight.receiving_split steps)))
          after (snd (Flight.receiving_split steps)) == Some last)
