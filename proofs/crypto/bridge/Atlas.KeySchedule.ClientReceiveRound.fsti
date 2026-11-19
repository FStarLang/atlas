module Atlas.KeySchedule.ClientReceiveRound

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module Bounds = TLS13.Impl.ConnectionState.Bounds
module X = TLS13.X509.Spec
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Local = Atlas.KeySchedule.ClientAuthenticationLocal
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Finished = Atlas.KeySchedule.Finished
module Flight = Atlas.KeySchedule.ClientFinished
module Read = Atlas.KeySchedule.ReadReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module SZ = FStar.SizeT
module L = FStar.List.Tot

let matches (public:Run.state) (actual:CS.connection_state) : prop =
  public.public == Receive.project actual /\
  public.authentication == Auth.project actual /\
  E.to_bytes public.received == B.append actual.cs_wire_log.raw_received (E.to_bytes public.pending)

val encoded_count (chunks:list B.bytes)
  : Lemma (L.length (L.map E.from_bytes chunks) == L.length chunks)
      (decreases chunks)

val drained (before:Run.state) (step:HT.step)
  : Lemma
      (requires matches before step.before /\ HT.valid step /\ HT.Drained? step.action /\
        CS.protected_handshake_buffer_empty step.before.cs_model)
      (ensures matches before step.after /\ step.after == step.before /\
        step.final_history == step.history)

val network (fuel:pos) (input_limit transcript_limit:nat) (alg:C.aead_alg)
  (sequence:nat{sequence < 4}) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (decoders:Receive.decoder_family{Receive.realizes_family input_limit alg decoders})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:Auth.builder{Auth.realizes transcript_limit build}) (traffic:C.secret)
  (before:Run.state) (st0 st1:CS.connection_state)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires matches before st0 /\
        not (Local.run hostname certificate signature before.public before.authentication).selected /\
        Run.position before.public.metadata.control == Some sequence /\
        Input.reading st0 alg sequence traffic /\ CT.connection_control_not_failed st0 /\
        CS.protected_handshake_buffer_empty st0.cs_model /\
        B.length st0.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        Input.scope st0 input_limit execution /\
        Read.policy read before.read_index before.received before.pending
          (Ghost.reveal execution.completed_drive_read_chunks) /\
        BN.completed_drive_correct st0 st1 old_network network old_app app execution /\
        Ghost.reveal execution.completed_drive_read_start == E.to_bytes before.received /\
        SZ.v (Ghost.reveal execution.completed_drive_read_fuel) == fuel)
      (ensures (
        let result = Run.round fuel hostname certificate signature more read decoders finished build
          (E.encode traffic) before in
        matches result.next st1 /\
        result.next.read_index == before.read_index + L.length (Ghost.reveal execution.completed_drive_read_chunks) /\
        result.next.received ==
          E.from_bytes (BS.received_after (E.to_bytes before.received)
            (Ghost.reveal execution.completed_drive_read_chunks)) /\
        result.outcome ==
          (match execution.completed_drive_outcome with
           | BS.DriveYield _ _ _ _ -> Run.Proceed
           | BS.DriveReject _ _ _ -> Run.Rejected
           | BS.DriveExhausted -> Run.InputExhausted
           | _ -> Run.OutsideProfile)))

val local (fuel:pos) (hostname anchors:B.bytes) (time:nat)
  (capacity:nat{capacity <= Bounds.max_public_key_len})
  (certificate:Certificate.verifier{
    Certificate.realizes Certificate.wire_bound Certificate.wire_bound
      hostname anchors time capacity certificate})
  (key_limit input_limit signature_limit:nat)
  (signature:Signature.verifier{Signature.realizes key_limit input_limit signature_limit signature})
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret)
  (before:Run.state) (step:HT.step)
  : Lemma
      (requires matches before step.before /\ HT.valid step /\ Local.receiving step.before /\
        Flight.completion_frame step.before /\ HT.certificate_checks capacity [step] /\
        Auth.certificate_consistent before.authentication /\
        step.before.cs_model.model_config.config_server_name == hostname /\
        step.before.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        step.before.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        (Signature.ready before.public.metadata before.authentication.signature_verified ==>
          Auth.signature_scope key_limit input_limit signature_limit before.authentication) /\
        (match step.action with
         | HT.Local action _ _ -> action.ready_local_action.next_local_ready
         | _ -> False))
      (ensures (
        let result = Run.round fuel hostname certificate signature more read decoders finished build traffic before in
        (Local.run hostname certificate signature before.public before.authentication).selected /\
        matches result.next step.after /\
        result.next.received == before.received /\ result.next.pending == before.pending /\
        result.next.read_index == before.read_index /\
        result.outcome == (if HT.continuing step.action then Run.Proceed else Run.Rejected) /\
        step.final_history == step.history /\ HT.write_complete step.action /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent))
