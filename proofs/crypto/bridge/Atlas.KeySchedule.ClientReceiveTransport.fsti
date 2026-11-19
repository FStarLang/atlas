module Atlas.KeySchedule.ClientReceiveTransport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module E = Atlas.KeySchedule.Encoding
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Finished = Atlas.KeySchedule.Finished
module Read = Atlas.KeySchedule.ReadReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BT = Common.BufferedTCP
module SZ = FStar.SizeT

let consumed (result:Receive.result) : nat =
  match result.receive.Input.response with
  | Some (CT.StepOk,count) -> count
  | _ -> 0

let pending (result:Receive.result) : TLS.Types.bytes =
  E.from_bytes (BT.drop (E.to_bytes result.receive.Input.input.Read.pending) (consumed result))

val recombine (prefix input:B.bytes) (count:nat)
  : Lemma
      (B.append (B.append prefix (BT.take input count)) (BT.drop input count) == B.append prefix input)

val actual (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (index:nat)
  (decode:Receive.decoder{Receive.realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (received buffered:TLS.Types.bytes)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires Input.reading before alg sequence traffic /\ CT.connection_control_not_failed before /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        Input.scope before input_limit execution /\
        Read.policy read index received buffered (Ghost.reveal execution.completed_drive_read_chunks) /\
        BN.completed_drive_correct before after old_network network old_app app execution /\
        BN.completed_drive_input (E.to_bytes buffered) execution /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes buffered) /\
        Ghost.reveal execution.completed_drive_read_start == E.to_bytes received)
      (ensures (
        let result = Receive.run (SZ.v (Ghost.reveal execution.completed_drive_read_fuel))
          more read index decode finished (Receive.project before) (E.encode traffic) received buffered in
        B.append after.cs_wire_log.raw_received (E.to_bytes (pending result)) ==
          E.to_bytes result.receive.Input.input.Read.received))

val input_matches (before:CS.connection_state) (received buffered:TLS.Types.bytes)
  (execution:BN.completed_drive)
  : Lemma
      (requires CT.connection_control_not_failed before /\
        BN.completed_drive_received_input before execution /\
        Ghost.reveal execution.completed_drive_read_start == E.to_bytes received /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes buffered))
      (ensures BN.completed_drive_input (E.to_bytes buffered) execution)
