module Atlas.KeySchedule.ClientRead

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

val actual (fuel:nat) (more:Read.classifier{Read.realizes more})
  (read:Read.reader) (index:nat) (received pending:TLS.Types.bytes)
  (before after:CS.connection_state) (old_network network old_app app:B.bytes)
  (result:BN.completed_drive)
  : Lemma
      (requires CT.connection_control_not_failed before /\
        BN.completed_drive_correct before after old_network network old_app app result /\
        Ghost.reveal result.completed_drive_read_start == E.to_bytes received /\
        SZ.v (Ghost.reveal result.completed_drive_read_fuel) == fuel /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes pending) /\
        Read.policy read index received pending (Ghost.reveal result.completed_drive_read_chunks))
      (ensures
        Read.run fuel more read index received pending ==
          {Read.received=E.from_bytes
             (BS.received_after (E.to_bytes received) (Ghost.reveal result.completed_drive_read_chunks));
           Read.pending=E.from_bytes
             (BS.received_after (E.to_bytes pending) (Ghost.reveal result.completed_drive_read_chunks));
           Read.chunks=L.map E.from_bytes (Ghost.reveal result.completed_drive_read_chunks);
           Read.fuel_left=SZ.v (BS.drive_fuel_left result.completed_drive_outcome);
           Read.status=(if BS.DriveExhausted? result.completed_drive_outcome
             then Read.ReadExhausted else Read.InputReady)})
