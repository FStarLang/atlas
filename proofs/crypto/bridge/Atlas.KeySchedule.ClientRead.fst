module Atlas.KeySchedule.ClientRead

module B = TLS13.Bytes
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let actual fuel more read index received pending before after old_network network old_app app result =
  let saved = ID.indefinite_description_ghost B.bytes (fun suffix ->
    Seq.equal (Ghost.reveal result.BN.completed_drive_read_start)
      (B.append before.cs_wire_log.raw_received suffix) /\
    BN.completed_drive_input suffix result) in
  Seq.lemma_eq_elim (E.to_bytes received) (B.append before.cs_wire_log.raw_received saved);
  SP.lemma_append_inj before.cs_wire_log.raw_received (E.to_bytes pending)
    before.cs_wire_log.raw_received saved;
  let chunks = Ghost.reveal result.completed_drive_read_chunks in
  (match result.completed_drive_outcome with
   | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
     Seq.lemma_eq_elim (BN.result_input input) (BS.received_after (E.to_bytes pending) chunks)
   | _ -> ());
  Read.journal fuel (SZ.v (BS.drive_fuel_left result.completed_drive_outcome))
    more read index received pending chunks
