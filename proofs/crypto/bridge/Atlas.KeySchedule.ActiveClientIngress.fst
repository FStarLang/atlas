module Atlas.KeySchedule.ActiveClientIngress

module F = Atlas.KeySchedule.ActiveIngress
module R = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module SZ = FStar.SizeT
module L = FStar.List.Tot

let capacity = SZ.v DS.driver_rx_capacity

// This cut is before dispatch: pending includes read-ahead, even on rejection.
let exact (before after:CS.connection_state) (input:B.bytes)
  (buffered:B.bytes{B.length buffered <= capacity}) (old_network network old_app app:B.bytes)
  (op:BN.completed_drive)
  : Lemma (requires (
      let chunks = Ghost.reveal op.completed_drive_read_chunks in
      BN.completed_drive_correct before after old_network network old_app app op /\
      BN.completed_drive_input buffered op /\
      B.length (BS.received_after buffered chunks) <= capacity /\
      (exists tail. input == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (
      let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let history = Ghost.reveal op.completed_drive_read_start in
      let r = F.receive input history buffered capacity (F.widths chunks)
        (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) in
      r.chunks == L.map E.from_bytes chunks /\
      r.received == E.from_bytes (BS.received_after history chunks) /\
      r.pending == E.from_bytes (BS.received_after buffered chunks) /\
      r.fuel_left == SZ.v (BS.drive_fuel_left op.completed_drive_outcome) /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> r.status == R.ReadExhausted
       | BS.DriveYield net _ _ _ | BS.DriveReject net _ _ ->
         r.status == R.InputReady /\ E.to_bytes r.pending == BN.result_input net
       | _ -> False))) =
  let chunks = Ghost.reveal op.completed_drive_read_chunks in
  let pending = BS.received_after buffered chunks in
  (match op.completed_drive_outcome with
   | BS.DriveExhausted -> ()
   | BS.DriveYield net _ _ _ | BS.DriveReject net _ _ ->
     FStar.Seq.lemma_eq_elim (BN.result_input net) pending
   | _ -> false_elim ());
  E.bytes_inverse pending;
  F.native input (Ghost.reveal op.completed_drive_read_start) buffered capacity chunks
    (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) (SZ.v (BS.drive_fuel_left op.completed_drive_outcome))
