module Atlas.KeySchedule.ActiveServerInput

module F = Atlas.KeySchedule.ActiveIngress
module I = Atlas.KeySchedule.ServerInput
module A = Atlas.KeySchedule.ServerAwaitFinished
module D = Atlas.KeySchedule.RecordRead
module MAC = Atlas.KeySchedule.Finished
module R = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module DS = TLS13.Impl.Server.Driver.State
module BS = Common.BufferedStream
module SZ = FStar.SizeT
module L = FStar.List.Tot

let capacity = SZ.v DS.driver_rx_capacity

let drive (input history:B.bytes) (buffered:B.bytes{B.length buffered <= capacity})
  (width:nat -> nat) (fuel:nat) (decode:D.message_decoder) (finished:MAC.builder)
  (state:I.metadata) (sequence:nat) (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : I.result =
  let bytes = F.receive input history buffered capacity width fuel in
  {I.input=bytes; response=(if bytes.status = R.ReadExhausted then None else
    Some (I.dispatch R.record_more decode finished state sequence transcript traffic bytes.pending))}

let exact (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:D.message_decoder{D.message_realizes input_limit alg sequence decode})
  (finished:MAC.builder{MAC.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (input:B.bytes)
  (buffered:B.bytes{B.length buffered <= capacity}) (old_network network old_app app:B.bytes)
  (op:BN.completed_drive)
  : Lemma (requires (
      let chunks = Ghost.reveal op.completed_drive_read_chunks in
      I.reading before alg sequence traffic /\ capacity <= input_limit /\
      B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
      BN.completed_drive_correct before after old_network network old_app app op /\
      BN.completed_drive_input buffered op /\
      B.length (BS.received_after buffered chunks) <= capacity /\
      (exists tail. input == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (
      let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let history = Ghost.reveal op.completed_drive_read_start in
      let out = drive input history buffered (F.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel))
        decode finished (I.structural before) sequence (E.from_bytes before.cs_model.model_handshake.hs_transcript)
        (E.encode traffic) in
      out.input.chunks == L.map E.from_bytes chunks /\
      out.input.received == E.from_bytes (BS.received_after history chunks) /\
      out.input.pending == E.from_bytes (BS.received_after buffered chunks) /\
      out.input.fuel_left == SZ.v (BS.drive_fuel_left op.completed_drive_outcome) /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> out.response == None
       | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
         let resp = r.BN.buffered_network_read.network_read_buffer_resp in
         out.response == Some (resp.response.status,SZ.v resp.consumed_len)
       | _ -> False))) =
  let chunks = Ghost.reveal op.completed_drive_read_chunks in
  let initial = Ghost.reveal op.completed_drive_read_start in
  let fuel = SZ.v (Ghost.reveal op.completed_drive_read_fuel) in
  let left = SZ.v (BS.drive_fuel_left op.completed_drive_outcome) in
  R.record_more_realizes ();
  (match op.completed_drive_outcome with
   | BS.DriveExhausted -> ()
   | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
     FStar.Seq.lemma_eq_elim (BN.result_input r) (BS.received_after buffered chunks);
     I.buffered input_limit transcript_limit alg sequence R.record_more decode finished traffic
       before after buffered old_network network old_app app op
   | _ -> A.conclusive before after buffered old_network network old_app app op);
  F.native input initial buffered capacity chunks fuel left
