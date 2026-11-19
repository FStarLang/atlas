module Atlas.KeySchedule.ClientReceive

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module Client = TLS13.Impl.Client
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module Decode = Atlas.KeySchedule.RecordRead
module Input = Atlas.KeySchedule.ClientInput
module Finished = Atlas.KeySchedule.Finished
module Flight = Atlas.KeySchedule.ClientFlight
module L = FStar.List.Tot
module SZ = FStar.SizeT
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Read = Atlas.KeySchedule.ReadReplay

type decoder = TLS.Types.bytes -> TLS.Secrets.secret ->
  Tot (option (nat & nat & M.handshake_msg & TLS.Types.bytes))

let specification (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (input:B.bytes)
  : GTot (option (nat & nat & M.handshake_msg & TLS.Types.bytes)) =
  match Decode.decode_handshake alg sequence traffic input with
  | None -> None
  | Some (count,fragment_len,msg) ->
    Some (count,fragment_len,msg,E.from_bytes (W.serialize_handshake msg))

let realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (decode:decoder) : prop =
  forall (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    L.length input <= limit ==>
      decode input traffic == specification alg sequence (E.decode traffic) (E.to_bytes input)

val concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (decode:decoder{realizes limit alg sequence decode})

let messages (decode:decoder) : Decode.handshake_decoder =
  fun input traffic ->
    match decode input traffic with
    | None -> None
    | Some (count,fragment_len,msg,_) -> Some (count,fragment_len,msg)

val messages_realize (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:decoder{realizes limit alg sequence decode})
  : Lemma (Decode.handshake_realizes limit alg sequence (messages decode))

type state = {
  metadata: Input.metadata;
  sequence: nat;
  transcript: TLS.Types.bytes
}

let project (st:CS.connection_state) : state =
  {metadata=Input.structural st;
   sequence=st.cs_model.model_record.record_read.seq;
   transcript=E.from_bytes st.cs_model.model_handshake.hs_transcript}

let failed (before:state) (error:TLS13.Types.tls_error) : state =
  {before with metadata={before.metadata with Input.control=CS.ControlFailed error}}

let accepted (before:state) (msg:M.handshake_msg) (wire:TLS.Types.bytes) : state =
  let metadata = before.metadata in
  let metadata =
    match msg with
    | M.EncryptedExtensions _ ->
      {metadata with Input.control=CS.ControlHandshaking CS.HsEncryptedExtensionsReceived;
        Input.extensions_seen=true}
    | M.Certificate _ ->
      {metadata with Input.control=CS.ControlHandshaking CS.HsCertificateReceived;
        Input.certificate_seen=true; Input.leaf_present=true}
    | M.CertificateVerify _ ->
      {metadata with Input.control=CS.ControlHandshaking CS.HsCertificateVerifyReceived;
        Input.certificate_verify_seen=true; Input.verify_input_present=true}
    | M.Finished _ ->
      {metadata with Input.control=CS.ControlHandshaking CS.HsServerFinishedVerified;
        Input.finished_seen=true}
    | _ -> metadata in
  {metadata;
   sequence=(if M.Finished? msg then 0 else before.sequence + 1);
   transcript=E.from_bytes (B.append (E.to_bytes before.transcript) (E.to_bytes wire))}

let advance (decode:decoder) (finished:Finished.builder) (before:state)
  (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes) : state =
  match decode input traffic with
  | None -> failed before CM.tls_decode_error
  | Some (count,fragment_len,msg,wire) ->
    if count <= L.length input &&
      Input.ready finished before.metadata before.sequence before.transcript traffic msg fragment_len
    then accepted before msg wire
    else failed before CM.tls_unexpected_message_error

val correspondence (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:decoder{realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input:B.bytes)
  : Lemma
      (requires Input.reading before alg sequence traffic /\ B.length input <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        not (W.record_prefix_incomplete input) /\
        Flight.whole_input before input /\ Client.direct_execution before after response input)
      (ensures
        advance decode finished (project before) (E.encode traffic) (E.from_bytes input) == project after /\
        Input.dispatch (messages decode) finished (Input.structural before) sequence
          (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) (E.from_bytes input) ==
          (response.response.status, SZ.v response.consumed_len))

type result = {
  receive: Input.result;
  final_state: state
}

let run (fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (decode:decoder) (finished:Finished.builder) (before:state)
  (traffic:TLS.Secrets.secret) (received pending:TLS.Types.bytes) : result =
  let receive = Input.run fuel more read index (messages decode) finished
    before.metadata before.sequence before.transcript traffic received pending in
  {receive; final_state=(if None? receive.Input.response then before
    else advance decode finished before traffic receive.Input.input.Read.pending)}

val actual (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (index:nat)
  (decode:decoder{realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (received pending:TLS.Types.bytes)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires Input.reading before alg sequence traffic /\ CT.connection_control_not_failed before /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        Input.scope before input_limit execution /\
        Read.policy read index received pending (Ghost.reveal execution.completed_drive_read_chunks) /\
        BN.completed_drive_correct before after old_network network old_app app execution /\
        BN.completed_drive_input (E.to_bytes pending) execution /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes pending) /\
        Ghost.reveal execution.completed_drive_read_start == E.to_bytes received)
      (ensures (
        let result = run (SZ.v (Ghost.reveal execution.completed_drive_read_fuel))
          more read index decode finished (project before) (E.encode traffic) received pending in
        result.final_state == project after /\
        result.receive.Input.response ==
          (match execution.completed_drive_outcome with
           | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
             let response = input.TLS13.Impl.Client.Driver.State.buffered_network_read.network_read_buffer_resp in
             Some (response.response.status, SZ.v response.consumed_len)
           | _ -> None)))

type decoder_family = sequence:nat{sequence < 4} -> Tot decoder

let realizes_family (limit:nat) (alg:C.aead_alg) (family:decoder_family) : prop =
  forall (sequence:nat{sequence < 4}). realizes limit alg sequence (family sequence)

val concrete_family (limit:nat) (alg:C.aead_alg)
  : GTot (family:decoder_family{realizes_family limit alg family})
