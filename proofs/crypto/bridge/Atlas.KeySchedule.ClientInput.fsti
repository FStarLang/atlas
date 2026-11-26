module Atlas.KeySchedule.ClientInput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HH = TLS13.Impl.Handle.Handshake
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Sem = TLS13.Wire.Semantics
module M = TLS13.Messages
module Finished = Atlas.KeySchedule.Finished
module E = Atlas.KeySchedule.Encoding
module Decode = Atlas.KeySchedule.RecordRead
module Records = Atlas.KeySchedule.Records
module Flight = Atlas.KeySchedule.ClientFlight
module Client = TLS13.Impl.Client
module Read = Atlas.KeySchedule.ReadReplay
module SZ = FStar.SizeT
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module L = FStar.List.Tot

type metadata = {
  client: bool;
  control: CS.connection_control_state;
  extensions_seen: bool;
  certificate_seen: bool;
  leaf_present: bool;
  certificate_verify_seen: bool;
  verify_input_present: bool;
  peer_validated: bool;
  finished_seen: bool;
  traffic_present: bool;
  master_present: bool
}

let structural (st:CS.connection_state) : metadata =
  let hs = st.cs_model.model_handshake in
  {client=st.cs_model.model_config.config_role = CS.ClientEndpoint;
   control=st.cs_model.model_control;
   extensions_seen=Some? hs.hs_encrypted_extensions;
   certificate_seen=Some? hs.hs_certificate;
   leaf_present=Some? hs.hs_buffers.hb_certificate_leaf_der;
   certificate_verify_seen=Some? hs.hs_certificate_verify;
   verify_input_present=Some? hs.hs_buffers.hb_certificate_verify_input;
   peer_validated=Some? hs.hs_validated_peer;
   finished_seen=Some? hs.hs_server_finished;
   traffic_present=Some? hs.hs_keys.ks_server_handshake_traffic;
   master_present=Some? hs.hs_keys.ks_master_secret}

let structurally_ready (state:metadata) (sequence length:nat) (msg:M.handshake_msg) (consumed:nat) : bool =
  state.client && sequence < 18446744073709551615 &&
  (match msg with
   | M.EncryptedExtensions _ ->
     state.control = CS.ControlHandshaking CS.HsServerHelloReceived &&
     not state.extensions_seen && state.traffic_present &&
     length + consumed <= Bounds.max_transcript_len
   | M.Certificate cert ->
     state.control = CS.ControlHandshaking CS.HsEncryptedExtensionsReceived &&
     not state.certificate_seen && not state.leaf_present &&
     not (L.isEmpty (Sem.certificate_entries cert)) &&
     length + consumed <= Bounds.max_transcript_len
   | M.CertificateVerify _ ->
     state.control = CS.ControlHandshaking CS.HsCertificateValidated &&
     not state.certificate_verify_seen && not state.verify_input_present && state.peer_validated &&
     length + consumed <= Bounds.max_transcript_len
   | M.Finished _ ->
     state.control = CS.ControlHandshaking CS.HsCertificateVerifyVerified &&
     not state.finished_seen && state.traffic_present && state.master_present &&
     length + 36 <= Bounds.max_transcript_len
   | _ -> false)

let ready (finished:Finished.builder) (state:metadata) (sequence:nat)
  (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret) (msg:M.handshake_msg) (consumed:nat) : bool =
  structurally_ready state sequence (L.length transcript) msg consumed &&
  (match msg with | M.Finished fin -> Finished.check finished transcript traffic (Finished.wire fin) | _ -> true)

val guard (limit:nat) (finished:Finished.builder{Finished.realizes limit finished})
  (st:CS.connection_state) (traffic:C.secret) (msg:M.handshake_msg) (consumed:nat)
  : Lemma
      (requires B.length st.cs_model.model_handshake.hs_transcript <= limit /\
        (match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
         | None -> True
         | Some material -> material.traffic_secret == traffic))
      (ensures HH.protected_receive_ready st msg consumed <==>
        ready finished (structural st) st.cs_model.model_record.record_read.seq
          (E.from_bytes st.cs_model.model_handshake.hs_transcript) (E.encode traffic) msg consumed)

let dispatch (decode:Decode.handshake_decoder) (finished:Finished.builder)
  (state:metadata) (sequence:nat) (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (input:TLS.Types.bytes) : CT.client_status & nat =
  match decode input traffic with
  | None -> CT.DecodeError,0
  | Some (count,fragment_len,msg) ->
    if count <= L.length input && ready finished state sequence transcript traffic msg fragment_len
    then CT.StepOk,count else CT.IllegalTransition,0

let reading (st:CS.connection_state) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) : prop =
  st.cs_model.model_record.record_read == Records.traffic_state TLS13.Record.Spec.Handshake alg sequence traffic /\
  (match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
   | None -> True
   | Some material -> material.traffic_secret == traffic)

val correspondence (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:Decode.handshake_decoder{Decode.handshake_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input:B.bytes)
  : Lemma
      (requires reading before alg sequence traffic /\ B.length input <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        not (TLS13.Wire.Spec.record_prefix_incomplete input) /\
        Flight.whole_input before input /\ Client.direct_execution before after response input)
      (ensures dispatch decode finished (structural before) sequence
        (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) (E.from_bytes input) ==
          (response.response.status, SZ.v response.consumed_len))

let scope (before:CS.connection_state) (limit:nat) (execution:BN.completed_drive) : GTot prop =
  match execution.completed_drive_outcome with
  | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
    B.length (BN.result_input input) <= limit /\ Flight.whole_input before (BN.result_input input)
  | _ -> True

val buffered (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:Decode.handshake_decoder{Decode.handshake_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (pending:B.bytes)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires reading before alg sequence traffic /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        scope before input_limit execution /\
        BN.completed_drive_correct before after old_network network old_app app execution /\
        BN.completed_drive_input pending execution /\
        not (BS.DriveExhausted? execution.completed_drive_outcome))
      (ensures
        (match execution.completed_drive_outcome with
         | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
           let response = received.DS.buffered_network_read.DS.network_read_buffer_resp in
           let input = BS.received_after pending (Ghost.reveal execution.completed_drive_read_chunks) in
           dispatch decode finished (structural before) sequence
             (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) (E.from_bytes input) ==
               (response.response.status, SZ.v response.consumed_len)
         | _ -> False))

type result = {
  input: Read.result;
  response: option (CT.client_status & nat)
}

let run (fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (decode:Decode.handshake_decoder) (finished:Finished.builder)
  (state:metadata) (sequence:nat) (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (received pending:TLS.Types.bytes) : result =
  let input = Read.run fuel more read index received pending in
  {input; response=(if input.Read.status = Read.ReadExhausted then None
    else Some (dispatch decode finished state sequence transcript traffic input.Read.pending))}

val actual (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (index:nat)
  (decode:Decode.handshake_decoder{Decode.handshake_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (received pending:TLS.Types.bytes)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires reading before alg sequence traffic /\ CT.connection_control_not_failed before /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        scope before input_limit execution /\
        Read.policy read index received pending (Ghost.reveal execution.completed_drive_read_chunks) /\
        BN.completed_drive_correct before after old_network network old_app app execution /\
        BN.completed_drive_input (E.to_bytes pending) execution /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes pending) /\
        Ghost.reveal execution.completed_drive_read_start == E.to_bytes received)
      (ensures run (SZ.v (Ghost.reveal execution.completed_drive_read_fuel))
        more read index decode finished (structural before) sequence
        (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) received pending ==
          {input={
             Read.received=E.from_bytes (BS.received_after (E.to_bytes received)
               (Ghost.reveal execution.completed_drive_read_chunks));
             Read.pending=E.from_bytes (BS.received_after (E.to_bytes pending)
               (Ghost.reveal execution.completed_drive_read_chunks));
             Read.chunks=L.map E.from_bytes (Ghost.reveal execution.completed_drive_read_chunks);
             Read.fuel_left=SZ.v (BS.drive_fuel_left execution.completed_drive_outcome);
             Read.status=(if BS.DriveExhausted? execution.completed_drive_outcome
               then Read.ReadExhausted else Read.InputReady)};
           response=(match execution.completed_drive_outcome with
             | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
               let response = input.DS.buffered_network_read.DS.network_read_buffer_resp in
               Some (response.response.status, SZ.v response.consumed_len)
             | _ -> None)})
