module Atlas.KeySchedule.ServerInput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module Bounds = TLS13.Impl.ConnectionState.Bounds
module R = TLS13.Record.Spec
module M = TLS13.Messages
module T = TLS13.Types
module E = Atlas.KeySchedule.Encoding
module Records = Atlas.KeySchedule.Records
module Decode = Atlas.KeySchedule.RecordRead
module Finished = Atlas.KeySchedule.Finished
module Read = Atlas.KeySchedule.ReadReplay
module Await = Atlas.KeySchedule.ServerAwaitFinished
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module G = TLS13.Wire.Generated.Finished
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type metadata = {
  finished_seen: bool;
  master_present: bool;
  application_present: bool
}

let structural (st:CS.connection_state) : metadata =
  {finished_seen=Some? st.cs_model.model_handshake.hs_client_finished;
   master_present=Some? st.cs_model.model_handshake.hs_keys.ks_master_secret;
   application_present=Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic}

let ready (state:metadata) (sequence:nat) (transcript:TLS.Types.bytes) : bool =
  not state.finished_seen && state.master_present && state.application_present &&
  sequence < 18446744073709551615 && L.length transcript + 36 <= Bounds.max_transcript_len

let finished_wire (fin:G.finished) : TLS.Types.bytes =
  E.from_bytes (B.append (B.of_list [20uy; 0uy; 0uy; 32uy]) fin)

let dispatch (more:Read.classifier) (decode:Decode.message_decoder) (finished:Finished.builder)
  (state:metadata) (sequence:nat) (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (input:TLS.Types.bytes) : ST.server_status & nat =
  if more input then (ST.NeedMoreInput, 0)
  else
    match decode input traffic with
    | None -> (ST.DecodeError, 0)
    | Some (consumed, message) ->
      match message with
      | M.TlsHandshake (M.Finished fin) ->
        if consumed <= L.length input && ready state sequence transcript &&
          Finished.check finished transcript traffic (finished_wire fin)
        then (ST.StepOk, consumed) else (ST.IllegalTransition, 0)
      | M.TlsChangeCipherSpec -> (ST.StepOk, consumed)
      | M.TlsAlert alert ->
        if alert = T.Close_notify then (ST.IllegalTransition, 0)
        else (ST.ConnectionFailed, consumed)
      | _ -> (ST.IllegalTransition, 0)

let reading (st:CS.connection_state) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) : prop =
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
    Some (CS.traffic_key_material_for_secret alg traffic) /\
  st.cs_model.model_record.record_read == Records.traffic_state R.Handshake alg sequence traffic

val correspondence (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more})
  (decode:Decode.message_decoder{Decode.message_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (response:ST.server_buffer_response)
  (input:B.bytes)
  : Lemma
      (requires reading before alg sequence traffic /\
        B.length input <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        SN.decoded_input_result before after response input)
      (ensures dispatch more decode finished (structural before) sequence
        (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) (E.from_bytes input) ==
          (response.response.status, SZ.v response.consumed_len))

val buffered (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more})
  (decode:Decode.message_decoder{Decode.message_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (pending:B.bytes)
  (old_network network old_app app:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires reading before alg sequence traffic /\
        B.length (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks)) <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        BN.completed_drive_correct before after old_network network old_app app result /\
        BN.completed_drive_input pending result /\
        not (BS.DriveExhausted? result.completed_drive_outcome))
      (ensures
        (match result.completed_drive_outcome with
         | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
           let response = received.BN.buffered_network_read.BN.network_read_buffer_resp in
           let input = BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks) in
           dispatch more decode finished (structural before) sequence
             (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) (E.from_bytes input) ==
               (response.response.status, SZ.v response.consumed_len)
         | _ -> False))

type result = {
  input: Read.result;
  response: option (ST.server_status & nat)
}

let run (fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (decode:Decode.message_decoder) (finished:Finished.builder)
  (state:metadata) (sequence:nat) (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (received pending:TLS.Types.bytes) : result =
  let input = Read.run fuel more read index received pending in
  {input; response=(if input.Read.status = Read.ReadExhausted then None
    else Some (dispatch more decode finished state sequence transcript traffic input.Read.pending))}

val actual (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (index:nat)
  (decode:Decode.message_decoder{Decode.message_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (before after:CS.connection_state) (received pending:TLS.Types.bytes)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires reading before alg sequence traffic /\
        B.length (BS.received_after (E.to_bytes pending)
          (Ghost.reveal execution.completed_drive_read_chunks)) <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        Read.policy read index received pending (Ghost.reveal execution.completed_drive_read_chunks) /\
        BN.completed_drive_correct before after old_network network old_app app execution /\
        BN.completed_drive_input (E.to_bytes pending) execution /\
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
               let response = input.BN.buffered_network_read.BN.network_read_buffer_resp in
               Some (response.response.status, SZ.v response.consumed_len)
             | _ -> None)})
