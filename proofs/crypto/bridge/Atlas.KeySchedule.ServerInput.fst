module Atlas.KeySchedule.ServerInput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module DW = TLS13.Impl.Parser.DecoderWF
module H = TLS13.Handshake.Spec
module M = TLS13.Messages
module G = TLS13.Wire.Generated.Finished
module W = TLS13.Wire.Spec
module RF = TLS13.Wire.Spec.Reveal.Finished
module E = Atlas.KeySchedule.Encoding
module Decode = Atlas.KeySchedule.RecordRead
module Finished = Atlas.KeySchedule.Finished
module Await = Atlas.KeySchedule.ServerAwaitFinished
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let wire (fin:G.finished)
  : Lemma (finished_wire fin == E.from_bytes (W.serialize_handshake (M.Finished fin))) =
  RF.lemma_serialize_finished_reveal fin;
  Seq.lemma_eq_elim (W.serialize_handshake (M.Finished fin))
    (B.append (B.of_list [20uy; 0uy; 0uy; 32uy]) fin)

let guard (before:CS.connection_state) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fin:G.finished) (raw:B.bytes)
  : Lemma
      (requires reading before alg sequence traffic /\
        CS.event_raw_delta_legal before.cs_model
          (ST.received_message_event (M.TlsHandshake (M.Finished fin))) B.empty raw)
      (ensures CM.can_receive_client_finished before fin raw <==>
        (ready (structural before) sequence (E.from_bytes before.cs_model.model_handshake.hs_transcript) /\
         H.verify_finished traffic (C.sha256 before.cs_model.model_handshake.hs_transcript) fin))
  =
  E.bytes_inverse before.cs_model.model_handshake.hs_transcript

let correspondence input_limit transcript_limit alg sequence more decode finished traffic
  before after response input =
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
  E.bytes_inverse input;
  Decode.message_correspondence input_limit alg sequence decode input traffic;
  if not (more (E.from_bytes input)) then
    match DW.buffered_message before.cs_model.model_record.record_read input with
    | None -> ()
    | Some (consumed, message) ->
      match message with
      | M.TlsHandshake (M.Finished fin) ->
        guard before alg sequence traffic fin (Seq.slice input 0 consumed);
        wire fin;
        Finished.check_finished transcript_limit finished before.cs_model.model_handshake.hs_transcript traffic fin
      | _ -> ()

let buffered input_limit transcript_limit alg sequence more decode finished traffic
  before after pending old_network network old_app app result =
  Await.conclusive before after pending old_network network old_app app result;
  match result.BN.completed_drive_outcome with
  | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
    Seq.lemma_eq_elim (BN.result_input received)
      (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks));
    correspondence input_limit transcript_limit alg sequence more decode finished traffic
      before after received.BN.buffered_network_read.BN.network_read_buffer_resp
      (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks))
  | _ -> ()

let actual input_limit transcript_limit alg sequence more read index decode finished traffic
  before after received pending old_network network old_app app execution =
  Await.replay more read index received pending before after old_network network old_app app execution;
  if not (BS.DriveExhausted? execution.BN.completed_drive_outcome) then
    buffered input_limit transcript_limit alg sequence more decode finished traffic
      before after (E.to_bytes pending) old_network network old_app app execution
