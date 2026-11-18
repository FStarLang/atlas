module Atlas.KeySchedule.ClientInput

module M = TLS13.Messages
module Finished = Atlas.KeySchedule.Finished
module DW = TLS13.Impl.Parser.DecoderWF
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module Decode = Atlas.KeySchedule.RecordRead
module CS = TLS13.Spec.StateMachine
module Client = TLS13.Impl.Client
module DR = TLS13.Impl.Client.DrainReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module E = Atlas.KeySchedule.Encoding
module ClientRead = Atlas.KeySchedule.ClientRead
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let guard limit finished st traffic msg consumed =
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate cert ->
    (match TLS13.Wire.Semantics.certificate_entries cert with | [] -> () | _::_ -> ())
  | M.CertificateVerify _ -> ()
  | M.Finished fin ->
    Finished.wire_realizes fin;
    Finished.check_finished limit finished st.cs_model.model_handshake.hs_transcript traffic fin
  | _ -> ()

let correspondence input_limit transcript_limit alg sequence decode finished traffic
  before after response input =
  Decode.handshake_correspondence input_limit alg sequence decode input traffic;
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count,_,pt) ->
    (match W.parse_tls_message pt.M.content_type pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       guard transcript_limit finished before traffic msg (B.length pt.M.fragment);
       (match msg with
        | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ()
        | _ -> false_elim ())
     | _ -> false_elim ())

let buffered input_limit transcript_limit alg sequence decode finished traffic
  before after pending old_network network old_app app execution =
  match execution.BN.completed_drive_outcome with
  | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
    let response = received.DS.buffered_network_read.DS.network_read_buffer_resp in
    let input = BN.result_input received in
    let middle = ID.indefinite_description_ghost CS.connection_state
      (fun middle -> Client.coalesced_execution before middle response input old_network network old_app app /\
        DR.completed middle after) in
    (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
     | None -> ()
     | Some _ -> ());
    assert (Client.direct_execution before middle response input);
    Seq.lemma_eq_elim input (BS.received_after pending (Ghost.reveal execution.completed_drive_read_chunks));
    correspondence input_limit transcript_limit alg sequence decode finished traffic before middle response input
  | _ -> ()

let actual input_limit transcript_limit alg sequence more read index decode finished traffic
  before after received pending old_network network old_app app execution =
  ClientRead.actual (SZ.v (Ghost.reveal execution.BN.completed_drive_read_fuel))
    more read index received pending before after old_network network old_app app execution;
  if not (BS.DriveExhausted? execution.completed_drive_outcome) then
    buffered input_limit transcript_limit alg sequence decode finished traffic
      before after (E.to_bytes pending) old_network network old_app app execution
