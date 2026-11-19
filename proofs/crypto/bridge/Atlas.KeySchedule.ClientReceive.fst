module Atlas.KeySchedule.ClientReceive

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HH = TLS13.Impl.Handle.Handshake
module DW = TLS13.Impl.Parser.DecoderWF
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Input = Atlas.KeySchedule.ClientInput
module L = FStar.List.Tot
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module DR = TLS13.Impl.Client.DrainReplay
module Client = TLS13.Impl.Client
module Flight = Atlas.KeySchedule.ClientFlight
module DS = TLS13.Impl.Client.Driver.State
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete limit alg sequence =
  let table = F.tabulate2 limit 32
    (fun input traffic ->
      let key = E.to_bytes traffic in
      if B.length key = 32 then specification alg sequence key (E.to_bytes input)
      else None) None in
  let decode (input:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
    : option (nat & nat & M.handshake_msg & TLS.Types.bytes) =
    table input (E.unbits traffic) in
  let law (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma
        (L.length input <= limit ==>
          decode input traffic == specification alg sequence (E.decode traffic) (E.to_bytes input))
    = () in
  FStar.Classical.forall_intro (fun input -> FStar.Classical.forall_intro (law input));
  decode

let messages_realize limit alg sequence decode =
  let law (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma
        (L.length input <= limit ==>
          messages decode input traffic ==
            Atlas.KeySchedule.RecordRead.decode_handshake alg sequence (E.decode traffic) (E.to_bytes input))
    =
    match Atlas.KeySchedule.RecordRead.decode_handshake alg sequence (E.decode traffic) (E.to_bytes input) with
    | None -> ()
    | Some _ -> () in
  FStar.Classical.forall_intro (fun input -> FStar.Classical.forall_intro (law input))

private let handler (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes)
  : Lemma
      (requires HH.protected_receive_result before after response msg consumed raw /\
        (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg))
      (ensures project after ==
        (if response.status = CT.StepOk
         then accepted (project before) msg (E.from_bytes (W.serialize_handshake msg))
         else failed (project before) TLS13.Impl.ConnectionState.Model.tls_unexpected_message_error))
  =
  E.bytes_inverse before.cs_model.model_handshake.hs_transcript;
  E.bytes_inverse (W.serialize_handshake msg);
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate cert ->
    (match TLS13.Wire.Semantics.certificate_entries cert with | [] -> () | _::_ -> ())
  | M.CertificateVerify _ -> ()
  | M.Finished _ ->
    (match before.cs_model.model_handshake.hs_keys.ks_master_secret with | None -> () | Some _ -> ())
  | _ -> false_elim ()

let correspondence input_limit transcript_limit alg sequence decode finished traffic
  before after response input =
  E.bytes_inverse input;
  E.decode_encode traffic;
  messages_realize input_limit alg sequence decode;
  Input.correspondence input_limit transcript_limit alg sequence (messages decode) finished traffic
    before after response input;
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count,_,pt) ->
    (match W.parse_tls_message pt.M.content_type pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       (match msg with
        | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ ->
          handler before after response.response msg (B.length pt.M.fragment) (Seq.slice input 0 count)
        | _ -> false_elim ())
     | _ -> false_elim ())

let actual input_limit transcript_limit alg sequence more read index decode finished traffic
  before after received pending old_network network old_app app execution =
  messages_realize input_limit alg sequence decode;
  Input.actual input_limit transcript_limit alg sequence more read index (messages decode) finished traffic
    before after received pending old_network network old_app app execution;
  match execution.BN.completed_drive_outcome with
  | BS.DriveYield received_input _ _ _ | BS.DriveReject received_input _ _ ->
    let response = received_input.DS.buffered_network_read.DS.network_read_buffer_resp in
    let input = BN.result_input received_input in
    let middle = ID.indefinite_description_ghost CS.connection_state
      (fun middle -> Client.coalesced_execution before middle response input old_network network old_app app /\
        DR.completed middle after) in
    (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
     | None -> ()
     | Some _ -> ());
    assert (Client.direct_execution before middle response input);
    Flight.direct_empty before middle response input;
    Flight.empty_drain middle after;
    Seq.lemma_eq_elim input
      (BS.received_after (E.to_bytes pending) (Ghost.reveal execution.completed_drive_read_chunks));
    correspondence input_limit transcript_limit alg sequence decode finished traffic before middle response input
  | _ -> ()

let concrete_family limit alg =
  let first = concrete limit alg 0 in
  let second = concrete limit alg 1 in
  let third = concrete limit alg 2 in
  let fourth = concrete limit alg 3 in
  let family (sequence:nat{sequence < 4}) : Tot decoder =
    if sequence = 0 then first
    else if sequence = 1 then second
    else if sequence = 2 then third
    else fourth in
  let law (sequence:nat{sequence < 4})
    : Lemma (realizes limit alg sequence (family sequence)) =
    if sequence = 0 then ()
    else if sequence = 1 then ()
    else if sequence = 2 then ()
    else assert (sequence == 3) in
  FStar.Classical.forall_intro law;
  family
