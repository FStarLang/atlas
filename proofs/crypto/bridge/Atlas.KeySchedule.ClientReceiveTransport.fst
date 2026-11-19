module Atlas.KeySchedule.ClientReceiveTransport

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module HH = TLS13.Impl.Handle.Handshake
module DW = TLS13.Impl.Parser.DecoderWF
module DR = TLS13.Impl.Client.DrainReplay
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Flight = Atlas.KeySchedule.ClientFlight
module Read = Atlas.KeySchedule.ReadReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module BT = Common.BufferedTCP
module Seq = FStar.Seq
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let handler_delta (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (count:nat) (raw:B.bytes)
  : Lemma
      (requires HH.protected_receive_result before after response msg count raw /\
        (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg))
      (ensures after.cs_wire_log.raw_received ==
        (if response.status = CT.StepOk then B.append before.cs_wire_log.raw_received raw
         else before.cs_wire_log.raw_received))
  =
  Seq.append_empty_r before.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  match msg with
  | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> ()
  | M.Finished _ ->
    (match before.cs_model.model_handshake.hs_keys.ks_master_secret with | None -> () | Some _ -> ())
  | _ -> false_elim ()

private let direct_delta (before after:CS.connection_state)
  (response:CT.client_buffer_response) (input:B.bytes)
  : Lemma
      (requires CT.connection_control_not_failed before /\ Flight.whole_input before input /\
        not (W.record_prefix_incomplete input) /\ Client.direct_execution before after response input)
      (ensures after.cs_wire_log.raw_received ==
        B.append before.cs_wire_log.raw_received
          (BT.take input (if response.response.status = CT.StepOk then SZ.v response.consumed_len else 0)))
  =
  Seq.lemma_len_slice input 0 0;
  Seq.lemma_eq_intro (Seq.slice input 0 0) B.empty;
  Seq.append_empty_r before.cs_wire_log.raw_received;
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count,_,pt) ->
    (match W.parse_tls_message pt.M.content_type pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       (match msg with
        | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ ->
          handler_delta before after response.response msg (B.length pt.M.fragment) (Seq.slice input 0 count)
        | _ -> false_elim ())
     | _ -> false_elim ())

private let network_delta (before after:CS.connection_state)
  (response:CT.client_buffer_response) (input old_network network old_app app:B.bytes)
  : Lemma
      (requires CT.connection_control_not_failed before /\ Flight.whole_input before input /\
        not (W.record_prefix_incomplete input) /\ CS.protected_handshake_buffer_empty before.cs_model /\
        DR.network before after response input old_network network old_app app)
      (ensures after.cs_wire_log.raw_received ==
        B.append before.cs_wire_log.raw_received
          (BT.take input (if response.response.status = CT.StepOk then SZ.v response.consumed_len else 0)))
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> Client.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
   | None -> ()
   | Some _ -> ());
  assert (Client.direct_execution before middle response input);
  direct_delta before middle response input;
  Flight.direct_empty before middle response input;
  Flight.empty_drain middle after

private let recombine (prefix input:B.bytes) (count:nat)
  : Lemma
      (B.append (B.append prefix (BT.take input count)) (BT.drop input count) == B.append prefix input)
  =
  let split = if count <= B.length input then count else B.length input in
  Seq.lemma_split input split;
  Seq.lemma_eq_intro (B.append (BT.take input count) (BT.drop input count)) input;
  Seq.lemma_eq_intro
    (B.append (B.append prefix (BT.take input count)) (BT.drop input count)) (B.append prefix input)

let actual input_limit transcript_limit alg sequence more read index decode finished traffic
  before after received buffered old_network network old_app app execution =
  Receive.messages_realize input_limit alg sequence decode;
  Input.actual input_limit transcript_limit alg sequence more read index (Receive.messages decode) finished traffic
    before after received buffered old_network network old_app app execution;
  let input = BS.received_after (E.to_bytes buffered) (Ghost.reveal execution.completed_drive_read_chunks) in
  Read.received_append before.cs_wire_log.raw_received (E.to_bytes buffered)
    (Ghost.reveal execution.completed_drive_read_chunks);
  E.bytes_inverse input;
  E.bytes_inverse (BS.received_after (E.to_bytes received) (Ghost.reveal execution.completed_drive_read_chunks));
  match execution.BN.completed_drive_outcome with
  | BS.DriveYield received_input _ _ _ | BS.DriveReject received_input _ _ ->
    let response = received_input.DS.buffered_network_read.DS.network_read_buffer_resp in
    Seq.lemma_eq_elim (BN.result_input received_input) input;
    network_delta before after response input old_network network old_app app;
    let count = if response.response.status = CT.StepOk then SZ.v response.consumed_len else 0 in
    E.bytes_inverse (BT.drop input count);
    recombine before.cs_wire_log.raw_received input count
  | BS.DriveExhausted ->
    E.bytes_inverse (BT.drop input 0);
    recombine before.cs_wire_log.raw_received input 0;
    Seq.lemma_len_slice input 0 0;
    Seq.lemma_eq_intro (BT.take input 0) B.empty;
    Seq.append_empty_r before.cs_wire_log.raw_received
  | _ -> false_elim ()

private let append_cancel (prefix left right:B.bytes)
  : Lemma
      (requires B.append prefix left == B.append prefix right)
      (ensures left == right)
  =
  Seq.lemma_len_append prefix left;
  Seq.lemma_len_append prefix right;
  assert (B.length left == B.length right);
  let point (i:nat{i < B.length left})
    : Lemma (Seq.index left i == Seq.index right i) =
    assert (Seq.index (B.append prefix left) (B.length prefix + i) == Seq.index left i);
    assert (Seq.index (B.append prefix right) (B.length prefix + i) == Seq.index right i) in
  FStar.Classical.forall_intro point;
  Seq.lemma_eq_intro left right;
  Seq.lemma_eq_elim left right

let input_matches before received buffered execution =
  let actual = ID.indefinite_description_ghost B.bytes
    (fun actual ->
      Seq.equal (Ghost.reveal execution.BN.completed_drive_read_start)
        (B.append before.cs_wire_log.raw_received actual) /\
      BN.completed_drive_input actual execution) in
  Seq.lemma_eq_elim (Ghost.reveal execution.completed_drive_read_start)
    (B.append before.cs_wire_log.raw_received actual);
  append_cancel before.cs_wire_log.raw_received actual (E.to_bytes buffered)
