module Atlas.KeySchedule.ClientServerHelloWire

friend TLS13.Wire.Spec

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module SH = TLS13.Wire.Generated.ServerHello
module CP = Atlas.KeySchedule.Checkpoints
module DW = TLS13.Impl.Parser.DecoderWF
module RV = TLS13.Wire.Spec.RevealDecode
module Util = TLS13.Wire.Spec.Reveal.Util
module Receive = Atlas.KeySchedule.ClientServerHello
module Transport = Atlas.KeySchedule.ClientFlightTransport
module HT = TLS13.Impl.Client.HandshakeTrace
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let framing (hello:SH.serverHello{profile hello})
  : Lemma
      (let fragment = W.serialize_handshake (M.ServerHello hello) in
       B.length (packet hello) == B.length fragment + 5 /\
       Seq.index (packet hello) 0 == 0x16uy /\
       Seq.index (packet hello) 1 == 0x03uy /\
       Seq.index (packet hello) 2 == 0x03uy /\
       W.read_u16 (packet hello) 3 == B.length fragment /\
       W.parse_record_wire (packet hello) == Some (T.Handshake, fragment, B.length (packet hello)) /\
       W.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake (M.ServerHello hello)))
  =
  let fragment = W.serialize_handshake (M.ServerHello hello) in
  W.lemma_parse_record_serialize_record T.Handshake fragment;
  W.lemma_parse_record_implies_parse_record_wire (packet hello);
  Util.lemma_serialize_record_head T.Handshake fragment;
  Util.lemma_content_type_handshake_byte ();
  Util.lemma_serialize_record_legacy_version T.Handshake fragment;
  Util.lemma_serialize_record_fragment_length T.Handshake fragment

private let complete (hello:SH.serverHello{profile hello}) (state:R.direction_state) (tail:B.bytes)
  : Lemma
      (DW.buffered_plaintext state (B.append (packet hello) tail) ==
        Some (B.length (packet hello), false,
          {M.content_type=T.Handshake; M.fragment=W.serialize_handshake (M.ServerHello hello)}))
  =
  framing hello;
  let bytes = B.append (packet hello) tail in
  Seq.lemma_eq_intro (Seq.slice bytes 0 (B.length (packet hello))) (packet hello);
  RV.lemma_parse_record_wire_from_prefix bytes T.Handshake
    (W.serialize_handshake (M.ServerHello hello)) (B.length (packet hello));
  assert (DW.supported_header bytes)

private let partial (hello:SH.serverHello{profile hello}) (state:R.direction_state)
  (count:nat{count < B.length (packet hello)})
  : Lemma
      (let bytes = Seq.slice (packet hello) 0 count in
       DW.buffered_plaintext state bytes == None /\ W.record_prefix_incomplete bytes)
  =
  framing hello;
  let bytes = Seq.slice (packet hello) 0 count in
  if count < 5 then RV.lemma_parse_record_wire_none_short bytes
  else RV.lemma_parse_record_wire_none_incomplete bytes

let decoded_prefix (hello:SH.serverHello{profile hello}) (state:R.direction_state)
  (tail:B.bytes) (count:nat{count <= B.length (B.append (packet hello) tail)})
  : Lemma
      (let bytes = Seq.slice (B.append (packet hello) tail) 0 count in
       DW.buffered_plaintext state bytes ==
         (if count < B.length (packet hello) then None
          else Some (B.length (packet hello), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake (M.ServerHello hello)})) /\
       (count < B.length (packet hello) ==> W.record_prefix_incomplete bytes))
  =
  let bytes = Seq.slice (B.append (packet hello) tail) 0 count in
  if count < B.length (packet hello) then (
    Seq.lemma_eq_intro bytes (Seq.slice (packet hello) 0 count);
    partial hello state count
  ) else (
    let rest = Seq.slice bytes (B.length (packet hello)) (B.length bytes) in
    Seq.lemma_eq_intro bytes (B.append (packet hello) rest);
    complete hello state rest
  )

let input (hello:SH.serverHello{profile hello}) (before:CS.connection_state) (bytes tail:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix bytes (B.append (packet hello) tail))
      (ensures Receive.input hello before bytes)
  =
  framing hello;
  Seq.lemma_eq_elim bytes (Seq.slice (B.append (packet hello) tail) 0 (B.length bytes));
  decoded_prefix hello before.cs_model.model_record.record_read tail (B.length bytes)

let complete_message_prefix hello state bytes tail =
  Seq.lemma_eq_elim bytes (Seq.slice (B.append (packet hello) tail) 0 (B.length bytes));
  decoded_prefix hello state tail (B.length bytes);
  if B.length bytes < B.length (packet hello) then assert False
  else Seq.lemma_eq_intro (Seq.slice bytes 0 (B.length (packet hello))) (packet hello)

let network_from_stream (hello:SH.serverHello{profile hello}) (step:HT.step) (tail:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (Transport.received step)
          (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail)))
      (ensures Receive.network_input hello step)
  =
  Transport.input_prefix step (B.append (packet hello) tail);
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       input hello step.before (BN.result_input received) tail
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let network_from_peer (hello:SH.serverHello{profile hello}) (step:HT.step) (tail peer_sent:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (Transport.received step) peer_sent /\
        History.bytes_exact_prefix peer_sent
          (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail)))
      (ensures Receive.network_input hello step)
  =
  Transport.prefix_transitive (Transport.received step) peer_sent
    (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail));
  network_from_stream hello step tail
