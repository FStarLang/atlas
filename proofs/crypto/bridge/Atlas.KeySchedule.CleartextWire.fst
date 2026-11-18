module Atlas.KeySchedule.CleartextWire

friend TLS13.Wire.Spec

module B = TLS13.Bytes
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module CP = Atlas.KeySchedule.Checkpoints
module DW = TLS13.Impl.Parser.DecoderWF
module RV = TLS13.Wire.Spec.RevealDecode
module Util = TLS13.Wire.Spec.Reveal.Util
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let framing (msg:M.handshake_msg{profile msg})
  : Lemma
      (let fragment = W.serialize_handshake msg in
       B.length (packet msg) == B.length fragment + 5 /\
       Seq.index (packet msg) 0 == 0x16uy /\
       Seq.index (packet msg) 1 == 0x03uy /\
       Seq.index (packet msg) 2 == 0x03uy /\
       W.read_u16 (packet msg) 3 == B.length fragment /\
       W.parse_record_wire (packet msg) == Some (T.Handshake, fragment, B.length (packet msg)) /\
       W.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake msg))
  =
  let fragment = W.serialize_handshake msg in
  W.lemma_parse_record_serialize_record T.Handshake fragment;
  W.lemma_parse_record_implies_parse_record_wire (packet msg);
  Util.lemma_serialize_record_head T.Handshake fragment;
  Util.lemma_content_type_handshake_byte ();
  Util.lemma_serialize_record_legacy_version T.Handshake fragment;
  Util.lemma_serialize_record_fragment_length T.Handshake fragment

private let complete (msg:M.handshake_msg{profile msg}) (state:R.direction_state) (tail:B.bytes)
  : Lemma
      (DW.buffered_plaintext state (B.append (packet msg) tail) ==
        Some (B.length (packet msg), false,
          {M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg}))
  =
  framing msg;
  let bytes = B.append (packet msg) tail in
  Seq.lemma_eq_intro (Seq.slice bytes 0 (B.length (packet msg))) (packet msg);
  RV.lemma_parse_record_wire_from_prefix bytes T.Handshake
    (W.serialize_handshake msg) (B.length (packet msg));
  assert (DW.supported_header bytes);
  assert (DW.plaintext_allowed false true T.Handshake
    {M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg})

private let partial (msg:M.handshake_msg{profile msg}) (state:R.direction_state)
  (count:nat{count < B.length (packet msg)})
  : Lemma
      (let bytes = Seq.slice (packet msg) 0 count in
       DW.buffered_plaintext state bytes == None /\ W.record_prefix_incomplete bytes)
  =
  framing msg;
  let bytes = Seq.slice (packet msg) 0 count in
  if count < 5 then RV.lemma_parse_record_wire_none_short bytes
  else RV.lemma_parse_record_wire_none_incomplete bytes

let decoded_prefix (msg:M.handshake_msg{profile msg}) (state:R.direction_state)
  (tail:B.bytes) (count:nat{count <= B.length (B.append (packet msg) tail)})
  : Lemma
      (let bytes = Seq.slice (B.append (packet msg) tail) 0 count in
       DW.buffered_plaintext state bytes ==
         (if count < B.length (packet msg) then None
          else Some (B.length (packet msg), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg})) /\
       (count < B.length (packet msg) ==> W.record_prefix_incomplete bytes))
  =
  let bytes = Seq.slice (B.append (packet msg) tail) 0 count in
  if count < B.length (packet msg) then (
    Seq.lemma_eq_intro bytes (Seq.slice (packet msg) 0 count);
    partial msg state count
  ) else (
    let rest = Seq.slice bytes (B.length (packet msg)) (B.length bytes) in
    Seq.lemma_eq_intro bytes (B.append (packet msg) rest);
    complete msg state rest
  )

let complete_message_prefix (msg:M.handshake_msg{profile msg}) (state:R.direction_state)
  (bytes tail:B.bytes)
  : Lemma
      (requires not (W.record_prefix_incomplete bytes) /\
        History.bytes_exact_prefix bytes (B.append (packet msg) tail))
      (ensures B.length (packet msg) <= B.length bytes /\
        Seq.slice bytes 0 (B.length (packet msg)) == packet msg /\
        DW.buffered_plaintext state bytes ==
          Some (B.length (packet msg), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg}) /\
        DW.buffered_message state bytes == Some (B.length (packet msg), M.TlsHandshake msg))
  =
  framing msg;
  Seq.lemma_eq_elim bytes (Seq.slice (B.append (packet msg) tail) 0 (B.length bytes));
  decoded_prefix msg state tail (B.length bytes);
  if B.length bytes < B.length (packet msg) then assert False
  else Seq.lemma_eq_intro (Seq.slice bytes 0 (B.length (packet msg))) (packet msg)
