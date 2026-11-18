module Atlas.KeySchedule.CleartextWire

module B = TLS13.Bytes
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module CP = Atlas.KeySchedule.Checkpoints
module DW = TLS13.Impl.Parser.DecoderWF
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let profile (msg:M.handshake_msg) : GTot prop =
  CP.parseback msg /\ B.length (W.serialize_handshake msg) <= 16640 /\
  DW.message_allowed false true T.Handshake (M.TlsHandshake msg)

let packet (msg:M.handshake_msg) : GTot B.bytes =
  W.serialize_record T.Handshake (W.serialize_handshake msg)

val framing (msg:M.handshake_msg{profile msg})
  : Lemma
      (let fragment = W.serialize_handshake msg in
       B.length (packet msg) == B.length fragment + 5 /\
       Seq.index (packet msg) 0 == 0x16uy /\
       Seq.index (packet msg) 1 == 0x03uy /\
       Seq.index (packet msg) 2 == 0x03uy /\
       W.read_u16 (packet msg) 3 == B.length fragment /\
       W.parse_record_wire (packet msg) == Some (T.Handshake, fragment, B.length (packet msg)) /\
       W.parse_tls_message T.Handshake fragment == Some (M.TlsHandshake msg))

val decoded_prefix (msg:M.handshake_msg{profile msg}) (state:R.direction_state)
  (tail:B.bytes) (count:nat{count <= B.length (B.append (packet msg) tail)})
  : Lemma
      (let bytes = Seq.slice (B.append (packet msg) tail) 0 count in
       DW.buffered_plaintext state bytes ==
         (if count < B.length (packet msg) then None
          else Some (B.length (packet msg), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg})) /\
       (count < B.length (packet msg) ==> W.record_prefix_incomplete bytes))

val complete_message_prefix (msg:M.handshake_msg{profile msg}) (state:R.direction_state)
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
