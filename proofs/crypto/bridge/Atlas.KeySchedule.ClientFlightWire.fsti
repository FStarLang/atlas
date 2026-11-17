module Atlas.KeySchedule.ClientFlightWire

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module CS = TLS13.Spec.StateMachine
module DW = TLS13.Impl.Parser.DecoderWF
module Flight = Atlas.KeySchedule.ClientFlight
module Records = Atlas.KeySchedule.Records
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

val message_roundtrip (flight:Flight.server_flight) (msg:M.handshake_msg)
  : Lemma
      (requires Flight.message flight msg)
      (ensures W.parse_tls_message T.Handshake (W.serialize_handshake msg) ==
        Some (M.TlsHandshake msg))

val message_bound (flight:Flight.server_flight) (msg:M.handshake_msg)
  : Lemma
      (requires Flight.message flight msg)
      (ensures B.length (W.serialize_handshake msg) + 17 <= 16640)

val protected_packet (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fragment:B.bytes{B.length fragment + 17 <= 16640})
  : Lemma
      (let packet = Records.packet alg sequence traffic fragment in
       DW.protected_plaintext (Records.traffic_state epoch alg sequence traffic) packet ==
         Some {M.content_type=T.Handshake; M.fragment=fragment} /\
       B.length packet == B.length fragment + 22)

val packet_prefix (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fragment:B.bytes{B.length fragment + 17 <= 16640}) (tail:B.bytes)
  : Lemma
      (let packet = Records.packet alg sequence traffic fragment in
       let state = Records.traffic_state epoch alg sequence traffic in
       DW.buffered_plaintext state (B.append packet tail) ==
         (if DW.plaintext_allowed true true T.Application_data
             {M.content_type=T.Handshake; M.fragment=fragment}
          then Some (B.length packet, true, {M.content_type=T.Handshake; M.fragment=fragment})
          else None))

val packet_partial (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fragment:B.bytes{B.length fragment + 17 <= 16640})
  (count:nat{count < B.length (Records.packet alg sequence traffic fragment)})
  : Lemma
      (let bytes = FStar.Seq.slice (Records.packet alg sequence traffic fragment) 0 count in
       DW.buffered_plaintext (Records.traffic_state epoch alg sequence traffic) bytes == None /\
       W.record_prefix_incomplete bytes)

val decoded_prefix (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fragment:B.bytes{B.length fragment + 17 <= 16640}) (tail:B.bytes)
  (count:nat{count <= B.length (B.append (Records.packet alg sequence traffic fragment) tail)})
  : Lemma
      (let packet = Records.packet alg sequence traffic fragment in
       let bytes = FStar.Seq.slice (B.append packet tail) 0 count in
       DW.buffered_plaintext (Records.traffic_state epoch alg sequence traffic) bytes ==
         (if count < B.length packet then None
          else if DW.plaintext_allowed true true T.Application_data
              {M.content_type=T.Handshake; M.fragment=fragment}
          then Some (B.length packet, true, {M.content_type=T.Handshake; M.fragment=fragment})
          else None))

val flight_input (flight:Flight.server_flight) (msg:M.handshake_msg)
  (before:CS.connection_state) (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (tail:B.bytes)
  (count:nat{count <= B.length
    (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail)})
  : Lemma
      (requires Flight.message flight msg /\
        before.cs_model.model_record.record_read == Records.traffic_state epoch alg sequence traffic)
      (ensures Flight.input flight before
        (FStar.Seq.slice
          (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail) 0 count))

val complete_message_prefix (flight:Flight.server_flight) (msg:M.handshake_msg)
  (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (bytes tail:B.bytes)
  : Lemma
      (requires Flight.message flight msg /\ not (W.record_prefix_incomplete bytes) /\
        History.bytes_exact_prefix bytes
          (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail))
      (ensures
        (let packet = Records.packet alg sequence traffic (W.serialize_handshake msg) in
         B.length packet <= B.length bytes /\
         Seq.slice bytes 0 (B.length packet) == packet /\
         DW.buffered_plaintext (Records.traffic_state epoch alg sequence traffic) bytes ==
           Some (B.length packet, true, {M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg})))
