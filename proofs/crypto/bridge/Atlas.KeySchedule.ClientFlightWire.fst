module Atlas.KeySchedule.ClientFlightWire

friend TLS13.Wire.Spec

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module Canon = TLS13.Spec.StateMachine.Canonical
module DW = TLS13.Impl.Parser.DecoderWF
module Flight = Atlas.KeySchedule.ClientFlight
module SF = Atlas.KeySchedule.ServerFlight
module Records = Atlas.KeySchedule.Records
module Send = TLS13.Impl.Server.Send
module G = TLS13.Wire.Generated.Handshake
module Cert = TLS13.Wire.Generated.Certificate
module RH = TLS13.Wire.Spec.Reveal.Handshake
module WR = TLS13.Wire.Spec.Reveal.Record
module RF = TLS13.Wire.Spec.Reveal.Finished
module RV = TLS13.Wire.Spec.RevealDecode
module Util = TLS13.Wire.Spec.Reveal.Util
module Seq = FStar.Seq
module LP = LowParse.Spec
module CS = TLS13.Spec.StateMachine
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let generated_parse (wire:G.handshake) (msg:M.handshake_msg)
  : Lemma
      (requires W.synth_handshake_msg_of wire == Some msg /\
        W.serialize_handshake msg == LP.serialize G.handshake_serializer wire)
      (ensures W.parse_tls_message T.Handshake (W.serialize_handshake msg) ==
        Some (M.TlsHandshake msg))
  =
  LP.parse_serialize G.handshake_serializer wire;
  assert (W.parse_handshake (W.serialize_handshake msg) ==
    Some (msg, B.length (W.serialize_handshake msg)))

let message_roundtrip (flight:Flight.server_flight) (msg:M.handshake_msg)
  : Lemma
      (requires Flight.message flight msg)
      (ensures W.parse_tls_message T.Handshake (W.serialize_handshake msg) ==
        Some (M.TlsHandshake msg))
  =
  match msg with
  | M.EncryptedExtensions ee ->
    W.lemma_encryptedExtensions_representable ee;
    RH.lemma_serialize_handshake_encrypted_extensions ee;
    RH.lemma_handshake_synth_encrypted_extensions ee;
    generated_parse (G.Body_encrypted_extensions ee) msg
  | M.Certificate cert ->
    Send.lemma_mk_cert_witness_bytesize flight.certificate_chain;
    assert (Cert.certificate_bytesize cert <= 16777215);
    W.lemma_certificate_representable cert;
    W.lemma_cert_chain_total_bytes_cons flight.certificate_chain [];
    W.lemma_cert_chain_total_bytes_nil ();
    RH.lemma_serialize_handshake_certificate cert;
    RH.lemma_handshake_synth_certificate cert;
    generated_parse (G.Body_certificate cert) msg
  | M.CertificateVerify cv ->
    W.lemma_certificateVerify_representable cv;
    RH.lemma_serialize_handshake_certificate_verify cv;
    RH.lemma_handshake_synth_certificate_verify cv;
    generated_parse (G.Body_certificate_verify cv) msg
  | M.Finished fin -> RF.lemma_parse_finished_handshake fin
  | _ -> false_elim ()

let message_bound (flight:Flight.server_flight) (msg:M.handshake_msg)
  : Lemma
      (requires Flight.message flight msg)
      (ensures B.length (W.serialize_handshake msg) + 17 <= 16640)
  =
  match msg with
  | M.EncryptedExtensions _ -> SF.unsigned_length flight.certificate_chain
  | M.Certificate _ -> Send.lemma_mk_cert_witness_bytesize flight.certificate_chain
  | M.CertificateVerify cv -> Send.lemma_serialize_handshake_certificate_verify_len cv
  | M.Finished fin -> Send.lemma_serialize_handshake_finished_len fin
  | _ -> false_elim ()

let protected_packet (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fragment:B.bytes{B.length fragment + 17 <= 16640})
  : Lemma
      (let packet = Records.packet alg sequence traffic fragment in
       DW.protected_plaintext (Records.traffic_state epoch alg sequence traffic) packet ==
         Some {M.content_type=T.Handshake; M.fragment=fragment} /\
       B.length packet == B.length fragment + 22)
  =
  let pt = {M.content_type=T.Handshake; M.fragment=fragment} in
  let plaintext = W.serialize_plaintext pt in
  let aad = Canon.application_data_record_header (B.length fragment + 17) in
  let key = K.derive_aead_key alg traffic in
  let nonce = C.tls13_record_nonce (K.derive_aead_iv traffic) sequence in
  WR.lemma_serialize_plaintext_reveal pt;
  WR.lemma_application_data_record_header_bytes (B.length fragment + 17);
  C.lemma_aead_open_seal alg key nonce aad plaintext;
  let cipher = C.aead_seal alg key nonce aad plaintext in
  W.lemma_parse_record_serialize_record T.Application_data cipher;
  WR.lemma_application_data_record_aad cipher;
  Seq.lemma_eq_elim (Canon.record_header_aad (W.serialize_record T.Application_data cipher)) aad;
  W.lemma_parse_plaintext_serialize_plaintext pt

private let packet_framing (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (fragment:B.bytes{B.length fragment + 17 <= 16640})
  : Lemma
      (let packet = Records.packet alg sequence traffic fragment in
       B.length packet == B.length fragment + 22 /\
       Seq.index packet 0 == 0x17uy /\ Seq.index packet 1 == 0x03uy /\ Seq.index packet 2 == 0x03uy /\
       W.read_u16 packet 3 == B.length fragment + 17 /\
       (exists cipher. W.parse_record_wire packet == Some (T.Application_data, cipher, B.length packet)))
  =
  let packet = Records.packet alg sequence traffic fragment in
  let plaintext = W.serialize_plaintext {M.content_type=T.Handshake; M.fragment=fragment} in
  let cipher = C.aead_seal alg (K.derive_aead_key alg traffic)
    (C.tls13_record_nonce (K.derive_aead_iv traffic) sequence)
    (Canon.application_data_record_header (B.length fragment + 17)) plaintext in
  WR.lemma_serialize_plaintext_reveal {M.content_type=T.Handshake; M.fragment=fragment};
  W.lemma_parse_record_serialize_record T.Application_data cipher;
  W.lemma_parse_record_implies_parse_record_wire packet;
  Util.lemma_serialize_record_head T.Application_data cipher;
  Util.lemma_content_type_application_data_byte ();
  Util.lemma_serialize_record_legacy_version T.Application_data cipher;
  Util.lemma_serialize_record_fragment_length T.Application_data cipher

let packet_prefix epoch alg sequence traffic fragment tail =
  protected_packet epoch alg sequence traffic fragment;
  packet_framing alg sequence traffic fragment;
  let packet = Records.packet alg sequence traffic fragment in
  let cipher = ID.indefinite_description_ghost B.bytes
    (fun cipher -> W.parse_record_wire packet == Some (T.Application_data, cipher, B.length packet)) in
  let bytes = B.append packet tail in
  Seq.lemma_eq_intro (Seq.slice bytes 0 (B.length packet)) packet;
  RV.lemma_parse_record_wire_from_prefix bytes T.Application_data cipher (B.length packet);
  assert (DW.supported_header bytes)

let packet_partial epoch alg sequence traffic fragment count =
  packet_framing alg sequence traffic fragment;
  let bytes = Seq.slice (Records.packet alg sequence traffic fragment) 0 count in
  if count < 5 then RV.lemma_parse_record_wire_none_short bytes
  else RV.lemma_parse_record_wire_none_incomplete bytes

let decoded_prefix epoch alg sequence traffic fragment tail count =
  let packet = Records.packet alg sequence traffic fragment in
  let bytes = Seq.slice (B.append packet tail) 0 count in
  if count < B.length packet then (
    Seq.lemma_eq_intro bytes (Seq.slice packet 0 count);
    packet_partial epoch alg sequence traffic fragment count
  ) else (
    let rest = Seq.slice bytes (B.length packet) (B.length bytes) in
    Seq.lemma_eq_intro bytes (B.append packet rest);
    packet_prefix epoch alg sequence traffic fragment rest
  )

let flight_input flight msg before epoch alg sequence traffic tail count =
  message_roundtrip flight msg;
  message_bound flight msg;
  decoded_prefix epoch alg sequence traffic (W.serialize_handshake msg) tail count;
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate _ -> ()
  | M.CertificateVerify _ -> ()
  | M.Finished _ -> ()
  | _ -> false_elim ()

let complete_message_prefix flight msg epoch alg sequence traffic bytes tail =
  message_roundtrip flight msg;
  message_bound flight msg;
  let fragment = W.serialize_handshake msg in
  let packet = Records.packet alg sequence traffic fragment in
  let source = B.append packet tail in
  Seq.lemma_eq_elim bytes (Seq.slice source 0 (B.length bytes));
  decoded_prefix epoch alg sequence traffic fragment tail (B.length bytes);
  if B.length bytes < B.length packet then (
    Seq.lemma_eq_intro bytes (Seq.slice packet 0 (B.length bytes));
    Seq.lemma_eq_elim bytes (Seq.slice packet 0 (B.length bytes));
    packet_partial epoch alg sequence traffic fragment (B.length bytes);
    assert False
  ) else (
    Seq.lemma_eq_intro (Seq.slice bytes 0 (B.length packet)) packet;
    Seq.lemma_eq_elim (Seq.slice bytes 0 (B.length packet)) packet;
    match msg with
    | M.EncryptedExtensions _ -> ()
    | M.Certificate _ -> ()
    | M.CertificateVerify _ -> ()
    | M.Finished _ -> ()
    | _ -> false_elim ()
  )
