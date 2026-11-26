module Atlas.KeySchedule.ActiveFlightPacket

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Canon = TLS13.Spec.StateMachine.Canonical
module CSL = TLS13.ConnectionState.Lemmas
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module Reveal = TLS13.Wire.Spec.Reveal.Record

type writer = w:R.direction_state{Some? w.key /\ Some? w.static_iv}

let ciphertext (w:writer) (hs:M.handshake_msg) =
  let aad = Canon.application_data_record_header (B.length (W.serialize_handshake hs) + 17) in
  let pt = Canon.sent_tls_inner_plaintext_fragment (M.TlsHandshake hs) in
  C.aead_seal w.alg (Some?.v w.key) (C.tls13_record_nonce (Some?.v w.static_iv) w.seq) aad pt

let encode (w:writer) (hs:M.handshake_msg) = W.serialize_record T.Application_data (ciphertext w hs)

let seal (m:CS.connection_model{Some? m.model_record.record_write.key /\ Some? m.model_record.record_write.static_iv})
  (hs:M.handshake_msg{not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake hs)) /\
    B.length (W.serialize_handshake hs) + 17 <= 16640})
  : GTot (raw:B.bytes{let msg = M.TlsHandshake hs in
    raw == encode m.model_record.record_write hs /\
    B.length raw == B.length (W.serialize_handshake hs) + 22 /\ CS.raw_records_exactly raw T.Application_data 1 /\
    TLS13.Spec.StateMachine.Replay.raw_records_segmented raw T.Application_data 1 /\
    (exists ct. W.parse_record raw == Some (T.Application_data,ct,B.length raw)) /\
    Canon.sent_event_seal_projection m (CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=msg}) raw /\
    Canon.sent_single_protected_message_seal_from m.model_record.record_write msg raw}) =
  let msg = M.TlsHandshake hs in let w = m.model_record.record_write in
  let aad = Canon.application_data_record_header (B.length (W.serialize_handshake hs) + 17) in
  let pt = Canon.sent_tls_inner_plaintext_fragment msg in
  W.lemma_serialize_tls_message_handshake hs;
  Reveal.lemma_serialize_plaintext_reveal {M.content_type=T.Handshake;fragment=W.serialize_handshake hs};
  let ct = ciphertext w hs in
  let raw = W.serialize_record T.Application_data ct in
  W.lemma_parse_record_serialize_record T.Application_data ct;
  Reveal.lemma_application_data_record_aad ct;
  CSL.lemma_parse_record_full_raw_records_exactly raw T.Application_data ct;
  CSL.lemma_sent_event_seal_projection_intro m msg raw aad pt ct;
  raw
