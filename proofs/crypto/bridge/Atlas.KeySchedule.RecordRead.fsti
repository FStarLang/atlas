module Atlas.KeySchedule.RecordRead

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CT = TLS13.Impl.Client.Types
module DW = TLS13.Impl.Parser.DecoderWF
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module M = TLS13.Messages
module R = TLS13.Record.Spec
module Records = Atlas.KeySchedule.Records
module Seq = FStar.Seq
module T = TLS13.Types
module W = TLS13.Wire.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type fragment = {
  content_type: T.content_type;
  bytes: TLS.Types.bytes
}

let encode (plaintext:option M.plaintext) : option fragment =
  match plaintext with
  | None -> None
  | Some pt -> Some {content_type=pt.M.content_type; bytes=E.from_bytes pt.M.fragment}

let decode (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (wire:B.bytes)
  : GTot (option M.plaintext) =
  DW.protected_plaintext (Records.traffic_state R.Handshake alg sequence traffic) wire

type decoder = TLS.Types.bytes -> TLS.Secrets.secret -> Tot (option fragment)

let realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (f:decoder) : prop =
  forall (wire:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    L.length wire <= limit ==>
      f wire traffic == encode (decode alg sequence (E.decode traffic) (E.to_bytes wire))

val concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (f:decoder{realizes limit alg sequence f})

val correspondence (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (f:decoder{realizes limit alg sequence f})
  (wire:B.bytes{B.length wire <= limit}) (traffic:C.secret)
  : Lemma
      (f (E.from_bytes wire) (E.encode traffic) == encode (decode alg sequence traffic wire))

val rejected (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (f:decoder{realizes limit alg sequence f})
  (wire:B.bytes{B.length wire <= limit}) (cipher:B.bytes) (traffic:C.secret)
  : Lemma
      (requires W.parse_record wire == Some (T.Application_data, cipher, B.length wire) /\
        DW.opened_plaintext (Records.traffic_state R.Handshake alg sequence traffic)
          (CT.record_header_aad wire) cipher == None)
      (ensures f (E.from_bytes wire) (E.encode traffic) == None)

val rejected_prefix (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (f:decoder{realizes limit alg sequence f})
  (input cipher:B.bytes) (consumed:nat{consumed <= B.length input /\ consumed <= limit})
  (traffic:C.secret)
  : Lemma
      (requires W.parse_record_wire input == Some (T.Application_data, cipher, consumed) /\
        f (E.from_bytes (Seq.slice input 0 consumed)) (E.encode traffic) == None)
      (ensures DW.protected_input_rejected
        (Records.traffic_state R.Handshake alg sequence traffic) input)

type message_decoder = TLS.Types.bytes -> TLS.Secrets.secret -> Tot (option (nat & M.tls_message))

let decode_message (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (input:B.bytes)
  : GTot (option (nat & M.tls_message)) =
  DW.buffered_message (Records.traffic_state R.Handshake alg sequence traffic) input

let message_realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (f:message_decoder) : prop =
  forall (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    L.length input <= limit ==>
      f input traffic == decode_message alg sequence (E.decode traffic) (E.to_bytes input)

val message_concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (f:message_decoder{message_realizes limit alg sequence f})

val message_correspondence (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (f:message_decoder{message_realizes limit alg sequence f})
  (input:B.bytes{B.length input <= limit}) (traffic:C.secret)
  : Lemma
      (f (E.from_bytes input) (E.encode traffic) == decode_message alg sequence traffic input)

type handshake_decoder = TLS.Types.bytes -> TLS.Secrets.secret ->
  Tot (option (nat & nat & M.handshake_msg))

let decode_handshake (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (input:B.bytes)
  : GTot (option (nat & nat & M.handshake_msg)) =
  match DW.buffered_plaintext (Records.traffic_state R.Handshake alg sequence traffic) input with
  | None -> None
  | Some (consumed, _, pt) ->
    (match W.parse_tls_message pt.M.content_type pt.M.fragment with
     | Some (M.TlsHandshake msg) -> Some (consumed, B.length pt.M.fragment, msg)
     | _ -> None)

let handshake_realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (f:handshake_decoder) : prop =
  forall (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    L.length input <= limit ==>
      f input traffic == decode_handshake alg sequence (E.decode traffic) (E.to_bytes input)

val handshake_concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (f:handshake_decoder{handshake_realizes limit alg sequence f})

val handshake_correspondence (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (f:handshake_decoder{handshake_realizes limit alg sequence f})
  (input:B.bytes{B.length input <= limit}) (traffic:C.secret)
  : Lemma
      (f (E.from_bytes input) (E.encode traffic) == decode_handshake alg sequence traffic input)
