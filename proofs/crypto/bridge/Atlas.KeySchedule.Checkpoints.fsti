module Atlas.KeySchedule.Checkpoints

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module T = Atlas.KeySchedule.Transcript
module Encoding = Atlas.KeySchedule.Encoding
module DH = Atlas.KeySchedule.DH
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Check = TLS.Check

// Single-message parseback, obtained below from accepted peer records.
let parseback (msg:M.handshake_msg) : GTot prop =
  0 < B.length (W.serialize_handshake msg) /\
  W.parse_handshake (W.serialize_handshake msg) ==
    Some (msg,B.length (W.serialize_handshake msg))

val parsed (fragment:B.bytes)
  (msg:M.handshake_msg{M.ClientHello? msg \/ M.ServerHello? msg})
  : Lemma
      (requires W.parse_tls_message TLS13.Types.Handshake fragment == Some (M.TlsHandshake msg))
      (ensures parseback msg)

val received_client (raw:B.bytes) (ch:CH.clientHello)
  : Lemma
      (requires CS.received_cleartext_tls_message_raw (M.TlsHandshake (M.ClientHello ch)) raw)
      (ensures parseback (M.ClientHello ch))

val representable_server (sh:SH.serverHello)
  : Lemma
      (requires W.serverHello_representable sh /\
        not (TLS13.Wire.Generated.ServerHello_body.HelloRetryRequest? sh.body))
      (ensures parseback (M.ServerHello sh))

val supported_server (sh:SH.serverHello) (share:C.x25519_public)
  : Lemma
      (requires T.server_mode sh == Some (Check.WithoutPSK TLS.Types.SHA256) /\
        CS.server_hello_kex sh == Some (| C.KexX25519, share |))
      (ensures parseback (M.ServerHello sh))

val hello_prefix (ch:CH.clientHello) (sh:SH.serverHello) (tail:B.bytes)
  : Lemma
      (requires parseback (M.ClientHello ch) /\ parseback (M.ServerHello sh))
      (ensures T.hellos
        (B.append (B.append (W.serialize_handshake (M.ClientHello ch))
          (W.serialize_handshake (M.ServerHello sh))) tail) == Some (ch,sh))

val checkpoint_hellos (hs:CS.handshake_state) (ch:CH.clientHello) (sh:SH.serverHello)
  (hello finished:B.bytes)
  : Lemma
      (requires hs.hs_client_hello == Some ch /\ hs.hs_server_hello == Some sh /\
        parseback (M.ClientHello ch) /\ parseback (M.ServerHello sh) /\
        Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some hello /\
        Corr.transcript_checkpoint_bytes Id.TH_SF hs == Some finished)
      (ensures T.hellos hello == Some (ch,sh) /\ T.hellos finished == Some (ch,sh))

val compatible (limit:nat) (parse:Check.transcript{T.agrees limit parse})
  (hs:CS.handshake_state) (ch:CH.clientHello) (sh:SH.serverHello)
  (client server:C.x25519_public)
  (hello:B.bytes{B.length hello <= limit}) (finished:B.bytes{B.length finished <= limit})
  : Lemma
      (requires hs.hs_client_hello == Some ch /\ hs.hs_server_hello == Some sh /\
        parseback (M.ClientHello ch) /\
        Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some hello /\
        Corr.transcript_checkpoint_bytes Id.TH_SF hs == Some finished /\
        T.server_mode sh == Some (Check.WithoutPSK TLS.Types.SHA256) /\
        CS.client_hello_kex ch C.KexX25519 == Some client /\
        CS.server_hello_kex sh == Some (| C.KexX25519, server |))
      (ensures Schedule.compatible parse (DH.encode client) (DH.encode server)
        (Encoding.from_bytes hello) (Encoding.from_bytes finished))
