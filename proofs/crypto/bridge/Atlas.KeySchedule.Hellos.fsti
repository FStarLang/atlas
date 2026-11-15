module Atlas.KeySchedule.Hellos

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Client = Atlas.KeySchedule.ClientHello
module Server = Atlas.KeySchedule.ServerHello
module SHB = TLS13.Wire.Generated.ServerHello_body
module Suite = TLS13.Wire.Generated.CipherSuite
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module DH = Atlas.KeySchedule.DH
module T = Atlas.KeySchedule.Transcript
module H = TLS.Handles
module Check = TLS.Check
module Schedule = Atlas.KeySchedule.NoPSKExecution
module L = FStar.List.Tot

noeq type public_inputs = {
  client:Client.public_inputs;
  server_random:(r:C.secret{r <> SHB.serverHello_body_cst});
  suite:(s:Suite.cipherSuite{
    s == Suite.TLS_AES_128_GCM_SHA256 \/ s == Suite.TLS_CHACHA20_POLY1305_SHA256})
}

let raw (input:public_inputs) (client server:C.x25519_public) : GTot B.bytes =
  B.append
    (W.serialize_handshake (M.ClientHello (Client.message input.client client)))
    (W.serialize_handshake (M.ServerHello
      (Server.message input.server_random server input.client.random input.suite)))

type builder = nat -> nat -> TLS.Types.bytes

let realizes (input:public_inputs) (f:builder) : prop =
  forall (client server:C.x25519_public).
    f (DH.encode client) (DH.encode server) == E.from_bytes (raw input client server)

val concrete (input:public_inputs) : GTot (f:builder{realizes input f})

val bounded (input:public_inputs) (client server:C.x25519_public)
  : Lemma (B.length (raw input client server) <= 16762)

val parsed (input:public_inputs) (client server:C.x25519_public) (tail:B.bytes)
  : Lemma
      (ensures
        T.hellos (B.append (raw input client server) tail) ==
          Some (Client.message input.client client,
            Server.message input.server_random server input.client.random input.suite) /\
        T.mode (B.append (raw input client server) tail) ==
          Some (Check.WithoutPSK TLS.Types.SHA256) /\
        T.shares (B.append (raw input client server) tail) ==
          Some (H.dh_handle (DH.encode client) (DH.encode server)))

val compatible (limit:nat) (parse:Check.transcript{T.agrees limit parse})
  (input:public_inputs) (f:builder{realizes input f})
  (client server:C.x25519_public) (tail:B.bytes)
  : Lemma
      (requires B.length (raw input client server) + B.length tail <= limit)
      (ensures Schedule.compatible parse (DH.encode client) (DH.encode server)
        (f (DH.encode client) (DH.encode server))
        (E.from_bytes (B.append (raw input client server) tail)))
