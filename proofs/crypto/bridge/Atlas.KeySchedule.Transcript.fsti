module Atlas.KeySchedule.Transcript

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Sem = TLS13.Wire.Semantics
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module SHB = TLS13.Wire.Generated.ServerHello_body
module SHBody = TLS13.Wire.Generated.ServerHelloBody
module Ext = TLS13.Wire.Generated.ExtensionServerHello
module Suite = TLS13.Wire.Generated.CipherSuite
module Group = TLS13.Wire.Generated.NamedGroup
module Ser = TLS13.Impl.Serializer.Handshake
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Check = TLS.Check
module Handles = TLS.Handles
module Types = TLS.Types
module L = FStar.List.Tot

let hellos (bytes:B.bytes) : GTot (option (CH.clientHello & SH.serverHello)) =
  match W.parse_handshake bytes with
  | Some (M.ClientHello ch, consumed) ->
    if 0 < consumed && consumed <= B.length bytes then
      let suffix = B.drop consumed bytes in
      match W.parse_handshake suffix with
      | Some (M.ServerHello sh, taken) ->
        if 0 < taken && taken <= B.length suffix then Some (ch,sh) else None
      | _ -> None
    else None
  | _ -> None

// The mode is the schedule the client actually computes. Atlas's client never
// offers a PSK and ignores unknown ServerHello extensions, including an
// attacker-injected pre_shared_key (tag 41), so every accepted SHA-256
// ServerHello yields the no-PSK schedule.
let server_mode (sh:SH.serverHello) : option Check.handshake_mode =
  if SHB.HelloRetryRequest? sh.SH.body then None
  else match Sem.serverHello_body sh with
  | None -> None
  | Some body ->
    match body.SHBody.cipher_suite with
    | Suite.TLS_AES_128_GCM_SHA256
    | Suite.TLS_CHACHA20_POLY1305_SHA256 -> Some (Check.WithoutPSK Types.SHA256)
    | _ -> None

let mode (bytes:B.bytes) : GTot (option Check.handshake_mode) =
  match hellos bytes with | None -> None | Some (_,sh) -> server_mode sh

// The X25519MLKEM768 pair of a hybrid exchange, at its Core addresses: the
// client's 1216-byte share, and the response (client share ++ 1120-byte
// server share), as [DH.encode_bytes] and [DH.response_encode] encode them.
let hybrid_shares (ch:CH.clientHello) (sh:SH.serverHello)
  : GTot (option (h:Handles.handle{Handles.name_of h == Types.DH})) =
  match CS.client_hello_hybrid_key_share ch, CS.server_hello_hybrid_share sh with
  | Some client, Some server ->
    Some (Handles.dh_handle (F.encode (E.from_bytes client))
      (F.encode (L.append (E.from_bytes client) (E.from_bytes server))))
  | _, _ -> None

// A classical (X25519) ServerHello binds the X25519 pair; a hybrid one
// (no classical share, see [CS.lemma_server_hello_hybrid_share_exclusive])
// binds the hybrid pair.
let shares (bytes:B.bytes) : GTot (option (h:Handles.handle{Handles.name_of h == Types.DH})) =
  match hellos bytes with
  | None -> None
  | Some (ch,sh) ->
    match CS.server_hello_kex sh, CS.client_hello_kex ch C.KexX25519 with
    | Some (| group, server |), Some client ->
      if group = C.KexX25519 then
        Some (Handles.dh_handle (F.encode (E.from_bytes client)) (F.encode (E.from_bytes server)))
      else None
    | None, _ -> hybrid_shares ch sh
    | _, _ -> None

let agrees (limit:nat) (parse:Check.transcript) : prop =
  forall bytes. L.length bytes <= limit ==>
    parse.mode bytes == mode (E.to_bytes bytes) /\
    parse.shares bytes == shares (E.to_bytes bytes) /\
    parse.binder bytes == None

val concrete (limit:nat) : GTot (parse:Check.transcript{agrees limit parse})

val canonical_no_psk (random key session:B.bytes) (group:Group.namedGroup) (suite:Suite.cipherSuite)
  : Lemma
      (requires B.length random == 32 /\
        (random <: B.bytes_of_len 32) <> SHB.serverHello_body_cst /\
        32 <= B.length key /\ B.length key <= 1120 /\ B.length session <= 32 /\
        (suite == Suite.TLS_AES_128_GCM_SHA256 \/ suite == Suite.TLS_CHACHA20_POLY1305_SHA256))
      (ensures server_mode (Ser.poc_canonical_sh random key session group suite) ==
        Some (Check.WithoutPSK Types.SHA256))
