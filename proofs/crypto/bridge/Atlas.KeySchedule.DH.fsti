module Atlas.KeySchedule.DH

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Core = TLS.Core
module D = SSProve.Distribution
module W = SSProve.Word
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Entropy = Atlas.KeySchedule.Entropy
module X = Atlas.KeySchedule.X25519
module L = FStar.List.Tot

let group_id : nat = 29

let encode (bytes:B.bytes_of_len 32) : nat = F.encode (E.from_bytes bytes)

let decode (encoded:nat) : B.bytes_of_len 32 =
  let bytes = F.decode encoded in
  if L.length bytes = 32 then E.to_bytes bytes else B.zeros 32

// Core's interface is total. The honest-peer theorem below excludes this
// completion's zero fallback; it is not an arbitrary-peer rejection model.
let shared (f:X.functions) (seed peer:nat) : W.word 256 =
  match f.shared (decode seed) (decode peer) with
  | None -> TLS.Secrets.zeros 256
  | Some key -> E.encode key

let completion (f:X.functions) : Core.dh = {
  group=(fun public -> if L.length (F.decode public) = 32 then group_id else 0);
  origin=(fun public -> if L.length (F.decode public) = 32 then group_id else 0);
  trusted=(fun _ _ -> true);
  sample_exponent=(fun group ->
    if group = group_id then D.map encode (Entropy.sample 32) else D.Abort);
  public_share=(fun group seed ->
    if group = group_id then encode (f.public (decode seed)) else 0);
  shared=shared f
}

val roundtrip (bytes:B.bytes_of_len 32)
  : Lemma (decode (encode bytes) == bytes /\ L.length (F.decode (encode bytes)) == 32)

val public_realizes (f:X.functions) (seed:C.x25519_private)
  : Lemma
      ((completion f).public_share group_id (encode seed) == encode (f.public seed) /\
        (completion f).group ((completion f).public_share group_id (encode seed)) == group_id /\
        (completion f).origin ((completion f).public_share group_id (encode seed)) == group_id)

val honest_shared (f:X.functions{X.realizes f}) (client server:C.x25519_private)
  : Lemma
      (match f.shared client (f.public server) with
       | None -> False
       | Some key ->
         (completion f).shared (encode client) (encode (f.public server)) == E.encode key)

val public_collision_consistent (f:X.functions{X.realizes f})
  (original replacement peer:C.x25519_private)
  : Lemma
      (requires encode (f.public original) == encode (f.public replacement))
      (ensures f.shared original (f.public peer) == f.shared replacement (f.public peer))
