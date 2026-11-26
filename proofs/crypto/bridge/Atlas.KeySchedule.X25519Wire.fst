module Atlas.KeySchedule.X25519Wire

friend TLS13.Crypto.Spec
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module S = TLS13.Crypto.Secret
module Bytes = Hacl.Spec.Bytes
module X = Spec.Curve25519
module Corr = Spec.Curve25519.Correctness
module HP = Spec.HPKE
module Seq = FStar.Seq

private let rec little (s:B.bytes) : Tot nat (decreases (B.length s)) =
  let n = B.length s in if n = 0 then 0
  else FStar.UInt8.v (Seq.index s 0) + 256 * little (Seq.slice s 1 n)

private let rec reflects (s:B.bytes) : Lemma (little s == Bytes.le_nat (S.classify_seq s)) (decreases (B.length s)) =
  if B.length s > 0 then (
    S.classify_index s 0;
    S.classify_slice s 1 (B.length s);
    reflects (Seq.slice s 1 (B.length s)))

let canonical wire =
  let u = (little wire % pow2 255) % (pow2 255 - 19) in
  S.declassify_seq (Bytes.nat_to_le 32 u)

private let decoded (wire:C.x25519_public) : Lemma (
  let u = X.decode_point (S.classify_seq wire) in
  canonical wire == S.declassify_seq (Bytes.nat_to_le 32 u) /\
  X.decode_point (S.classify_seq (canonical wire)) == u) =
  reflects wire;
  let u = X.decode_point (S.classify_seq wire) in
  S.classify_declassify (Bytes.nat_to_le 32 u);
  Corr.decode_enc u

let stable wire = decoded wire; decoded (canonical wire)

let encoded u =
  S.classify_declassify (Bytes.nat_to_le 32 u); Corr.decode_enc u;
  decoded (S.declassify_seq (Bytes.nat_to_le 32 u))

let generated sk =
  let k = S.classify_seq sk in
  Corr.public_key k;
  let u = Spec.Curve25519.Montgomery.ucoord
    (Spec.Ed25519.Smul.smul (Bytes.le_nat (X.clamp k)) Spec.Ed25519.g) in
  Corr.decode_enc u;
  S.classify_declassify (X.secret_to_public k);
  decoded (C.x25519_public_from_private sk)

let shared sk wire =
  decoded wire;
  let k = S.classify_seq sk in let raw = S.classify_seq wire in let normal = S.classify_seq (canonical wire) in
  assert (X.scalarmult k raw == X.scalarmult k normal);
  assert (X.ecdh k raw == X.ecdh k normal);
  assert (HP.dh HP.DH_X25519 k raw == HP.dh HP.DH_X25519 k normal)
