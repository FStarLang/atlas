module Atlas.KeySchedule.Primitives

open TLS.Types
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module P = TLS.Crypto
module S = TLS.Secrets
module W = SSProve.Word
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let hash_spec (args:bytes) : GTot (W.word 256) =
  E.encode (C.sha256 (E.to_bytes args))

let extract_spec (salt ikm:bytes) : GTot (W.word 256) =
  E.encode (C.hkdf_extract (E.to_bytes salt) (E.to_bytes ikm))

let expand_spec (key label context:bytes) : GTot (W.word 256) =
  E.encode (
    if label = [] then C.hmac_sha256 (E.to_bytes key) (E.to_bytes context)
    else C.hkdf_expand_label (E.to_bytes key) (E.to_bytes label) (E.to_bytes context) 32)

let context_bytes (context:P.context) : bytes =
  match context with | P.Raw args -> args | P.Digest digest -> E.unbits digest

let agrees (limit:nat) (p:P.primitives) : prop =
  (forall args. L.length args <= limit ==> p.hash SHA256 args == hash_spec args) /\
  (forall salt ikm. L.length salt <= 256 /\ L.length ikm <= 512 ==>
    p.extract SHA256 salt ikm == extract_spec (E.unbits salt) (E.unbits ikm)) /\
  (forall key label context.
    L.length key <= 256 /\ L.length label <= 249 /\ L.length (context_bytes context) <= 255 ==>
    p.expand SHA256 key label context == expand_spec (E.unbits key) label (context_bytes context))

// Extract covers input keying material up to 512 bits: the classical
// X25519 secret (256 bits) and the hybrid X25519MLKEM768 secret K || X
// (512 bits), on which the implementation runs HKDF-Extract directly.
// Other algorithms and out-of-profile inputs are outside this realization.
// Bounds here are representation bounds, not security assumptions.
let shrink (n m:nat) : Lemma (requires n <= 8 * m) (ensures n / 8 <= m) =
  FStar.Math.Lemmas.lemma_div_le n (8 * m) 8;
  FStar.Math.Lemmas.cancel_mul_div m 8

let concrete (limit:nat) : GTot (p:P.primitives{agrees limit p}) =
  let hash = F.tabulate #(W.word 256) limit hash_spec (S.zeros 256) in
  let extract = F.tabulate2 #(W.word 256) 32 64 extract_spec (S.zeros 256) in
  let expand = F.tabulate3 #(W.word 256) 32 249 255 expand_spec (S.zeros 256) in
  let p : P.primitives = {
    P.hash=(fun (a:hash_algorithm) (args:bytes) ->
      match a with | SHA256 -> hash args | _ -> S.zeros (S.width a));
    P.extract=(fun (a:hash_algorithm) (salt ikm:S.secret) ->
      match a with | SHA256 -> extract (E.unbits salt) (E.unbits ikm) | _ -> S.zeros (S.width a));
    P.expand=(fun (a:hash_algorithm) (key:S.secret) (label:bytes) (context:P.context) ->
      match a with
      | SHA256 -> expand (E.unbits key) label (context_bytes context)
      | _ -> S.zeros (S.width a))
  } in
  let h (args:bytes) : Lemma (L.length args <= limit ==> p.P.hash SHA256 args == hash_spec args) = () in
  let x (salt ikm:S.secret) : Lemma (L.length salt <= 256 /\ L.length ikm <= 512 ==>
      p.P.extract SHA256 salt ikm == extract_spec (E.unbits salt) (E.unbits ikm)) =
    if L.length salt <= 256 && L.length ikm <= 512 then begin
      shrink (L.length salt) 32; shrink (L.length ikm) 64
    end in
  let e (key:S.secret) (label:bytes) (context:P.context) : Lemma
      (L.length key <= 256 /\ L.length label <= 249 /\ L.length (context_bytes context) <= 255 ==>
       p.P.expand SHA256 key label context == expand_spec (E.unbits key) label (context_bytes context)) =
    if L.length key <= 256 then shrink (L.length key) 32 in
  FStar.Classical.forall_intro h;
  FStar.Classical.forall_intro_2 x;
  FStar.Classical.forall_intro_3 e;
  p

let hash_matches (limit:nat) (p:P.primitives{agrees limit p}) (args:B.bytes{B.length args <= limit})
  : Lemma (p.hash SHA256 (E.from_bytes args) == E.encode (C.sha256 args)) =
  E.bytes_inverse args

let extract_matches (limit:nat) (p:P.primitives{agrees limit p})
  (salt:B.bytes{B.length salt <= 32}) (ikm:B.bytes{B.length ikm <= 64})
  : Lemma (p.extract SHA256 (E.encode salt) (E.encode ikm) == E.encode (C.hkdf_extract salt ikm)) =
  E.bits_roundtrip (E.from_bytes salt);
  E.bits_roundtrip (E.from_bytes ikm);
  E.bytes_inverse salt;
  E.bytes_inverse ikm

let expand_matches (limit:nat) (p:P.primitives{agrees limit p})
  (key:C.secret) (label:B.bytes{0 < B.length label /\ B.length label <= 249}) (digest:C.digest32)
  : Lemma
      (p.expand SHA256 (E.encode key) (E.from_bytes label) (P.Digest (E.encode digest)) ==
        E.encode (C.hkdf_expand_label key label digest 32)) =
  E.bits_roundtrip (E.from_bytes key);
  E.bits_roundtrip (E.from_bytes digest);
  E.bytes_inverse key;
  E.bytes_inverse label;
  E.bytes_inverse digest
