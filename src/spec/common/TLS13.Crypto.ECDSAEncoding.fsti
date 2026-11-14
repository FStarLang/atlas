module TLS13.Crypto.ECDSAEncoding

module B = TLS13.Bytes
module Seq = FStar.Seq
module U8 = FStar.UInt8

let first_at (scalar:B.bytes_of_len 32) (i:nat{i < 32}) : prop =
  (forall j. j < i ==> Seq.index scalar j == 0uy) /\
  (i == 31 \/ Seq.index scalar i <> 0uy)

val first (scalar:B.bytes_of_len 32) : Tot (i:nat{i < 32})

val first_matches (scalar:B.bytes_of_len 32) (i:nat{i < 32})
  : Lemma
      (requires first_at scalar i)
      (ensures first scalar == i)

let padding (scalar:B.bytes_of_len 32) (i:nat{i < 32}) : nat =
  if U8.v (Seq.index scalar i) >= 128 then 1 else 0

let payload (scalar:B.bytes_of_len 32) (i:nat{i < 32}) : B.bytes =
  Seq.append (Seq.create (padding scalar i) 0uy) (Seq.slice scalar i 32)

let integer (scalar:B.bytes_of_len 32) : B.bytes =
  let i = first scalar in
  let value = payload scalar i in
  B.append (B.of_list [0x02uy; U8.uint_to_t (B.length value)]) value

val integer_length (scalar:B.bytes_of_len 32)
  : Lemma (3 <= B.length (integer scalar) /\ B.length (integer scalar) <= 35)

val integer_layout (scalar:B.bytes_of_len 32)
  : Lemma
      (let i = first scalar in
        B.length (integer scalar) == 2 + padding scalar i + 32 - i /\
        Seq.index (integer scalar) 0 == 0x02uy /\
        Seq.index (integer scalar) 1 == U8.uint_to_t (padding scalar i + 32 - i) /\
        (padding scalar i == 1 ==> Seq.index (integer scalar) 2 == 0uy) /\
        (forall (j:nat). j < 32 - i ==>
          Seq.index (integer scalar) (2 + padding scalar i + j) == Seq.index scalar (i + j)))

let encode (raw:B.bytes_of_len 64) : B.bytes =
  let r = integer (Seq.slice raw 0 32) in
  let s = integer (Seq.slice raw 32 64) in
  let value = B.append r s in
  B.append (B.of_list [0x30uy; U8.uint_to_t (B.length value)]) value

val encode_length (raw:B.bytes_of_len 64)
  : Lemma (8 <= B.length (encode raw) /\ B.length (encode raw) <= 72)

val integer_matches (scalar:B.bytes_of_len 32) (output:B.bytes)
  (pos:nat{pos + 35 <= B.length output})
  : Lemma
      (requires (
        let i = first scalar in
        Seq.index output pos == 0x02uy /\
        Seq.index output (pos + 1) == U8.uint_to_t (padding scalar i + 32 - i) /\
        (padding scalar i == 1 ==> Seq.index output (pos + 2) == 0uy) /\
        (forall (j:nat). j < 32 - i ==>
          Seq.index output (pos + 2 + padding scalar i + j) == Seq.index scalar (i + j))))
      (ensures Seq.equal
        (Seq.slice output pos (pos + B.length (integer scalar))) (integer scalar))

val encode_matches (raw:B.bytes_of_len 64) (output:B.bytes{72 <= B.length output})
  : Lemma
      (requires (
        let r = integer (Seq.slice raw 0 32) in
        let s = integer (Seq.slice raw 32 64) in
        Seq.index output 0 == 0x30uy /\
        Seq.index output 1 == U8.uint_to_t (B.length r + B.length s) /\
        Seq.equal (Seq.slice output 2 (2 + B.length r)) r /\
        Seq.equal (Seq.slice output (2 + B.length r) (2 + B.length r + B.length s)) s))
      (ensures Seq.equal (Seq.slice output 0 (B.length (encode raw))) (encode raw))
