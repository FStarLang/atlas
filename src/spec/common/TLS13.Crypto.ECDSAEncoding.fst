module TLS13.Crypto.ECDSAEncoding

module B = TLS13.Bytes
module Seq = FStar.Seq
module U8 = FStar.UInt8

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let rec scan (scalar:B.bytes_of_len 32) (start:nat{start < 32})
  : Tot (i:nat{start <= i /\ i < 32})
      (decreases (32 - start))
=
  if start < 31 && Seq.index scalar start = 0uy then scan scalar (start + 1)
  else start

let first scalar = scan scalar 0

let rec scan_facts (scalar:B.bytes_of_len 32) (start:nat{start < 32})
  : Lemma
      (ensures
        (forall j. start <= j /\ j < scan scalar start ==> Seq.index scalar j == 0uy) /\
        (scan scalar start == 31 \/ Seq.index scalar (scan scalar start) <> 0uy))
      (decreases (32 - start))
=
  if start < 31 && Seq.index scalar start = 0uy then scan_facts scalar (start + 1)
  else ()

let first_matches (scalar:B.bytes_of_len 32) (i:nat{i < 32})
  : Lemma
      (requires first_at scalar i)
      (ensures first scalar == i)
=
  scan_facts scalar 0;
  if first scalar < i then assert False
  else if i < first scalar then assert False
  else ()

let integer_length (scalar:B.bytes_of_len 32)
  : Lemma (3 <= B.length (integer scalar) /\ B.length (integer scalar) <= 35)
= ()

let integer_layout (scalar:B.bytes_of_len 32)
  : Lemma
      (let i = first scalar in
        B.length (integer scalar) == 2 + padding scalar i + 32 - i /\
        Seq.index (integer scalar) 0 == 0x02uy /\
        Seq.index (integer scalar) 1 == U8.uint_to_t (padding scalar i + 32 - i) /\
        (padding scalar i == 1 ==> Seq.index (integer scalar) 2 == 0uy) /\
        (forall (j:nat). j < 32 - i ==>
          Seq.index (integer scalar) (2 + padding scalar i + j) == Seq.index scalar (i + j)))
= ()

let encode_length (raw:B.bytes_of_len 64)
  : Lemma (8 <= B.length (encode raw) /\ B.length (encode raw) <= 72)
=
  integer_length (Seq.slice raw 0 32);
  integer_length (Seq.slice raw 32 64)

let integer_matches (scalar:B.bytes_of_len 32) (output:B.bytes)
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
=
  integer_layout scalar;
  let i = first scalar in
  let pad = padding scalar i in
  let actual = Seq.slice output pos (pos + B.length (integer scalar)) in
  let point (k:nat{k < B.length (integer scalar)})
    : Lemma (Seq.index actual k == Seq.index (integer scalar) k)
    =
      if k < 2 then ()
      else if pad = 1 && k = 2 then ()
      else
        let j = k - 2 - pad in
        assert (0 <= j /\ j < 32 - i);
        assert (k == 2 + pad + j);
        assert (Seq.index actual k == Seq.index scalar (i + j))
  in
  FStar.Classical.forall_intro point;
  Seq.lemma_eq_intro actual (integer scalar)

let encode_matches (raw:B.bytes_of_len 64) (output:B.bytes{72 <= B.length output})
  : Lemma
      (requires (
        let r = integer (Seq.slice raw 0 32) in
        let s = integer (Seq.slice raw 32 64) in
        Seq.index output 0 == 0x30uy /\
        Seq.index output 1 == U8.uint_to_t (B.length r + B.length s) /\
        Seq.equal (Seq.slice output 2 (2 + B.length r)) r /\
        Seq.equal (Seq.slice output (2 + B.length r) (2 + B.length r + B.length s)) s))
      (ensures Seq.equal (Seq.slice output 0 (B.length (encode raw))) (encode raw))
=
  encode_length raw;
  Seq.lemma_eq_intro (Seq.slice output 0 (B.length (encode raw))) (encode raw)
