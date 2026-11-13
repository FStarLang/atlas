module Atlas.KeySchedule.Encoding

module T = TLS.Types
module B = TLS13.Bytes
module W = SSProve.Word
module L = FStar.List.Tot
module S = FStar.Seq
module SP = FStar.Seq.Properties
module U = FStar.UInt
module U8 = FStar.UInt8
open FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let to_byte (x:T.byte) : U8.t = U8.uint_to_t x
let from_byte (x:U8.t) : T.byte = U8.v x

let to_bytes (xs:T.bytes) : b:B.bytes{B.length b == L.length xs} =
  S.seq_of_list (L.map to_byte xs)

let from_bytes (xs:B.bytes) : b:T.bytes{L.length b == B.length xs} =
  L.map from_byte (S.seq_to_list xs)

let rec map_roundtrip (xs:T.bytes)
  : Lemma (L.map from_byte (L.map to_byte xs) == xs) =
  match xs with | [] -> () | _::rest -> map_roundtrip rest

let rec map_inverse (xs:list U8.t)
  : Lemma (L.map to_byte (L.map from_byte xs) == xs) =
  match xs with | [] -> () | _::rest -> map_inverse rest

let bytes_roundtrip (xs:T.bytes) : Lemma (from_bytes (to_bytes xs) == xs) =
  SP.lemma_list_seq_bij (L.map to_byte xs);
  map_roundtrip xs

let bytes_inverse (xs:B.bytes) : Lemma (to_bytes (from_bytes xs) == xs) =
  map_inverse (S.seq_to_list xs);
  SP.lemma_seq_list_bij xs

let byte_bits (x:T.byte) : W.word 8 = S.seq_to_list (U.to_vec #8 x)

let rec bits (xs:T.bytes) : Tot (W.word (8 * L.length xs)) (decreases xs) =
  match xs with
  | [] -> []
  | x::rest ->
    FStar.List.Tot.Properties.append_length (byte_bits x) (bits rest);
    byte_bits x @ bits rest

#push-options "--fuel 10"
let octet_shape (xs:list bool)
  : Lemma
      (match xs with
       | _::_::_::_::_::_::_::_::rest -> L.length xs == 8 + L.length rest
       | _ -> L.length xs < 8)
  = ()
#pop-options

let rec unbits (xs:list bool) : Tot (b:T.bytes{L.length b == L.length xs / 8}) (decreases xs) =
  octet_shape xs;
  match xs with
  | a::b::c::d::e::f::g::h::rest ->
    assert (L.length xs / 8 == 1 + L.length rest / 8);
    octet_shape [a;b;c;d;e;f;g;h];
    U.from_vec #8 (S.seq_of_list [a;b;c;d;e;f;g;h]) :: unbits rest
  | _ -> []

#push-options "--fuel 10"
let unbits_prefix (prefix:W.word 8) (rest:list bool)
  : Lemma (unbits (prefix @ rest) == U.from_vec #8 (S.seq_of_list prefix) :: unbits rest) =
  match prefix with
  | _::_::_::_::_::_::_::_::[] -> ()
  | _ -> ()
#pop-options

let rec bits_roundtrip (xs:T.bytes) : Lemma (unbits (bits xs) == xs) =
  match xs with
  | [] -> ()
  | x::rest ->
    bits_roundtrip rest;
    unbits_prefix (byte_bits x) (bits rest);
    SP.lemma_seq_list_bij (U.to_vec #8 x);
    U.inverse_num_lemma #8 x

let rec bits_inverse (xs:list bool{L.length xs % 8 == 0})
  : Lemma (bits (unbits xs) == xs) (decreases xs) =
  octet_shape xs;
  match xs with
  | a::b::c::d::e::f::g::h::rest ->
    assert (L.length rest % 8 == 0);
    bits_inverse rest;
    let prefix = [a;b;c;d;e;f;g;h] in
    octet_shape prefix;
    assert ([a;b;c;d;e;f;g;h] @ rest == a::b::c::d::e::f::g::h::rest)
      by (FStar.Tactics.trefl ());
    let vec = S.seq_of_list prefix in
    U.inverse_vec_lemma #8 vec;
    S.lemma_eq_elim vec (U.to_vec #8 (U.from_vec #8 vec));
    SP.lemma_list_seq_bij prefix
  | _ -> ()

let encode (xs:B.bytes) : W.word (8 * B.length xs) = bits (from_bytes xs)
let decode (xs:list bool) : b:B.bytes{B.length b == L.length xs / 8} = to_bytes (unbits xs)

let decode_encode (xs:B.bytes) : Lemma (decode (encode xs) == xs) =
  bits_roundtrip (from_bytes xs);
  bytes_inverse xs

let encode_decode (xs:list bool{L.length xs % 8 == 0})
  : Lemma (encode (decode xs) == xs) =
  bytes_roundtrip (unbits xs);
  bits_inverse xs
