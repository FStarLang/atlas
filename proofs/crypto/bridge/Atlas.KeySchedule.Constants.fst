module Atlas.KeySchedule.Constants

open TLS.Types
module B = TLS13.Bytes
module K = TLS13.Keys
module Core = TLS.Core
module E = Atlas.KeySchedule.Encoding
module S = TLS.Secrets
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module U = FStar.UInt
module L = FStar.List.Tot
module Labels = TLS.KeySchedule
open FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec zero_sequence (n:nat)
  : Lemma (Seq.seq_of_list (S.zeros n) == Seq.create n false) =
  if n > 0 then zero_sequence (n-1);
  Seq.lemma_eq_intro (Seq.seq_of_list (S.zeros n)) (Seq.create n false)

let zero_byte () : Lemma (E.byte_bits 0 == S.zeros 8) =
  zero_sequence 8;
  assert_norm (U.zero 8 == 0);
  assert_norm (FStar.BitVector.zero_vec #8 == Seq.create 8 false);
  FStar.Classical.forall_intro (fun (i:nat{i < 8}) -> U.zero_to_vec_lemma #8 i);
  Seq.lemma_eq_intro (U.to_vec #8 0) (Seq.create 8 false);
  SP.lemma_list_seq_bij (S.zeros 8)

let rec zero_bytes (n:nat) : xs:bytes{L.length xs == n} =
  if n = 0 then [] else 0::zero_bytes (n-1)

let rec zero_bytes_sequence (n:nat)
  : Lemma (E.to_bytes (zero_bytes n) == B.zeros n) =
  if n > 0 then zero_bytes_sequence (n-1);
  Seq.lemma_eq_intro (E.to_bytes (zero_bytes n)) (B.zeros n)

let rec zeros_append (n m:nat)
  : Lemma (S.zeros n @ S.zeros m == S.zeros (n+m)) =
  if n > 0 then zeros_append (n-1) m

let rec zero_bits (n:nat)
  : Lemma (E.bits (zero_bytes n) == S.zeros (8*n)) =
  if n > 0 then (
    zero_bits (n-1);
    zero_byte ();
    zeros_append 8 (8*(n-1))
  )

let zero_encoding (n:nat) : Lemma (E.encode (B.zeros n) == S.zeros (8*n)) =
  zero_bytes_sequence n;
  E.bytes_roundtrip (zero_bytes n);
  zero_bits n

type derived_name = n:name{n == ESALT \/ n == HSALT \/ n == CHT \/ n == SHT \/ n == CAT \/ n == SAT}

let label (n:derived_name) : b:B.bytes{0 < B.length b /\ B.length b <= 249} =
  match n with
  | ESALT | HSALT -> K.label_derived
  | CHT -> K.label_c_hs_traffic
  | SHT -> K.label_s_hs_traffic
  | CAT -> K.label_c_ap_traffic
  | SAT -> K.label_s_ap_traffic

let label_list (l:Labels.label) = L.map E.to_byte (Labels.label_bytes l)

let labels (n:derived_name)
  : Lemma (Core.label n false == Some (E.from_bytes (label n))) =
  match n with
  | ESALT | HSALT ->
    assert_norm (L.length (norm [delta; iota; zeta; primops] (label_list Labels.Derived)) == 7);
    assert_norm (E.to_bytes (Labels.label_bytes Labels.Derived) ==
      Seq.seq_of_list (norm [delta; iota; zeta; primops] (label_list Labels.Derived)));
    SP.intro_of_list K.label_derived
      (norm [delta; iota; zeta; primops] (label_list Labels.Derived));
    E.bytes_roundtrip (Labels.label_bytes Labels.Derived);
    assert_norm (Core.label ESALT false == Some (Labels.label_bytes Labels.Derived));
    assert_norm (Core.label HSALT false == Some (Labels.label_bytes Labels.Derived))
  | CHT ->
    assert_norm (L.length (norm [delta; iota; zeta; primops] (label_list Labels.ClientHandshake)) == 12);
    assert_norm (E.to_bytes (Labels.label_bytes Labels.ClientHandshake) ==
      Seq.seq_of_list (norm [delta; iota; zeta; primops] (label_list Labels.ClientHandshake)));
    SP.intro_of_list K.label_c_hs_traffic
      (norm [delta; iota; zeta; primops] (label_list Labels.ClientHandshake));
    E.bytes_roundtrip (Labels.label_bytes Labels.ClientHandshake);
    assert_norm (Core.label CHT false == Some (Labels.label_bytes Labels.ClientHandshake))
  | SHT ->
    assert_norm (L.length (norm [delta; iota; zeta; primops] (label_list Labels.ServerHandshake)) == 12);
    assert_norm (E.to_bytes (Labels.label_bytes Labels.ServerHandshake) ==
      Seq.seq_of_list (norm [delta; iota; zeta; primops] (label_list Labels.ServerHandshake)));
    SP.intro_of_list K.label_s_hs_traffic
      (norm [delta; iota; zeta; primops] (label_list Labels.ServerHandshake));
    E.bytes_roundtrip (Labels.label_bytes Labels.ServerHandshake);
    assert_norm (Core.label SHT false == Some (Labels.label_bytes Labels.ServerHandshake))
  | CAT ->
    assert_norm (L.length (norm [delta; iota; zeta; primops] (label_list Labels.ClientApplication)) == 12);
    assert_norm (E.to_bytes (Labels.label_bytes Labels.ClientApplication) ==
      Seq.seq_of_list (norm [delta; iota; zeta; primops] (label_list Labels.ClientApplication)));
    SP.intro_of_list K.label_c_ap_traffic
      (norm [delta; iota; zeta; primops] (label_list Labels.ClientApplication));
    E.bytes_roundtrip (Labels.label_bytes Labels.ClientApplication);
    assert_norm (Core.label CAT false == Some (Labels.label_bytes Labels.ClientApplication))
  | SAT ->
    assert_norm (L.length (norm [delta; iota; zeta; primops] (label_list Labels.ServerApplication)) == 12);
    assert_norm (E.to_bytes (Labels.label_bytes Labels.ServerApplication) ==
      Seq.seq_of_list (norm [delta; iota; zeta; primops] (label_list Labels.ServerApplication)));
    SP.intro_of_list K.label_s_ap_traffic
      (norm [delta; iota; zeta; primops] (label_list Labels.ServerApplication));
    E.bytes_roundtrip (Labels.label_bytes Labels.ServerApplication);
    assert_norm (Core.label SAT false == Some (Labels.label_bytes Labels.ServerApplication))
