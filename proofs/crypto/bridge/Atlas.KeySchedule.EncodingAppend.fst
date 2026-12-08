module Atlas.KeySchedule.EncodingAppend

(* The bit encoding of byte strings commutes with concatenation, and its
   slices at byte boundaries are the encodings of the byte slices. *)

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module S = FStar.Seq
module SP = FStar.Seq.Properties

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let rec seq_of_list_append (#a:Type) (l1 l2:list a)
  : Lemma (ensures S.seq_of_list (L.append l1 l2) == S.append (S.seq_of_list l1) (S.seq_of_list l2))
      (decreases l1) =
  match l1 with
  | [] ->
    SP.lemma_seq_of_list_induction #a [];
    assert (S.equal (S.append (S.seq_of_list l1) (S.seq_of_list l2)) (S.seq_of_list l2))
  | hd::tl ->
    seq_of_list_append tl l2;
    SP.lemma_seq_of_list_induction (hd::L.append tl l2);
    SP.lemma_seq_of_list_induction l1;
    S.lemma_eq_elim (S.cons hd (S.append (S.seq_of_list tl) (S.seq_of_list l2)))
      (S.append (S.cons hd (S.seq_of_list tl)) (S.seq_of_list l2))

let seq_to_list_append (#a:Type) (s1 s2:S.seq a)
  : Lemma (S.seq_to_list (S.append s1 s2) == L.append (S.seq_to_list s1) (S.seq_to_list s2)) =
  let l1 = S.seq_to_list s1 in
  let l2 = S.seq_to_list s2 in
  SP.lemma_seq_list_bij s1;
  SP.lemma_seq_list_bij s2;
  seq_of_list_append l1 l2;
  SP.lemma_list_seq_bij (L.append l1 l2)

let from_bytes_append (a b:B.bytes)
  : Lemma (E.from_bytes (S.append a b) == L.append (E.from_bytes a) (E.from_bytes b)) =
  seq_to_list_append a b;
  LP.map_append E.from_byte (S.seq_to_list a) (S.seq_to_list b)

let rec bits_append (l1 l2:TLS.Types.bytes)
  : Lemma (ensures E.bits (L.append l1 l2) == L.append (E.bits l1) (E.bits l2)) (decreases l1) =
  match l1 with
  | [] -> ()
  | x::rest ->
    bits_append rest l2;
    LP.append_assoc (E.byte_bits x) (E.bits rest) (E.bits l2)

let encode_append (a b:B.bytes)
  : Lemma (E.encode (S.append a b) == L.append (E.encode a) (E.encode b)) =
  from_bytes_append a b;
  bits_append (E.from_bytes a) (E.from_bytes b)

(* Splitting the encoding of a concatenation at a byte boundary. *)
let rec split_at_append (#a:Type) (l1 l2:list a)
  : Lemma (ensures L.splitAt (L.length l1) (L.append l1 l2) == (l1, l2)) (decreases l1) =
  match l1 with [] -> () | _::tl -> split_at_append tl l2

let encode_split (a b:B.bytes)
  : Lemma (L.splitAt (8 * B.length a) (E.encode (S.append a b)) == (E.encode a, E.encode b)) =
  encode_append a b;
  split_at_append (E.encode a) (E.encode b)

(* The encoding of a slice at byte boundaries is determined by the halves. *)
let encode_halves (s:B.bytes) (n:nat{n <= B.length s})
  : Lemma (E.encode s == L.append (E.encode (S.slice s 0 n)) (E.encode (S.slice s n (B.length s)))) =
  S.lemma_split s n;
  encode_append (S.slice s 0 n) (S.slice s n (B.length s))
