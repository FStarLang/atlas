module Atlas.KeySchedule.EntropyPartition

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module R = Atlas.KeySchedule.Entropy
module E = Atlas.KeySchedule.Encoding
module W = SSProve.Word
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module S = FStar.Seq
module U = TLS13.Wire.Spec.Reveal.Util

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let cat (x y:list bool) : W.word (L.length x + L.length y) =
  LP.append_length x y;
  L.append x y

#push-options "--fuel 1 --ifuel 0"
private let rec words (n m:nat) (test:W.word (n+m) -> Tot real)
  : Lemma
      (ensures D.expect (W.uniform (n+m)) test ==
        D.expect (W.uniform n) (fun x ->
          D.expect (W.uniform m) (fun y -> test (cat x y))))
      (decreases n)
  = if n = 0 then (
      assert (D.expect (W.uniform 0) (fun x ->
        D.expect (W.uniform m) (fun y -> test (cat x y))) ==
        D.expect (W.uniform m) (fun y -> test (cat [] y)))
        by (FStar.Tactics.trefl ());
      let nil (y:W.word m) : Lemma (cat [] y == y) =
        assert (cat [] y == y) by (FStar.Tactics.trefl ()) in
      FStar.Classical.forall_intro nil;
      D.expect_ext (W.uniform m) test (fun y -> test (cat [] y))
    ) else (
      let cons (bit:bool) : Lemma
          (D.expect (W.uniform (n-1)) (fun x ->
             D.expect (W.uniform m) (fun y -> test (cat (bit::x) y))) ==
           D.expect (W.uniform (n-1)) (fun x ->
             D.expect (W.uniform m) (fun y -> test (bit::cat x y)))) =
        let inner (x:W.word (n-1)) : Lemma
            (D.expect (W.uniform m) (fun y -> test (cat (bit::x) y)) ==
             D.expect (W.uniform m) (fun y -> test (bit::cat x y))) =
          let same (y:W.word m) : Lemma (cat (bit::x) y == bit::cat x y) =
            assert (cat (bit::x) y == bit::cat x y) by (FStar.Tactics.trefl ()) in
          FStar.Classical.forall_intro same;
          D.expect_ext (W.uniform m)
            (fun y -> test (cat (bit::x) y)) (fun y -> test (bit::cat x y)) in
        FStar.Classical.forall_intro inner;
        D.expect_ext (W.uniform (n-1))
          (fun x -> D.expect (W.uniform m) (fun y -> test (cat (bit::x) y)))
          (fun x -> D.expect (W.uniform m) (fun y -> test (bit::cat x y))) in
      cons false;
      cons true;
      let align (bit:bool) : Lemma
          (D.expect (W.uniform (n+m-1)) (fun xs -> test (bit::xs)) ==
           D.expect (W.uniform (n-1+m)) (fun xs -> test (bit::xs))) =
        D.expect_ext (W.uniform (n+m-1))
          (fun (xs:W.word (n+m-1)) -> test (bit::xs))
          (fun (xs:W.word (n-1+m)) -> test (bit::xs)) in
      align false;
      align true;
      W.uniform_step (n+m) test;
      W.uniform_step n (fun x ->
        D.expect (W.uniform m) (fun y -> test (cat x y)));
      words (n-1) m (fun rest -> test (false::rest));
      words (n-1) m (fun rest -> test (true::rest))
    )
#pop-options

private let rec unbits_append (x:list bool{L.length x % 8 == 0}) (y:list bool)
  : Lemma
      (ensures E.unbits (L.append x y) == L.append (E.unbits x) (E.unbits y))
      (decreases x)
  = E.octet_shape x;
    match x with
    | a::b::c::d::e::f::g::h::rest ->
      let prefix = [a;b;c;d;e;f;g;h] in
      E.octet_shape prefix;
      assert (L.append [a;b;c;d;e;f;g;h] rest == a::b::c::d::e::f::g::h::rest)
        by (FStar.Tactics.trefl ());
      unbits_append rest y;
      LP.append_assoc prefix rest y;
      E.unbits_prefix prefix rest;
      E.unbits_prefix prefix (L.append rest y)
    | _ -> ()

private let decode_append (n m:nat) (x:W.word (8*n)) (y:W.word (8*m))
  : Lemma (E.decode (cat x y) == B.append (E.decode x) (E.decode y))
  = unbits_append x y;
    LP.map_append E.to_byte (E.unbits x) (E.unbits y);
    U.lemma_of_list_append (L.map E.to_byte (E.unbits x)) (L.map E.to_byte (E.unbits y));
    S.lemma_eq_elim (B.append (E.decode x) (E.decode y)) (E.decode (cat x y))

#push-options "--fuel 1 --ifuel 0"
let concatenation n m test =
  assert (R.sample (n+m) ==
    D.map #(W.word (8*(n+m))) #(B.bytes_of_len (n+m))
      (fun bits -> E.decode bits) (W.uniform (8*(n+m))))
    by (FStar.Tactics.trefl ());
  assert (R.sample n ==
    D.map #(W.word (8*n)) #(B.bytes_of_len n)
      (fun bits -> E.decode bits) (W.uniform (8*n)))
    by (FStar.Tactics.trefl ());
  let inner (x:W.word (8*n)) : Lemma
      (D.expect (W.uniform (8*m)) (fun y -> test (E.decode (cat x y))) ==
       D.expect (R.sample m) (fun y -> test (B.append (E.decode x) y))) =
    let same (y:W.word (8*m)) : Lemma
        (test (E.decode (cat x y)) == test (B.append (E.decode x) (E.decode y))) =
      decode_append n m x y in
    FStar.Classical.forall_intro same;
    D.expect_ext (W.uniform (8*m))
      (fun y -> test (E.decode (cat x y)))
      (fun y -> test (B.append (E.decode x) (E.decode y)));
    D.expect_map #(W.word (8*m)) #(B.bytes_of_len m)
      (W.uniform (8*m)) (fun bits -> E.decode bits)
      (fun y -> test (B.append (E.decode x) y)) in
  FStar.Classical.forall_intro inner;
  D.expect_map #(W.word (8*(n+m))) #(B.bytes_of_len (n+m))
    (W.uniform (8*(n+m))) (fun bits -> E.decode bits) test;
  D.expect_ext (W.uniform (8*(n+m)))
    (fun (bits:W.word (8*(n+m))) -> test (E.decode bits))
    (fun (bits:W.word (8*n+8*m)) -> test (E.decode bits));
  words (8*n) (8*m) (fun bits -> test (E.decode bits));
  D.expect_ext (W.uniform (8*n))
    (fun x -> D.expect (W.uniform (8*m)) (fun y -> test (E.decode (cat x y))))
    (fun x -> D.expect (R.sample m) (fun y -> test (B.append (E.decode x) y)));
  D.expect_map #(W.word (8*n)) #(B.bytes_of_len n)
    (W.uniform (8*n)) (fun bits -> E.decode bits)
    (fun x -> D.expect (R.sample m) (fun y -> test (B.append x y)))
#pop-options

let partition n m test =
  let sliced = fun (bytes:B.bytes_of_len (n+m)) ->
    test (S.slice bytes 0 n) (S.slice bytes n (n+m)) in
  let outer (x:B.bytes_of_len n) : Lemma
      (D.expect (R.sample m) (fun y -> sliced (B.append x y)) ==
       D.expect (R.sample m) (test x)) =
    let inner (y:B.bytes_of_len m) : Lemma (sliced (B.append x y) == test x y) =
      S.append_slices x y;
      S.lemma_eq_elim x (S.slice (B.append x y) 0 n);
      S.lemma_eq_elim y (S.slice (B.append x y) n (n+m)) in
    FStar.Classical.forall_intro inner;
    D.expect_ext (R.sample m) (fun y -> sliced (B.append x y)) (test x) in
  FStar.Classical.forall_intro outer;
  concatenation n m sliced;
  D.expect_ext (R.sample n)
    (fun x -> D.expect (R.sample m) (fun y -> sliced (B.append x y)))
    (fun x -> D.expect (R.sample m) (test x))

let server_material test =
  let split (random:B.bytes_of_len 32) (rest:B.bytes_of_len 96) =
    test random (S.slice rest 0 32) (S.slice rest 32 96) in
  let same (bytes:B.bytes_of_len 128) : Lemma
      (split (S.slice bytes 0 32) (S.slice bytes 32 128) ==
       test (S.slice bytes 0 32) (S.slice bytes 32 64) (S.slice bytes 64 128)) =
    S.slice_slice bytes 32 128 0 32;
    S.slice_slice bytes 32 128 32 96 in
  FStar.Classical.forall_intro same;
  D.expect_ext (R.sample 128)
    (fun bytes -> split (S.slice bytes 0 32) (S.slice bytes 32 128))
    (fun bytes -> test (S.slice bytes 0 32) (S.slice bytes 32 64) (S.slice bytes 64 128));
  partition 32 96 split;
  let inner (random:B.bytes_of_len 32) : Lemma
      (D.expect (R.sample 96) (split random) ==
       D.expect (R.sample 32) (fun seed -> D.expect (R.sample 64) (test random seed))) =
    D.expect_ext (R.sample 96) (split random)
      (fun bytes -> test random (S.slice bytes 0 32) (S.slice bytes 32 (32+64)));
    partition 32 64 (test random) in
  FStar.Classical.forall_intro inner;
  D.expect_ext (R.sample 32)
    (fun random -> D.expect (R.sample 96) (split random))
    (fun random -> D.expect (R.sample 32) (fun seed -> D.expect (R.sample 64) (test random seed)))

let server_attempt failure on_failure test =
  let observed = fun (result:option (B.bytes_of_len 128)) -> match result with
    | None -> on_failure
    | Some bytes -> test (S.slice bytes 0 32) (S.slice bytes 32 64) (S.slice bytes 64 128) in
  assert (D.expect (R.attempt 128 failure) observed ==
    D.weight_value failure *. observed None +.
    (1.0R -. D.weight_value failure) *.
      D.expect (D.map (fun bytes -> Some bytes) (R.sample 128)) observed)
    by (FStar.Tactics.trefl ());
  D.expect_map (R.sample 128) (fun bytes -> Some bytes) observed;
  D.expect_ext (R.sample 128)
    (fun bytes -> observed (Some bytes))
    (fun bytes -> test (S.slice bytes 0 32) (S.slice bytes 32 64) (S.slice bytes 64 128));
  server_material test

private let constant (n:nat) (c:real)
  : Lemma (D.expect (R.sample n) (fun _ -> c) == c) =
  R.normalized n;
  D.expect_scale (R.sample n) c (fun _ -> 1.0R);
  D.expect_ext (R.sample n) (fun _ -> c *. 1.0R) (fun _ -> c)

let server_random_point target =
  let test = D.indicator #(B.bytes_of_len 32) (fun random -> random = target) in
  let inner (random:B.bytes_of_len 32) : Lemma
      (D.expect (R.sample 96) (fun _ -> test random) == test random) =
    constant 96 (test random) in
  FStar.Classical.forall_intro inner;
  partition 32 96 (fun random _ -> test random);
  D.expect_ext (R.sample 128)
    (fun bytes -> test (S.slice bytes 0 32))
    (D.indicator #(B.bytes_of_len 128) (fun bytes -> S.slice bytes 0 32 = target));
  D.expect_ext (R.sample 32)
    (fun random -> D.expect (R.sample 96) (fun _ -> test random)) test;
  R.uniform_point 32 target
