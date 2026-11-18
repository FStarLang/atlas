module Atlas.KeySchedule.EntropyFactor

open FStar.Real

module B = TLS13.Bytes
module D = SSProve.Distribution
module Entropy = Atlas.KeySchedule.Entropy

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let constant (#a:Type0) (d:D.dist a) (value:real)
  : Lemma (D.expect d (fun _ -> value) == D.mass d *. value)
  =
  D.expect_scale d value (fun _ -> 1.0R);
  D.expect_ext d (fun _ -> value *. 1.0R) (fun _ -> value)

let rec exchange (#a #b:Type0) (left:D.dist a) (right:D.dist b)
  (test:a -> b -> Tot real)
  : Lemma
      (ensures
        D.expect left (fun x -> D.expect right (test x)) ==
        D.expect right (fun y -> D.expect left (fun x -> test x y)))
      (decreases left)
  =
  match left with
  | D.Return x ->
    D.expect_ext right (test x) (fun y -> D.expect left (fun x -> test x y))
  | D.Abort ->
    constant right 0.0R;
    D.expect_ext right (fun _ -> 0.0R) (fun y -> D.expect left (fun x -> test x y))
  | D.Choice l r ->
    exchange l right test;
    exchange r right test;
    let f y = D.expect l (fun x -> test x y) in
    let g y = D.expect r (fun x -> test x y) in
    D.expect_add right f g;
    D.expect_scale right (1.0R /. 2.0R) (fun y -> f y +. g y);
    D.expect_ext right (fun y -> (1.0R /. 2.0R) *. (f y +. g y))
      (fun y -> D.expect left (fun x -> test x y))
  | D.Weighted weight l r ->
    exchange l right test;
    exchange r right test;
    let w = D.weight_value weight in
    let f y = D.expect l (fun x -> test x y) in
    let g y = D.expect r (fun x -> test x y) in
    D.expect_scale right w f;
    D.expect_scale right (1.0R -. w) g;
    D.expect_add right (fun y -> w *. f y) (fun y -> (1.0R -. w) *. g y);
    D.expect_ext right (fun y -> w *. f y +. (1.0R -. w) *. g y)
      (fun y -> D.expect left (fun x -> test x y))

let attempted (n:nat) (failure:D.weight) (seed:B.bytes_of_len n)
  : D.dist (option (B.bytes_of_len n)) =
  D.Weighted failure (D.Return None) (D.Return (Some seed))

let presampled (n:nat) (failure:D.weight) : D.dist (option (B.bytes_of_len n)) =
  D.bind (Entropy.sample n) (attempted n failure)

let attempt_expectation (n:nat) (failure:D.weight) (test:option (B.bytes_of_len n) -> Tot real)
  : Lemma (
      D.expect (Entropy.attempt n failure) test ==
      D.expect (Entropy.sample n) (fun seed -> D.expect (attempted n failure seed) test))
  =
  Entropy.normalized n;
  D.expect_map (Entropy.sample n) (fun seed -> Some seed) test;
  let w = D.weight_value failure in
  constant (Entropy.sample n) (w *. test None);
  D.expect_scale (Entropy.sample n) (1.0R -. w) (fun seed -> test (Some seed));
  D.expect_add (Entropy.sample n) (fun _ -> w *. test None)
    (fun seed -> (1.0R -. w) *. test (Some seed));
  D.expect_ext (Entropy.sample n)
    (fun seed -> w *. test None +. (1.0R -. w) *. test (Some seed))
    (fun seed -> D.expect (attempted n failure seed) test)

let attempt_equivalent (n:nat) (failure:D.weight)
  : Lemma (D.equivalent (Entropy.attempt n failure) (presampled n failure))
  =
  let law (test:option (B.bytes_of_len n) -> Tot real)
    : Lemma (D.expect (Entropy.attempt n failure) test == D.expect (presampled n failure) test) =
    attempt_expectation n failure test;
    D.expect_bind (Entropy.sample n) (attempted n failure) test in
  FStar.Classical.forall_intro law
