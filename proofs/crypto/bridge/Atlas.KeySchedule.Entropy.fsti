module Atlas.KeySchedule.Entropy

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module W = SSProve.Word
module E = Atlas.KeySchedule.Encoding

// The ideal entropy model, not a consequence of the OS RNG buffer contract.
let sample (n:nat) : D.dist (B.bytes_of_len n) =
  D.map #(W.word (8*n)) #(B.bytes_of_len n) (fun bits -> E.decode bits) (W.uniform (8*n))

let independent (n m:nat) : D.dist (B.bytes_of_len n & B.bytes_of_len m) =
  D.bind (sample n) (fun left -> D.map (fun right -> left,right) (sample m))

val normalized (n:nat) : Lemma (D.mass (sample n) == 1.0R)

val uniform_point (n:nat) (target:B.bytes_of_len n)
  : Lemma (D.probability (sample n) (fun bytes -> bytes = target) == W.point_mass (8*n))

val independent_joint_expectation (n m:nat)
  (test:B.bytes_of_len n -> B.bytes_of_len m -> Tot real)
  : Lemma
      (D.expect (independent n m) (fun (x,y) -> test x y) ==
       D.expect (sample n) (fun x -> D.expect (sample m) (test x)))

val independent_expectation (n m:nat)
  (left:B.bytes_of_len n -> Tot real) (right:B.bytes_of_len m -> Tot real)
  : Lemma
      (D.expect (independent n m) (fun pair -> left (fst pair) *. right (snd pair)) ==
        D.expect (sample n) left *. D.expect (sample m) right)

let attempt (n:nat) (failure:D.weight) : D.dist (option (B.bytes_of_len n)) =
  D.Weighted failure (D.Return None) (D.map (fun bytes -> Some bytes) (sample n))

val attempt_normalized (n:nat) (failure:D.weight)
  : Lemma (D.mass (attempt n failure) == 1.0R)

val failure_probability (n:nat) (failure:D.weight)
  : Lemma (D.probability (attempt n failure) (fun result -> None? result) == D.weight_value failure)

val success_point (n:nat) (failure:D.weight) (target:B.bytes_of_len n)
  : Lemma (D.probability (attempt n failure) (fun result -> result = Some target) ==
      (1.0R -. D.weight_value failure) *. W.point_mass (8*n))
