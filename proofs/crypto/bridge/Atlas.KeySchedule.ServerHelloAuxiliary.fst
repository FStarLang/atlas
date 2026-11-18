module Atlas.KeySchedule.ServerHelloAuxiliary

open FStar.Real

module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Public = Atlas.KeySchedule.EntropyPublic
module Server = Atlas.KeySchedule.ServerHelloFactor
module Hello = Atlas.KeySchedule.ServerHelloSampling
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let sample = option (B.bytes_of_len 32 & B.bytes_of_len 64)

let material (seed:B.bytes_of_len 32) (value:sample) : option (B.bytes_of_len 128) =
  match value with
  | None -> None
  | Some (random,tail) -> Some (B.append random (B.append seed tail))

let observed (ready:bool) (seed:B.bytes_of_len 32) (value:sample) : Hello.outcome =
  Hello.observed ready (material seed value)

let success : D.dist sample =
  D.bind (Entropy.sample 32) (fun random ->
    D.map #(B.bytes_of_len 64) #sample (fun tail -> Some (random,tail)) (Entropy.sample 64))

let run (failure:D.weight) : D.dist sample =
  D.Weighted failure (D.Return None) success

private let success_expectation (ready:bool) (seed:B.bytes_of_len 32) (test:Hello.outcome -> Tot real)
  : Lemma (
      D.expect (Server.success ready seed) test ==
      D.expect success (fun value -> test (observed ready seed value)))
  =
  D.expect_bind (Entropy.sample 32)
    (fun random -> D.map #(B.bytes_of_len 64) #Hello.outcome
      (fun tail -> Hello.observed ready (Some (B.append random (B.append seed tail))))
      (Entropy.sample 64)) test;
  D.expect_bind (Entropy.sample 32)
    (fun random -> D.map #(B.bytes_of_len 64) #sample (fun tail -> Some (random,tail)) (Entropy.sample 64))
    (fun value -> test (observed ready seed value));
  let one (random:B.bytes_of_len 32)
    : Lemma (
        D.expect (D.map #(B.bytes_of_len 64) #Hello.outcome
          (fun tail -> Hello.observed ready (Some (B.append random (B.append seed tail))))
          (Entropy.sample 64)) test ==
        D.expect (D.map #(B.bytes_of_len 64) #sample (fun tail -> Some (random,tail)) (Entropy.sample 64))
          (fun value -> test (observed ready seed value))) =
    D.expect_map_as #(B.bytes_of_len 64) #Hello.outcome (Entropy.sample 64)
      (fun tail -> Hello.observed ready (Some (B.append random (B.append seed tail)))) test
      (fun tail -> test (Hello.observed ready (Some (B.append random (B.append seed tail)))));
    D.expect_map_as #(B.bytes_of_len 64) #sample (Entropy.sample 64) (fun tail -> Some (random,tail))
      (fun value -> test (observed ready seed value))
      (fun tail -> test (Hello.observed ready (Some (B.append random (B.append seed tail))))) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun random -> D.expect ((fun random -> D.map #(B.bytes_of_len 64) #Hello.outcome
      (fun tail -> Hello.observed ready (Some (B.append random (B.append seed tail))))
      (Entropy.sample 64)) random) test)
    (fun random -> D.expect ((fun random -> D.map #(B.bytes_of_len 64) #sample
      (fun tail -> Some (random,tail)) (Entropy.sample 64)) random)
      (fun value -> test (observed ready seed value)))

let expectation (failure:D.weight) (ready:bool) (seed:B.bytes_of_len 32) (test:Hello.outcome -> Tot real)
  : Lemma (
      D.expect (Server.with_seed failure ready seed) test ==
      D.expect (run failure) (fun value -> test (observed ready seed value)))
  = success_expectation ready seed test

let public_history (left right:RT.trace) (one two:B.bytes_of_len 32) (ready other:bool) (value:sample)
  : Lemma
      (requires RT.public_history left == RT.public_history right)
      (ensures
        RT.public_history (L.append left [(observed ready one value).draw]) ==
        RT.public_history (L.append right [(observed other two value).draw]))
  =
  (match value with | None -> () | Some (random,tail) -> ());
  Public.append left right [(observed ready one value).draw] [(observed other two value).draw]

let normalized (failure:D.weight) : Lemma (D.mass (run failure) == 1.0R) =
  Entropy.normalized 32;
  Entropy.normalized 64;
  let one (random:B.bytes_of_len 32)
    : Lemma (D.mass (D.map #(B.bytes_of_len 64) #sample
        (fun tail -> Some (random,tail)) (Entropy.sample 64)) == 1.0R) =
    D.expect_map #(B.bytes_of_len 64) #sample (Entropy.sample 64) (fun tail -> Some (random,tail)) (fun _ -> 1.0R) in
  FStar.Classical.forall_intro one;
  D.expect_bind (Entropy.sample 32)
    (fun random -> D.map #(B.bytes_of_len 64) #sample (fun tail -> Some (random,tail)) (Entropy.sample 64))
    (fun _ -> 1.0R);
  D.expect_ext (Entropy.sample 32)
    (fun random -> D.mass ((fun random ->
      D.map #(B.bytes_of_len 64) #sample (fun tail -> Some (random,tail)) (Entropy.sample 64)) random))
    (fun _ -> 1.0R)
