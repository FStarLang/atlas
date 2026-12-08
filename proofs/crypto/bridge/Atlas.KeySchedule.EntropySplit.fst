module Atlas.KeySchedule.EntropySplit

(* Uniform byte strings split into independent uniform parts, stated
   against [Entropy.independent].  The bit-level work is
   [EntropyPartition.concatenation] / [partition]; this module repackages it
   in the joint-distribution form used by keygen samplers, e.g. the hybrid
   initiator's 96 seed bytes (ML-KEM d||z = 64 bytes, X25519 x = 32 bytes). *)

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module S = FStar.Seq
module R = Atlas.KeySchedule.Entropy
module P = Atlas.KeySchedule.EntropyPartition

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let join (#n #m:nat) (pair:B.bytes_of_len n & B.bytes_of_len m) : B.bytes_of_len (n+m) =
  B.append (fst pair) (snd pair)

let split (n m:nat) (bytes:B.bytes_of_len (n+m)) : B.bytes_of_len n & B.bytes_of_len m =
  (S.slice bytes 0 n, S.slice bytes n (n+m))

let sample_join (n m:nat) (test:B.bytes_of_len (n+m) -> Tot real)
  : Lemma (D.expect (R.sample (n+m)) test == D.expect (R.independent n m) (fun pair -> test (join pair)))
  = P.concatenation n m test;
    R.independent_joint_expectation n m (fun x y -> test (B.append x y));
    D.expect_ext (R.independent n m) (fun (x,y) -> test (B.append x y)) (fun pair -> test (join pair))

let sample_split (n m:nat) (test:B.bytes_of_len n & B.bytes_of_len m -> Tot real)
  : Lemma (D.expect (R.sample (n+m)) (fun bytes -> test (split n m bytes)) == D.expect (R.independent n m) test)
  = P.partition n m (fun x y -> test (x,y));
    D.expect_ext (R.sample (n+m)) (fun bytes -> test (split n m bytes))
      (fun bytes -> (fun x y -> test (x,y)) (S.slice bytes 0 n) (S.slice bytes n (n+m)));
    R.independent_joint_expectation n m (fun x y -> test (x,y));
    D.expect_ext (R.independent n m) (fun (x,y) -> test (x,y)) test

(* Distribution-level forms. *)
let sample_join_equivalent (n m:nat)
  : Lemma (D.equivalent (R.sample (n+m)) (D.map (join #n #m) (R.independent n m)))
  = introduce forall (f:B.bytes_of_len (n+m) -> Tot real).
      D.expect (R.sample (n+m)) f == D.expect (D.map (join #n #m) (R.independent n m)) f
    with (sample_join n m f; D.expect_map (R.independent n m) (join #n #m) f)

let sample_split_equivalent (n m:nat)
  : Lemma (D.equivalent (D.map (split n m) (R.sample (n+m))) (R.independent n m))
  = introduce forall (f:B.bytes_of_len n & B.bytes_of_len m -> Tot real).
      D.expect (D.map (split n m) (R.sample (n+m))) f == D.expect (R.independent n m) f
    with (sample_split n m f; D.expect_map (R.sample (n+m)) (split n m) f)

(* The hybrid initiator instance: 96 = 64 || 32. *)
let hybrid_initiator_seed (test:B.bytes_of_len 96 -> Tot real)
  : Lemma (D.expect (R.sample 96) test == D.expect (R.independent 64 32) (fun pair -> test (join pair)))
  = sample_join 64 32 test
