module Atlas.KeySchedule.EntropyPartition

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module R = Atlas.KeySchedule.Entropy
module S = FStar.Seq
module W = SSProve.Word

val concatenation (n m:nat) (test:B.bytes_of_len (n+m) -> Tot real)
  : Lemma
      (D.expect (R.sample (n+m)) test ==
       D.expect (R.sample n) (fun x ->
         D.expect (R.sample m) (fun y -> test (B.append x y))))

val partition (n m:nat)
  (test:B.bytes_of_len n -> B.bytes_of_len m -> Tot real)
  : Lemma
      (D.expect (R.sample (n+m))
         (fun bytes -> test (S.slice bytes 0 n) (S.slice bytes n (n+m))) ==
       D.expect (R.sample n) (fun x -> D.expect (R.sample m) (test x)))

val server_material
  (test:B.bytes_of_len 32 -> B.bytes_of_len 32 -> B.bytes_of_len 64 -> Tot real)
  : Lemma
      (D.expect (R.sample 128)
         (fun bytes -> test (S.slice bytes 0 32) (S.slice bytes 32 64)
                           (S.slice bytes 64 128)) ==
       D.expect (R.sample 32) (fun random ->
         D.expect (R.sample 32) (fun seed ->
           D.expect (R.sample 64) (test random seed))))

val server_attempt (failure:D.weight) (on_failure:real)
  (test:B.bytes_of_len 32 -> B.bytes_of_len 32 -> B.bytes_of_len 64 -> Tot real)
  : Lemma
      (D.expect (R.attempt 128 failure)
         (fun result -> match result with
           | None -> on_failure
           | Some bytes -> test (S.slice bytes 0 32) (S.slice bytes 32 64)
                                (S.slice bytes 64 128)) ==
       D.weight_value failure *. on_failure +.
       (1.0R -. D.weight_value failure) *.
         D.expect (R.sample 32) (fun random ->
           D.expect (R.sample 32) (fun seed ->
             D.expect (R.sample 64) (test random seed))))

val server_random_point (target:B.bytes_of_len 32)
  : Lemma
      (D.probability (R.sample 128) (fun bytes -> S.slice bytes 0 32 = target) ==
       W.point_mass 256)
