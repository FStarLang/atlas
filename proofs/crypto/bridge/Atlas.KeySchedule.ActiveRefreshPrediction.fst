module Atlas.KeySchedule.ActiveRefreshPrediction

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module W = SSProve.Word
module E = Atlas.KeySchedule.Entropy
module P = Atlas.KeySchedule.EntropyPartition
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module S = FStar.Seq
module L = FStar.List.Tot

unfold let nonce = B.bytes_of_len 32
unfold let material = B.bytes_of_len 128
let hit (xs:list nonce) (v:material) = L.mem (S.slice v 0 32) xs
let predicted (xs:list nonce) (d:option material) = match d with | Some v -> hit xs v | None -> false

private let rec union (xs:list nonce) : Lemma
  (D.probability #material (E.sample 128) (hit xs) <=. of_int (L.length xs) *. W.point_mass 256) (decreases xs) =
  let d = E.sample 128 in
  match xs with
  | [] ->
    D.expect_ext #material d (D.indicator (hit xs)) (fun _ -> 0.0R *. 1.0R);
    D.expect_scale #material d 0.0R (fun _ -> 1.0R);
    assert (of_int (L.length xs) == 0.0R)
  | x::tail ->
    union tail;
    SSProve.Game.union_bound #material (E.sample 128) (fun v -> S.slice v 0 32 = x) (hit tail);
    D.expect_ext #material (E.sample 128) (D.indicator #material (hit xs))
      (D.indicator #material (fun v -> S.slice v 0 32 = x || hit tail v));
    P.server_random_point x;
    assert (D.probability #material (E.sample 128) (fun v -> S.slice v 0 32 = x) == W.point_mass 256);
    assert (D.probability #material (E.sample 128) (hit xs) <=. W.point_mass 256 +. D.probability #material (E.sample 128) (hit tail));
    assert (of_int (L.length xs) == 1.0R +. of_int (L.length tail));
    assert (of_int (L.length xs) *. W.point_mass 256 == W.point_mass 256 +. of_int (L.length tail) *. W.point_mass 256)

private let attempt (n:nat) (w:D.weight) (f:option (B.bytes_of_len n) -> Tot real) : Lemma
  (D.expect (E.attempt n w) f == D.weight_value w *. f None +.
    (1.0R -. D.weight_value w) *. D.expect (D.map #(B.bytes_of_len n) #(option (B.bytes_of_len n))
      (fun v -> Some v) (E.sample n)) f) = ()

// The predictions are fixed only at the refresh call, after all prior
// replies. RNG failure and a sentinel collision are not resampled.
let bound (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace) (xs:list nonce)
  : Lemma (D.probability (rng history 128) (predicted xs) <=. of_int (L.length xs) *. W.point_mass 256) =
  let f = D.indicator #(option material) (predicted xs) in let weight = policy (RT.public_history history) 128 in
  D.expect_map_as #material #(option material) (E.sample 128) (fun v -> Some v) f (D.indicator #material (hit xs));
  assert (f None == 0.0R);
  D.probability_bounds (E.sample 128) (hit xs);
  assert (D.expect (rng history 128) f == D.expect (R.ideal_source policy history 128) f);
  attempt 128 weight f;
  assert (D.expect (E.attempt 128 weight) f ==
    (1.0R -. D.weight_value weight) *. D.probability (E.sample 128) (hit xs));
  union xs
