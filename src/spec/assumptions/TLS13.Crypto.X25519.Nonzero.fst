module TLS13.Crypto.X25519.Nonzero

module Seq = FStar.Seq
module S8 = Hacl.Secret.UInt8
module B = Hacl.Spec.Bytes
module U = FStar.UInt
module M = FStar.Math.Lemmas
module Euclid = FStar.Math.Euclid
module X = Spec.Curve25519
module XC = Spec.Curve25519.Correctness
module Mont = Spec.Curve25519.Montgomery
module Ed = Spec.Ed25519
module Group = Spec.Ed25519.Group
module SM = Spec.Ed25519.Smul
module Order = Spec.Ed25519.Order
module ECDSA = Spec.Group.ECDSA
module Prime = TLS13.Crypto.X25519.Order

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

#push-options "--fuel 0 --ifuel 0"
let mask_bounds (x:U.uint_t 8)
  : Lemma
      (U.logand #8 x 248 % 8 == 0 /\
        64 <= U.logor #8 (U.logand #8 x 127) 64 /\
        U.logor #8 (U.logand #8 x 127) 64 < 128) =
  U.logand_mask #8 (U.logand #8 x 248) 3;
  U.logand_associative #8 x 248 7;
  U.logand_mask #8 248 3;
  assert_norm (U.zero 8 == 0 /\ pow2 3 == 8);
  U.logand_lemma_1 #8 x;
  assert (U.logand #8 x 248 % 8 == 0);
  U.logand_mask #8 x 7;
  assert_norm (pow2 7 == 128 /\ pow2 6 == 64);
  let high = x % 128 in
  U.logor_commutative #8 high 64;
  if high < 64 then U.logor_disjoint #8 64 high 6
  else (
    let low = high - 64 in
    U.logor_disjoint #8 64 low 6;
    U.logor_self #8 64;
    U.logor_associative #8 64 64 low)
#pop-options

let clamp_bytes (seed:Seq.lseq S8.t 32)
  : Lemma
      (S8.v (Seq.index (X.clamp seed) 0) % 8 == 0 /\
        64 <= S8.v (Seq.index (X.clamp seed) 31) /\
        S8.v (Seq.index (X.clamp seed) 31) < 128) =
  mask_bounds (S8.v (Seq.index seed 0));
  mask_bounds (S8.v (Seq.index seed 31))

#push-options "--fuel 0 --ifuel 0"
let clamp_range (seed:Seq.lseq S8.t 32)
  : Lemma (let scalar = B.le_nat (X.clamp seed) in
    0 < scalar /\ scalar < 8 * Ed.q /\ scalar % 8 == 0) =
  let clamped = X.clamp seed in
  let scalar = B.le_nat clamped in
  clamp_bytes seed;
  B.le_nat_byte clamped 0;
  assert_norm (pow2 (8*0) == 1);
  M.modulo_modulo_lemma scalar 8 32;
  assert (scalar % 8 == 0);
  B.le_nat_split clamped 31;
  B.le_nat_bound (Seq.slice clamped 0 31);
  B.le_nat_one (Seq.slice clamped 31 32);
  assert_norm (pow2 (8*31) ==
    452312848583266388373324160190187140051835877600158453279131187530910662656);
  assert_norm (128 * pow2 (8*31) < 8 * Ed.q)
#pop-options

let nonzero_residue (scalar:nat)
  : Lemma
      (requires 0 < scalar /\ scalar < 8 * Ed.q /\ scalar % 8 == 0)
      (ensures scalar % Ed.q <> 0) =
  if scalar % Ed.q = 0 then (
    let quotient = scalar / Ed.q in
    M.euclidean_division_definition scalar Ed.q;
    assert_norm (Ed.q ==
      7237005577332262213973186563042994240857116359379907606001950938285454250989);
    assert (0 < quotient /\ quotient < 8);
    M.lemma_mod_mul_distr_r quotient Ed.q 8;
    assert_norm (Ed.q % 8 == 5);
    assert ((quotient * 5) % 8 == 0))

let product_nonzero (left right:nat)
  : Lemma
      (requires left % Ed.q <> 0 /\ right % Ed.q <> 0)
      (ensures (left * right) % Ed.q <> 0) =
  Prime.prime ();
  if (left * right) % Ed.q = 0 then Euclid.euclid_prime Ed.q left right

let multiple_nonzero (scalar:nat)
  : Lemma
      (requires scalar % Ed.q <> 0)
      (ensures Mont.ucoord (SM.smul scalar Ed.g) <> 0) =
  let point = SM.smul scalar Ed.g in
  Order.base_order ();
  Group.point_at_infinity_on_curve ();
  Prime.prime ();
  SM.smul_ok scalar Ed.g;
  assert_norm (not (Ed.point_equal Ed.g Ed.point_at_infinity));
  if Mont.ucoord point = 0 then (
    Mont.tors point;
    Mont.dbl_o point;
    XC.smul_mul 2 scalar Ed.g;
    SM.smul_ok (scalar * 2) Ed.g;
    Group.point_equal_sym (SM.smul 2 point) (SM.smul (scalar * 2) Ed.g);
    Group.point_equal_trans (SM.smul (scalar * 2) Ed.g) (SM.smul 2 point) Ed.point_at_infinity;
    assert_norm (2 % Ed.q <> 0);
    product_nonzero scalar 2;
    ECDSA.smul_nonzero SM.eg Ed.q (scalar * 2) Ed.g)

let honest_exchange client server =
  let client_scalar = B.le_nat (X.clamp client) in
  let server_scalar = B.le_nat (X.clamp server) in
  clamp_range client;
  clamp_range server;
  nonzero_residue client_scalar;
  nonzero_residue server_scalar;
  product_nonzero server_scalar client_scalar;
  multiple_nonzero (server_scalar * client_scalar);
  XC.shared client server;
  let coordinate = Mont.ucoord (SM.smul (server_scalar * client_scalar) Ed.g) in
  assert_norm (X.prime < pow2 (8*32));
  B.le_nat_to_le 32 coordinate
