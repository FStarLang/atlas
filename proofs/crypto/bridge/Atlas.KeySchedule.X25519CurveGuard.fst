module Atlas.KeySchedule.X25519CurveGuard

friend TLS13.Crypto.Spec
friend TLS13.Crypto.X25519.Nonzero
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module S = TLS13.Crypto.Secret
module NZ = TLS13.Crypto.X25519.Nonzero
module X = Spec.Curve25519
module XC = Spec.Curve25519.Correctness
module Ed = Spec.Ed25519
module SM = Spec.Ed25519.Smul
module Mont = Spec.Curve25519.Montgomery
module G = Spec.Ed25519.Group
module ECDSA = Spec.Group.ECDSA
module Bytes = Hacl.Spec.Bytes
module Wire = Atlas.KeySchedule.X25519Wire

private let not_zero (p:Ed.ext_point) (t:pos{t < Ed.q}) : Lemma
  (requires G.on_curve p /\ Ed.point_equal (SM.smul Ed.q p) Ed.point_at_infinity /\
    not (Ed.point_equal p Ed.point_at_infinity))
  (ensures Mont.ucoord (SM.smul t p) <> 0) =
  let v = SM.smul t p in
  SM.smul_ok t p;
  if Mont.ucoord v = 0 then (
    Mont.tors v; Mont.dbl_o v;
    XC.smul_mul 2 t p;
    SM.smul_ok (t*2) p;
    G.point_at_infinity_on_curve ();
    G.point_equal_sym (SM.smul 2 v) (SM.smul (t*2) p);
    G.point_equal_trans (SM.smul (t*2) p) (SM.smul 2 v) Ed.point_at_infinity;
    FStar.Math.Lemmas.small_mod t Ed.q;
    assert_norm (2 % Ed.q <> 0);
    NZ.product_nonzero t 2;
    TLS13.Crypto.X25519.Order.prime ();
    ECDSA.smul_nonzero SM.eg Ed.q (t*2) p)

private let on_point (sk:C.x25519_private) (wire:C.x25519_public) (p:Ed.ext_point)
  : Lemma (requires represents wire p /\ G.on_curve p /\
      Ed.point_equal (SM.smul Ed.q (SM.smul 8 p)) Ed.point_at_infinity)
    (ensures (Some? (C.x25519_shared sk wire) <==> not (Ed.point_equal (SM.smul 8 p) Ed.point_at_infinity))) =
  let k = S.classify_seq sk in let scalar = Bytes.le_nat (X.clamp k) in
  NZ.clamp_range k;
  FStar.Math.Lemmas.euclidean_division_definition scalar 8;
  let t = scalar / 8 in let base = SM.smul 8 p in let v = SM.smul t base in
  SM.smul_ok 8 p; SM.smul_ok t base; SM.smul_ok scalar p;
  XC.smul_mul t 8 p;
  XC.ucoord_congr v (SM.smul scalar p);
  G.point_at_infinity_on_curve ();
  (if Ed.point_equal base Ed.point_at_infinity then (
    SM.smul_congr t base Ed.point_at_infinity;
    Spec.Ed25519.Order.smul_of_zero SM.eg t;
    SM.smul_ok t Ed.point_at_infinity;
    G.point_equal_trans v (SM.smul t Ed.point_at_infinity) Ed.point_at_infinity;
    XC.ucoord_congr v Ed.point_at_infinity;
    Mont.ucoord_o ())
  else not_zero base t);
  let pk = Bytes.nat_to_le 32 (Mont.ucoord p) in
  S.classify_declassify pk;
  XC.scalarmult_point k p;
  assert_norm (X.prime < pow2 (8 * 32));
  Bytes.le_nat_to_le 32 (Mont.ucoord (SM.smul scalar p));
  Wire.shared sk wire;
  assert (Some? (C.x25519_shared sk (Wire.canonical wire)) == snd (X.ecdh k pk))

let check f sk wire =
  eliminate exists p. represents wire p /\ G.on_curve p /\
    Ed.point_equal (SM.smul Ed.q (SM.smul 8 p)) Ed.point_at_infinity
  with (on_point sk wire p; on_point (B.zeros 32) wire p)

let wrong_width sk wire = C.x25519_shared_eq sk wire

private let order_multiple (n:nat) : Lemma (Ed.point_equal (SM.smul (Ed.q*n) Ed.g) Ed.point_at_infinity) =
  Spec.Ed25519.Order.base_order ();
  G.point_at_infinity_on_curve ();
  let qg = SM.smul Ed.q Ed.g in let o = Ed.point_at_infinity in
  SM.smul_ok Ed.q Ed.g; SM.smul_congr n qg o;
  SM.smul_ok n qg; SM.smul_ok n o; SM.smul_ok (Ed.q*n) Ed.g;
  XC.smul_mul n Ed.q Ed.g;
  G.point_equal_sym (SM.smul n qg) (SM.smul (Ed.q*n) Ed.g);
  Spec.Ed25519.Order.smul_of_zero SM.eg n;
  G.point_equal_trans (SM.smul n qg) (SM.smul n o) o;
  G.point_equal_trans (SM.smul (Ed.q*n) Ed.g) (SM.smul n qg) o

let generated_class sk wire =
  let k = S.classify_seq sk in let scalar = Bytes.le_nat (X.clamp k) in
  let p = SM.smul scalar Ed.g in let base = SM.smul 8 p in
  Spec.Ed25519.Order.base_order (); G.point_at_infinity_on_curve ();
  XC.public_key k; SM.smul_ok scalar Ed.g; SM.smul_ok 8 p;
  XC.smul_mul 8 scalar Ed.g;
  SM.smul_ok (scalar*8) Ed.g;
  SM.smul_congr Ed.q base (SM.smul (scalar*8) Ed.g);
  XC.smul_mul Ed.q (scalar*8) Ed.g;
  let n:nat = scalar*8 in
  FStar.Math.Lemmas.lemma_mul_nat_pos_is_nat n Ed.q;
  XC.mul_comm n Ed.q;
  SM.smul_ok Ed.q base; SM.smul_ok Ed.q (SM.smul n Ed.g);
  SM.smul_ok (n*Ed.q) Ed.g;
  order_multiple n;
  G.point_equal_trans (SM.smul Ed.q base) (SM.smul Ed.q (SM.smul n Ed.g)) (SM.smul (n*Ed.q) Ed.g);
  G.point_equal_trans (SM.smul Ed.q base) (SM.smul (n*Ed.q) Ed.g) Ed.point_at_infinity;
  introduce exists v. represents wire v /\ G.on_curve v /\
    Ed.point_equal (SM.smul Ed.q (SM.smul 8 v)) Ed.point_at_infinity with p and ()

let torsion_class wire p =
  let base = SM.smul 8 p in SM.smul_ok 8 p; G.point_at_infinity_on_curve ();
  SM.smul_congr Ed.q base Ed.point_at_infinity;
  Spec.Ed25519.Order.smul_of_zero SM.eg Ed.q;
  SM.smul_ok Ed.q base; SM.smul_ok Ed.q Ed.point_at_infinity;
  G.point_equal_trans (SM.smul Ed.q base) (SM.smul Ed.q Ed.point_at_infinity) Ed.point_at_infinity;
  introduce exists v. represents wire v /\ G.on_curve v /\
    Ed.point_equal (SM.smul Ed.q (SM.smul 8 v)) Ed.point_at_infinity with p and ();
  FStar.Classical.forall_intro (fun (sk:C.x25519_private) -> on_point sk wire p)

let blind_check f sk wire =
  let z : C.x25519_private = B.zeros 32 in
  assert (Some? (C.x25519_shared z wire) == Some? (C.x25519_shared sk wire))
