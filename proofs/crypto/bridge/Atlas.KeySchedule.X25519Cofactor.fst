module Atlas.KeySchedule.X25519Cofactor

friend TLS13.Crypto.Spec
friend TLS13.Crypto.X25519.Nonzero
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module G = Atlas.KeySchedule.X25519CurveGuard
module S = TLS13.Crypto.Secret
module Bytes = Hacl.Spec.Bytes
module Ed = Spec.Ed25519
module SM = Spec.Ed25519.Smul
module GP = Spec.Ed25519.Group
module E = Spec.Group.ECDSA
module Mont = Spec.Curve25519.Montgomery
module XC = Spec.Curve25519.Correctness
module Curve = Spec.Curve25519
module NZ = TLS13.Crypto.X25519.Nonzero
module Wire = Atlas.KeySchedule.X25519Wire
module M = FStar.Math.Lemmas

private let n = 5 * Ed.q - 1
let seed = S.declassify_seq (Bytes.nat_to_le 32 n)
private let scalar (sk:C.x25519_private) = Bytes.le_nat (Curve.clamp (S.classify_seq sk))
private let enc (p:Ed.ext_point) : GTot C.x25519_public = S.declassify_seq (Bytes.nat_to_le 32 (Mont.ucoord p))

private let bounds () : Lemma (0 < n /\ n < pow2 256 /\ n % 256 == 160 /\ n / pow2 248 == 80) =
  assert_norm (Ed.q == 7237005577332262213973186563042994240857116359379907606001950938285454250989);
  assert_norm (pow2 248 == 452312848583266388373324160190187140051835877600158453279131187530910662656);
  assert_norm (pow2 256 == 115792089237316195423570985008687907853269984665640564039457584007913129639936)

private let masks () : Lemma (FStar.UInt.logand #8 160 248 == 160 /\
    FStar.UInt.logor #8 (FStar.UInt.logand #8 80 127) 64 == 80) =
  FStar.BV.int2bv_logand #8 #160 #248 #(FStar.BV.int2bv #8 160) ();
  FStar.BV.int2bv_lemma_2 #8 (FStar.UInt.logand #8 160 248) 160;
  FStar.BV.int2bv_logand #8 #80 #127 #(FStar.BV.int2bv #8 80) ();
  FStar.BV.int2bv_lemma_2 #8 (FStar.UInt.logand #8 80 127) 80;
  FStar.BV.int2bv_logor #8 #80 #64 #(FStar.BV.int2bv #8 80) ();
  FStar.BV.int2bv_lemma_2 #8 (FStar.UInt.logor #8 80 64) 80

private let seed_law () : Lemma (scalar seed == n) =
  S.classify_declassify (Bytes.nat_to_le 32 n);
  let k = Bytes.nat_to_le 32 n in
  bounds (); masks ();
  Bytes.le_nat_to_le 32 n;
  assert (Bytes.le_nat k == n);
  Bytes.le_nat_byte k 0; Bytes.le_nat_byte k 31;
  assert (Hacl.Secret.UInt8.v (FStar.Seq.index k 0) == (n / pow2 0) % 256);
  assert_norm ((n / pow2 0) % 256 == 160 /\ (n / pow2 248) % 256 == 80);
  assert (Hacl.Secret.UInt8.v (FStar.Seq.index k 31) == (n / pow2 248) % 256);
  let one (i:nat{i < 32}) : Lemma (FStar.Seq.index (Curve.clamp k) i == FStar.Seq.index k i) =
    if i = 0 || i = 31 then (
      let b = FStar.Seq.index k i in
      if i = 0 then Hacl.Secret.UInt8.v_extensional (Curve.clamp_byte 0 b) b
      else (assert (i == 31); assert (Hacl.Secret.UInt8.v b == 80);
        Hacl.Secret.UInt8.v_extensional (Curve.clamp_byte 31 b) b)) in
  FStar.Classical.forall_intro one;
  FStar.Seq.lemma_eq_intro (Curve.clamp k) k

private let on_wire (f:X.functions{X.realizes f}) (sk:C.x25519_private) (wire:C.x25519_public)
  (p:Ed.ext_point{GP.on_curve p /\ G.represents wire p})
  : Lemma (let v = SM.smul (scalar sk) p in
    f.shared sk wire == (if Mont.ucoord v = 0 then None else Some (enc v))) =
  let pk = Bytes.nat_to_le 32 (Mont.ucoord p) in
  S.classify_declassify pk; Wire.shared sk wire;
  XC.scalarmult_point (S.classify_seq sk) p;
  assert_norm (Curve.prime < pow2 256);
  Bytes.le_nat_to_le 32 (Mont.ucoord (SM.smul (scalar sk) p))

private let represented (p:Ed.ext_point) : Lemma (G.represents (enc p) p) =
  Wire.encoded (Mont.ucoord p)

private let fixed (p:Ed.ext_point{E.has_order SM.eg Ed.q p})
  : Lemma (Mont.ucoord (SM.smul n (SM.smul n p)) == Mont.ucoord p) =
  E.smul_mul SM.eg n n p;
  SM.smul_ok n p; SM.smul_ok n (SM.smul n p); SM.smul_ok (n*n) p;
  E.smul_mod SM.eg Ed.q (n*n) p;
  assert_norm ((n*n) % Ed.q == 1);
  Spec.Group.Smul.smul_one SM.eg p;
  SM.smul_ok 1 p;
  XC.ucoord_congr (SM.smul n (SM.smul n p)) (SM.smul (n*n) p);
  XC.ucoord_congr (SM.smul (n*n) p) (SM.smul 1 p);
  XC.ucoord_congr (SM.smul 1 p) p

private let swap (k m:nat) (p:Ed.ext_point{GP.on_curve p}) : Lemma
  (Mont.ucoord (SM.smul k (SM.smul m p)) == Mont.ucoord (SM.smul m (SM.smul k p))) =
  E.smul_swap SM.eg k m p; XC.ucoord_congr (SM.smul k (SM.smul m p)) (SM.smul m (SM.smul k p))

private let order (k:nat{k % 8 == 0}) (p:Ed.ext_point{GP.on_curve p /\ E.has_order SM.eg Ed.q (SM.smul 8 p)})
  : Lemma (E.has_order SM.eg Ed.q (SM.smul k p)) =
  let t = k / 8 in let base = SM.smul 8 p in let v = SM.smul t base in
  M.euclidean_division_definition k 8;
  SM.smul_ok k p; SM.smul_ok t base;
  XC.smul_mul t 8 p;
  SM.smul_congr Ed.q v (SM.smul k p);
  E.smul_swap SM.eg Ed.q t base;
  GP.point_at_infinity_on_curve ();
  SM.smul_ok Ed.q base; SM.smul_congr t (SM.smul Ed.q base) Ed.point_at_infinity;
  Spec.Ed25519.Order.smul_of_zero SM.eg t;
  SM.smul_ok Ed.q v; SM.smul_ok Ed.q (SM.smul k p);
  SM.smul_ok t (SM.smul Ed.q base); SM.smul_ok t Ed.point_at_infinity;
  GP.point_equal_sym (SM.smul Ed.q v) (SM.smul Ed.q (SM.smul k p));
  GP.point_equal_trans (SM.smul Ed.q (SM.smul k p)) (SM.smul Ed.q v) (SM.smul t (SM.smul Ed.q base));
  GP.point_equal_trans (SM.smul Ed.q (SM.smul k p)) (SM.smul t (SM.smul Ed.q base)) (SM.smul t Ed.point_at_infinity);
  GP.point_equal_trans (SM.smul Ed.q (SM.smul k p)) (SM.smul t Ed.point_at_infinity) Ed.point_at_infinity

private let apply_twice (f:X.functions{X.realizes f}) (wire:C.x25519_public)
  (p:Ed.ext_point{GP.on_curve p /\ G.represents wire p}) : Lemma
  (let a = SM.smul n p in let b = SM.smul n a in
   address f wire == (if Mont.ucoord a = 0 || Mont.ucoord b = 0 then None else Some (enc b))) =
  seed_law (); on_wire f seed wire p;
  let a = SM.smul n p in SM.smul_ok n p; represented a; on_wire f seed (enc a) a

let generated f sk =
  let k = S.classify_seq sk in let p = SM.smul (scalar sk) Ed.g in
  Spec.Ed25519.Order.base_order ();
  XC.public_key k; SM.smul_ok (scalar sk) Ed.g; represented p;
  X.accepts f seed sk; apply_twice f (f.public sk) p;
  E.smul_swap SM.eg Ed.q (scalar sk) Ed.g;
  GP.point_at_infinity_on_curve (); SM.smul_ok Ed.q Ed.g;
  SM.smul_congr (scalar sk) (SM.smul Ed.q Ed.g) Ed.point_at_infinity;
  Spec.Ed25519.Order.smul_of_zero SM.eg (scalar sk);
  SM.smul_ok Ed.q p; SM.smul_ok (scalar sk) (SM.smul Ed.q Ed.g); SM.smul_ok (scalar sk) Ed.point_at_infinity;
  GP.point_equal_trans (SM.smul Ed.q p) (SM.smul (scalar sk) (SM.smul Ed.q Ed.g)) (SM.smul (scalar sk) Ed.point_at_infinity);
  GP.point_equal_trans (SM.smul Ed.q p) (SM.smul (scalar sk) Ed.point_at_infinity) Ed.point_at_infinity;
  fixed p; seed_law (); on_wire f seed (f.public sk) p;
  NZ.clamp_range k; NZ.nonzero_residue (scalar sk); NZ.multiple_nonzero (scalar sk)

let preserves f sk wire =
  eliminate exists p. G.represents wire p /\ GP.on_curve p /\
    Ed.point_equal (SM.smul Ed.q (SM.smul 8 p)) Ed.point_at_infinity with (
    let k = scalar sk in let a = SM.smul n p in let b = SM.smul n a in let v = SM.smul k p in
    SM.smul_ok 8 p; SM.smul_ok n p; SM.smul_ok n a; SM.smul_ok k p;
    NZ.clamp_range (S.classify_seq sk); order k p; fixed v;
    E.smul_swap SM.eg k n p;
    SM.smul_congr n (SM.smul k a) (SM.smul n v);
    SM.smul_ok k a; SM.smul_ok n v; SM.smul_ok n (SM.smul k a); SM.smul_ok n (SM.smul n v);
    XC.ucoord_congr (SM.smul n (SM.smul k a)) (SM.smul n (SM.smul n v));
    swap k n a; represented b; on_wire f sk (enc b) b;
    seed_law (); on_wire f sk wire p; on_wire f seed wire p;
    apply_twice f wire p; G.check f seed wire; G.check f sk wire;
    if Mont.ucoord a <> 0 then (
      assert_norm (n % 8 == 0); order n p; fixed a;
      represented a; on_wire f seed (enc a) a;
      if Mont.ucoord b = 0 then (
        assert_norm (n % 2 == 0); Mont.tors b; Mont.smul_tors_ucoord n b; false_elim ())))

let aliases f x y p r =
  let t = n / 8 in
  assert_norm (n % 8 == 0); M.euclidean_division_definition n 8;
  let p8 = SM.smul 8 p in let r8 = SM.smul 8 r in
  SM.smul_ok 8 p; SM.smul_ok 8 r;
  SM.smul_congr t p8 r8;
  XC.smul_mul t 8 p; XC.smul_mul t 8 r;
  SM.smul_ok t p8; SM.smul_ok t r8; SM.smul_ok n p; SM.smul_ok n r;
  XC.ucoord_congr (SM.smul t p8) (SM.smul n p);
  XC.ucoord_congr (SM.smul t r8) (SM.smul n r);
  XC.ucoord_congr (SM.smul t p8) (SM.smul t r8);
  seed_law (); on_wire f seed x p; on_wire f seed y r

private let image (f:X.functions{X.realizes f}) (wire:C.x25519_public{G.classified wire}) (u:C.x25519_public)
  : Lemma (requires address f wire == Some u)
    (ensures exists p. E.has_order SM.eg Ed.q p /\ u == enc p) =
  eliminate exists p. G.represents wire p /\ GP.on_curve p /\
    Ed.point_equal (SM.smul Ed.q (SM.smul 8 p)) Ed.point_at_infinity with (
    let a = SM.smul n p in let b = SM.smul n a in
    SM.smul_ok 8 p; assert_norm (n % 8 == 0); order n p;
    E.smul_swap SM.eg Ed.q n a; SM.smul_ok n a; SM.smul_ok Ed.q a;
    GP.point_at_infinity_on_curve (); SM.smul_congr n (SM.smul Ed.q a) Ed.point_at_infinity;
    Spec.Ed25519.Order.smul_of_zero SM.eg n;
    SM.smul_ok Ed.q b; SM.smul_ok n (SM.smul Ed.q a); SM.smul_ok n Ed.point_at_infinity;
    GP.point_equal_trans (SM.smul Ed.q b) (SM.smul n (SM.smul Ed.q a)) (SM.smul n Ed.point_at_infinity);
    GP.point_equal_trans (SM.smul Ed.q b) (SM.smul n Ed.point_at_infinity) Ed.point_at_infinity;
    apply_twice f wire p;
    introduce exists v. E.has_order SM.eg Ed.q v /\ u == enc v with b and ())

private let even (q:pos{q % 2 == 1}) (u:nat{u < q}) :
  Tot (v:nat{v < 2*q /\ v % 2 == 0 /\ v % q == u}) =
  M.small_mod u q;
  if u % 2 = 0 then u else (
    M.modulo_range_lemma u 2; assert (u % 2 == 1);
    M.euclidean_division_definition u 2; M.euclidean_division_definition q 2;
    let half = u/2 + q/2 + 1 in
    assert (u+q == half*2); M.lemma_mod_plus 0 half 2; M.lemma_mod_plus u 1 q; u+q)

private let inverse (k:nat{k % Ed.q <> 0}) :
  Tot (j:nat{j < pow2 256 /\ j % 2 == 0 /\ (j*k) % Ed.q == 1}) =
  TLS13.Crypto.X25519.Order.prime ();
  let a = E.inv_mod Ed.q k in let u = a % Ed.q in
  M.lemma_mod_mul_distr_l a k Ed.q;
  assert_norm (Ed.q % 2 == 1 /\ 2*Ed.q < pow2 256);
  M.modulo_range_lemma a Ed.q;
  let j = even Ed.q u in M.lemma_mod_mul_distr_l j k Ed.q; j

private let recover (k j:nat{j < pow2 256 /\ j % 2 == 0 /\ (j*k) % Ed.q == 1})
  (p:Ed.ext_point{E.has_order SM.eg Ed.q p}) : Lemma
  (let u = Mont.ucoord (SM.smul k p) in
   let ((x,z),_) = Curve.montgomery_ladder u (Bytes.nat_to_le 32 j) in
   Curve.fmul x (Curve.finv z) == Mont.ucoord p) =
  SM.smul_ok k p; Bytes.le_nat_to_le 32 j;
  Mont.ladder_smul (Bytes.nat_to_le 32 j) (SM.smul k p);
  E.smul_mul SM.eg j k p;
  M.lemma_mult_le_left j 0 k;
  SM.smul_ok j (SM.smul k p); SM.smul_ok (j*k) p;
  E.smul_mod SM.eg Ed.q (j*k) p; Spec.Group.Smul.smul_one SM.eg p;
  SM.smul_ok 1 p;
  XC.ucoord_congr (SM.smul j (SM.smul k p)) (SM.smul (j*k) p);
  XC.ucoord_congr (SM.smul (j*k) p) (SM.smul 1 p); XC.ucoord_congr (SM.smul 1 p) p

private let coordinate (p r:Ed.ext_point) : Lemma (requires enc p == enc r) (ensures Mont.ucoord p == Mont.ucoord r) =
  let a = Bytes.nat_to_le 32 (Mont.ucoord p) in let b = Bytes.nat_to_le 32 (Mont.ucoord r) in
  S.classify_declassify a; S.classify_declassify b;
  assert_norm (Curve.prime < pow2 256);
  Bytes.le_nat_to_le 32 (Mont.ucoord p); Bytes.le_nat_to_le 32 (Mont.ucoord r)

let exact f sk x y =
  preserves f sk x; preserves f sk y;
  match address f x,address f y with
  | Some u,Some v -> if f.shared sk x == f.shared sk y then (
    image f x u; image f y v;
    eliminate exists p. E.has_order SM.eg Ed.q p /\ u == enc p with (
      eliminate exists r. E.has_order SM.eg Ed.q r /\ v == enc r with (
        represented p; represented r; on_wire f sk u p; on_wire f sk v r;
        let k = scalar sk in
        coordinate (SM.smul k p) (SM.smul k r);
        NZ.clamp_range (S.classify_seq sk); NZ.nonzero_residue k;
        let j = inverse k in recover k j p; recover k j r; assert (u == v))))
  | _,_ -> ()

private let multiply_public (f:X.functions{X.realizes f}) (sk:C.x25519_private)
  (wire:C.x25519_public) (m:nat{G.represents wire (SM.smul m Ed.g)})
  (j:nat{j < pow2 256 /\ j % 2 == 0 /\ j % Ed.q == m % Ed.q}) : Lemma
  (let p = SM.smul (scalar sk) Ed.g in
   f.shared sk wire == (if Mont.ucoord (SM.smul j p) = 0 then None else Some (enc (SM.smul j p)))) =
  Spec.Ed25519.Order.base_order ();
  let k = scalar sk in let p = SM.smul k Ed.g in
  SM.smul_ok k Ed.g; SM.smul_ok m Ed.g; SM.smul_ok j Ed.g;
  Spec.Ed25519.Order.smul_mod_q m; Spec.Ed25519.Order.smul_mod_q j;
  SM.smul_ok (m % Ed.q) Ed.g;
  XC.ucoord_congr (SM.smul m Ed.g) (SM.smul (m % Ed.q) Ed.g);
  XC.ucoord_congr (SM.smul j Ed.g) (SM.smul (j % Ed.q) Ed.g);
  on_wire f sk wire (SM.smul j Ed.g);
  swap k j Ed.g

let overwrite f original replacement wire =
  eliminate exists (m:nat). G.represents wire (SM.smul m Ed.g) with (
    let a = SM.smul (scalar original) Ed.g in let b = SM.smul (scalar replacement) Ed.g in
    XC.public_key (S.classify_seq original); XC.public_key (S.classify_seq replacement);
    coordinate a b;
    assert_norm (Ed.q % 2 == 1 /\ 2*Ed.q < pow2 256);
    let j = even Ed.q (m % Ed.q) in
    GP.g_on_curve (); SM.smul_ok (scalar original) Ed.g; SM.smul_ok (scalar replacement) Ed.g;
    Bytes.le_nat_to_le 32 j;
    Mont.ladder_smul (Bytes.nat_to_le 32 j) a; Mont.ladder_smul (Bytes.nat_to_le 32 j) b;
    multiply_public f original wire m j; multiply_public f replacement wire m j)
