module Atlas.KeySchedule.X25519Preimage

friend TLS13.Crypto.Spec
friend TLS13.Crypto.X25519.Nonzero

open FStar.Real
module D = SSProve.Distribution
module X = Atlas.KeySchedule.X25519
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module E = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec

module L = FStar.List.Tot
module W = SSProve.Word
module DH = Atlas.KeySchedule.DH
module S = TLS13.Crypto.Secret
module U8 = FStar.UInt8
module S8 = Hacl.Secret.UInt8
module U = FStar.UInt
module BV = FStar.BV
module Bytes = Hacl.Spec.Bytes
module Cv = Spec.Curve25519
module Ed = Spec.Ed25519
module SM = Spec.Ed25519.Smul
module GP = Spec.Ed25519.Group
module G = Spec.Group.Smul
module EC = Spec.Group.ECDSA
module Order = Spec.Ed25519.Order
module CP = Spec.Ed25519.Compress
module Mont = Spec.Curve25519.Montgomery
module XC = Spec.Curve25519.Correctness
module NZ = TLS13.Crypto.X25519.Nonzero
module Prime = TLS13.Crypto.X25519.Order
module M = FStar.Math.Lemmas
module Euclid = FStar.Math.Euclid

#set-options "--fuel 0 --ifuel 0"

(** {2 Field facts} *)

let cross (a b c e:Cv.elem) : Lemma
  (requires b <> 0 /\ e <> 0 /\ Cv.fmul a (Cv.finv b) == Cv.fmul c (Cv.finv e))
  (ensures Cv.fmul a e == Cv.fmul c b) =
  let u = Cv.fmul a (Cv.finv b) in
  CP.div_mul a b; CP.div_mul c e;
  Cv.fmul_assoc u b e; Cv.fmul_assoc u e b; Cv.fmul_comm b e

let ul (v w:Cv.elem) : CP.ex =
  CP.Sub (CP.Mul (CP.Add CP.One (CP.V v)) (CP.Sub CP.One (CP.V w)))
         (CP.Mul (CP.Add CP.One (CP.V w)) (CP.Sub CP.One (CP.V v)))
let ur (v w:Cv.elem) : CP.ex = CP.Mul (CP.Add CP.One CP.One) (CP.Sub (CP.V v) (CP.V w))

let uenc_ring (v w:Cv.elem) : Lemma
  (Cv.fsub (Cv.fmul (Cv.fadd Cv.one v) (Cv.fsub Cv.one w)) (Cv.fmul (Cv.fadd Cv.one w) (Cv.fsub Cv.one v)) ==
   Cv.fmul (Cv.fadd Cv.one Cv.one) (Cv.fsub v w)) =
  assert (CP.ie (ul v w) == CP.ie (ur v w)) by (CP.int_tac [`%ul; `%ur]);
  CP.eq_by_int (ul v w) (ur v w);
  assert (CP.fe (ul v w) == Cv.fsub (Cv.fmul (Cv.fadd Cv.one v) (Cv.fsub Cv.one w))
    (Cv.fmul (Cv.fadd Cv.one w) (Cv.fsub Cv.one v))) by (CP.fe_tac [`%ul]);
  assert (CP.fe (ur v w) == Cv.fmul (Cv.fadd Cv.one Cv.one) (Cv.fsub v w)) by (CP.fe_tac [`%ur])

let uenc_inj (v w:Cv.elem) : Lemma
  (requires Cv.fsub Cv.one v <> 0 /\ Cv.fsub Cv.one w <> 0 /\ Mont.uenc v == Mont.uenc w)
  (ensures v == w) =
  cross (Cv.fadd Cv.one v) (Cv.fsub Cv.one v) (Cv.fadd Cv.one w) (Cv.fsub Cv.one w);
  uenc_ring v w;
  CP.fsub_self (Cv.fmul (Cv.fadd Cv.one v) (Cv.fsub Cv.one w));
  assert_norm (Cv.fadd Cv.one Cv.one <> 0);
  Mont.no_zero_div (Cv.fadd Cv.one Cv.one) (Cv.fsub v w);
  CP.fsub_zero v w

let nl (a b:Cv.elem) : CP.ex = CP.Mul (CP.Sub (CP.V 0) (CP.V a)) (CP.V b)
let nr (a b:Cv.elem) : CP.ex = CP.Sub (CP.V 0) (CP.Mul (CP.V a) (CP.V b))

let neg_x (a b:Cv.elem) : Lemma (Cv.fmul (Cv.fsub 0 a) b == Cv.fsub 0 (Cv.fmul a b)) =
  assert (CP.ie (nl a b) == CP.ie (nr a b)) by (CP.int_tac [`%nl; `%nr]);
  CP.eq_by_int (nl a b) (nr a b);
  assert (CP.fe (nl a b) == Cv.fmul (Cv.fsub 0 a) b) by (CP.fe_tac [`%nl]);
  assert (CP.fe (nr a b) == Cv.fsub 0 (Cv.fmul a b)) by (CP.fe_tac [`%nr])

let sq_aff (x1 x2 y:Cv.elem) : Lemma
  (requires CP.aff x1 y /\ CP.aff x2 y) (ensures Cv.fmul x1 x1 == Cv.fmul x2 x2) =
  let y2 = Cv.fmul y y in
  let v = Cv.fadd (Cv.fmul Ed.d y2) Cv.one in
  CP.den_eq x1 y Ed.d; CP.den_eq x2 y Ed.d;
  CP.fsub_self (Cv.fsub y2 (Cv.fmul x1 x1));
  CP.fsub_self (Cv.fsub y2 (Cv.fmul x2 x2));
  Mont.fadd_sub_zero (Cv.fsub y2 Cv.one);
  assert (Cv.fmul (Cv.fmul x1 x1) v == Cv.fsub y2 Cv.one);
  assert (Cv.fmul (Cv.fmul x2 x2) v == Cv.fsub y2 Cv.one);
  if v = 0 then begin
    Mont.fmul_zero (Cv.fmul x1 x1);
    CP.fsub_zero y2 Cv.one;
    Cv.fmul_one Ed.d;
    assert_norm (Cv.fadd Ed.d Cv.one <> 0)
  end else begin
    Cv.fmul_comm (Cv.fmul x1 x1) v; Cv.fmul_comm (Cv.fmul x2 x2) v;
    Cv.fmul_comm v (Cv.fmul x1 x1); Cv.fmul_comm v (Cv.fmul x2 x2);
    CP.cancel (Cv.fmul x1 x1) (Cv.fmul x2 x2) v
  end

(** {2 Equal Montgomery coordinates: equal points up to sign} *)

#push-options "--ifuel 1"
let compress_same (p r:Ed.ext_point) : Lemma
  (requires GP.on_curve p /\ GP.on_curve r /\ Ed.point_compress p == Ed.point_compress r)
  (ensures Ed.point_equal p r) =
  CP.decompress_compress p; CP.decompress_compress r;
  match Ed.point_decompress (Ed.point_compress p) with
  | Some p' -> GP.point_equal_sym p' p; GP.point_equal_trans p p' r

let same_y (p r:Ed.ext_point) : Lemma
  (requires GP.on_curve p /\ GP.on_curve r /\ Mont.yv p == Mont.yv r)
  (ensures Ed.point_equal p r \/ Ed.point_equal p (Ed.point_negate r)) =
  let (x1,y1,z1,_) = p in let (x2,y2,z2,_) = r in
  let a1 = Cv.fmul x1 (Cv.finv z1) in let a2 = Cv.fmul x2 (Cv.finv z2) in
  CP.affine_eq p; CP.affine_eq r;
  sq_aff a1 a2 (Mont.yv p);
  CP.sq_eq a1 a2;
  if a1 = a2 then begin
    assert (Ed.point_compress p == Ed.point_compress r);
    compress_same p r
  end else begin
    let n = Ed.point_negate r in
    GP.point_negate_on_curve r;
    neg_x x2 (Cv.finv z2);
    assert (Ed.point_compress p == Ed.point_compress n);
    compress_same p n
  end
#pop-options

let ucoord_pm (p r:Ed.ext_point) : Lemma
  (requires GP.on_curve p /\ GP.on_curve r /\ Mont.ucoord p == Mont.ucoord r /\ Mont.ucoord p <> 0)
  (ensures Ed.point_equal p r \/ Ed.point_equal p (Ed.point_negate r)) =
  Mont.ucoord_def p; Mont.ucoord_def r;
  Mont.uenc_nz (Mont.yv p); Mont.uenc_nz (Mont.yv r);
  uenc_inj (Mont.yv p) (Mont.yv r);
  same_y p r

(** {2 Scalars of the base point} *)

let zero_sum (a c:nat) : Lemma
  (requires Ed.point_equal (Ed.point_add (SM.smul a Ed.g) (SM.smul c Ed.g)) Ed.point_at_infinity)
  (ensures (a + c) % Ed.q == 0) =
  Order.base_order (); Prime.prime (); GP.point_at_infinity_on_curve ();
  SM.smul_ok a Ed.g; SM.smul_ok c Ed.g; SM.smul_ok (a + c) Ed.g;
  G.smul_add SM.eg a c Ed.g;
  GP.point_add_on_curve (SM.smul a Ed.g) (SM.smul c Ed.g);
  GP.point_equal_trans (SM.smul (a + c) Ed.g) (Ed.point_add (SM.smul a Ed.g) (SM.smul c Ed.g))
    Ed.point_at_infinity;
  assert_norm (not (Ed.point_equal Ed.g Ed.point_at_infinity));
  if (a + c) % Ed.q <> 0 then EC.smul_nonzero SM.eg Ed.q (a + c) Ed.g

let neg_case (a b:nat) : Lemma
  (requires Ed.point_equal (SM.smul a Ed.g) (Ed.point_negate (SM.smul b Ed.g)))
  (ensures (a + b) % Ed.q == 0) =
  let p = SM.smul a Ed.g in let r = SM.smul b Ed.g in
  Order.base_order (); GP.point_at_infinity_on_curve ();
  SM.smul_ok a Ed.g; SM.smul_ok b Ed.g; GP.point_negate_on_curve r;
  GP.point_equal_refl r;
  GP.point_add_congr p (Ed.point_negate r) r r;
  GP.point_add_negate r;
  GP.point_add_on_curve p r; GP.point_add_on_curve (Ed.point_negate r) r;
  GP.point_equal_trans (Ed.point_add p r) (Ed.point_add (Ed.point_negate r) r) Ed.point_at_infinity;
  zero_sum a b

let residue (a b:nat) : Lemma (requires b < Ed.q /\ (a + (Ed.q - b)) % Ed.q == 0) (ensures a % Ed.q == b) =
  M.lemma_mod_plus (a - b) 1 Ed.q;
  M.euclidean_division_definition (a - b) Ed.q;
  M.lemma_mod_plus b ((a - b) / Ed.q) Ed.q;
  M.small_mod b Ed.q

let pos_case (a b:nat) : Lemma
  (requires Ed.point_equal (SM.smul a Ed.g) (SM.smul b Ed.g))
  (ensures a % Ed.q == b % Ed.q) =
  let b' = b % Ed.q in
  let p = SM.smul a Ed.g in let r = SM.smul b Ed.g in let r' = SM.smul b' Ed.g in
  let x = Ed.point_negate r in
  Order.base_order (); GP.point_at_infinity_on_curve ();
  SM.smul_ok a Ed.g; SM.smul_ok b Ed.g; SM.smul_ok b' Ed.g; SM.smul_ok (Ed.q - b') Ed.g;
  GP.point_negate_on_curve r;
  Order.smul_mod_q b; GP.point_equal_sym r r';
  GP.point_equal_refl x;
  GP.point_add_congr x x r' r;
  GP.point_add_negate r;
  GP.point_add_on_curve x r'; GP.point_add_on_curve x r;
  GP.point_equal_trans (Ed.point_add x r') (Ed.point_add x r) Ed.point_at_infinity;
  EC.smul_neg SM.eg Ed.q b' Ed.g x;
  let s = SM.smul (Ed.q - b') Ed.g in
  GP.point_add_congr p r s x;
  GP.point_add_comm_law r x;
  GP.point_add_on_curve p s; GP.point_add_on_curve r x;
  GP.point_equal_trans (Ed.point_add p s) (Ed.point_add r x) (Ed.point_add x r);
  GP.point_equal_trans (Ed.point_add p s) (Ed.point_add x r) Ed.point_at_infinity;
  zero_sum a (Ed.q - b');
  residue a b'

(** {2 Clamped scalars of one public key} *)

let sc (sk:C.x25519_private) : GTot nat = Bytes.le_nat (Cv.clamp (S.classify_seq sk))

let public_law (f:X.functions{X.realizes f}) (sk:C.x25519_private) : Lemma
  (f.public sk == S.declassify_seq (Bytes.nat_to_le 32 (Mont.ucoord (SM.smul (sc sk) Ed.g)))) =
  XC.public_key (S.classify_seq sk)

let coordinate (u v:Cv.elem) : Lemma
  (requires S.declassify_seq (Bytes.nat_to_le 32 u) == S.declassify_seq (Bytes.nat_to_le 32 v))
  (ensures u == v) =
  S.classify_declassify (Bytes.nat_to_le 32 u); S.classify_declassify (Bytes.nat_to_le 32 v);
  assert_norm (Cv.prime < pow2 256);
  Bytes.le_nat_to_le 32 u; Bytes.le_nat_to_le 32 v

let fiber_res (f:X.functions{X.realizes f}) (a b:C.x25519_private) : Lemma
  (requires f.public a == f.public b)
  (ensures sc a % Ed.q == sc b % Ed.q \/ (sc a + sc b) % Ed.q == 0) =
  let pa = SM.smul (sc a) Ed.g in let pb = SM.smul (sc b) Ed.g in
  public_law f a; public_law f b;
  coordinate (Mont.ucoord pa) (Mont.ucoord pb);
  NZ.clamp_range (S.classify_seq a); NZ.nonzero_residue (sc a); NZ.multiple_nonzero (sc a);
  Order.base_order (); SM.smul_ok (sc a) Ed.g; SM.smul_ok (sc b) Ed.g;
  ucoord_pm pa pb;
  if Ed.point_equal pa pb then pos_case (sc a) (sc b) else neg_case (sc a) (sc b)

let same_res (m n:nat) : Lemma
  (requires m < 8 * Ed.q /\ n < 8 * Ed.q /\ m % 8 == 0 /\ n % 8 == 0 /\ m % Ed.q == n % Ed.q)
  (ensures m == n) =
  let i = m / 8 in let j = n / 8 in
  M.euclidean_division_definition m 8; M.euclidean_division_definition n 8;
  M.euclidean_division_definition m Ed.q; M.euclidean_division_definition n Ed.q;
  M.lemma_mod_plus 0 (m / Ed.q - n / Ed.q) Ed.q;
  assert (m - n == (m / Ed.q - n / Ed.q) * Ed.q);
  assert (8 * (i - j) == m - n);
  assert ((8 * (i - j)) % Ed.q == 0);
  Prime.prime ();
  Euclid.euclid_prime Ed.q 8 (i - j);
  assert_norm (8 % Ed.q <> 0);
  if i - j >= 0 then M.small_mod (i - j) Ed.q
  else (M.lemma_mod_plus (i - j) 1 Ed.q; M.small_mod (i - j + Ed.q) Ed.q)

let unique (a b:C.x25519_private) : Lemma (requires sc a % Ed.q == sc b % Ed.q) (ensures sc a == sc b) =
  NZ.clamp_range (S.classify_seq a); NZ.clamp_range (S.classify_seq b);
  same_res (sc a) (sc b)

let covered (f:X.functions) (x:nat) (w0 w1:C.x25519_private) : prop =
  forall (v:C.x25519_private). Prior.public f v = x ==> (sc v == sc w0 \/ sc v == sc w1)

let same_public (f:X.functions) (v w:C.x25519_private) : Lemma
  (requires Prior.public f v = Prior.public f w) (ensures f.public v == f.public w) =
  DH.roundtrip (f.public v); DH.roundtrip (f.public w)

let neg_same (a b c:nat) : Lemma
  (requires (a + c) % Ed.q == 0 /\ (b + c) % Ed.q == 0) (ensures a % Ed.q == b % Ed.q) =
  M.euclidean_division_definition (a + c) Ed.q; M.euclidean_division_definition (b + c) Ed.q;
  let k = (a + c) / Ed.q - (b + c) / Ed.q in
  assert (a == b + k * Ed.q);
  M.lemma_mod_plus b k Ed.q

let two (f:X.functions{X.realizes f}) (x:nat) (w0 w1:C.x25519_private) : Lemma
  (requires Prior.public f w0 = x /\ Prior.public f w1 = x /\ sc w1 % Ed.q <> sc w0 % Ed.q)
  (ensures covered f x w0 w1) =
  same_public f w1 w0; fiber_res f w1 w0;
  let aux (v:C.x25519_private) : Lemma (Prior.public f v = x ==> (sc v == sc w0 \/ sc v == sc w1)) =
    if Prior.public f v = x then begin
      same_public f v w0; fiber_res f v w0;
      if sc v % Ed.q = sc w0 % Ed.q then unique v w0
      else (neg_same (sc v) (sc w1) (sc w0); unique v w1)
    end in
  FStar.Classical.forall_intro aux

let one (f:X.functions{X.realizes f}) (x:nat) (w0:C.x25519_private) : Lemma
  (requires Prior.public f w0 = x /\
    (forall (w1:C.x25519_private). Prior.public f w1 = x ==> sc w1 % Ed.q == sc w0 % Ed.q))
  (ensures covered f x w0 w0) =
  let aux (v:C.x25519_private) : Lemma (Prior.public f v = x ==> (sc v == sc w0 \/ sc v == sc w0)) =
    if Prior.public f v = x then unique v w0 in
  FStar.Classical.forall_intro aux

let pick (f:X.functions{X.realizes f}) (x:nat) : Lemma (exists w0 w1. covered f x w0 w1) =
  let hit (v:C.x25519_private) : prop = Prior.public f v = x in
  if FStar.IndefiniteDescription.strong_excluded_middle (exists w0. hit w0) then begin
    let w0 = FStar.IndefiniteDescription.indefinite_description_ghost C.x25519_private hit in
    let other (w1:C.x25519_private) : prop = hit w1 /\ sc w1 % Ed.q <> sc w0 % Ed.q in
    if FStar.IndefiniteDescription.strong_excluded_middle (exists w1. other w1) then begin
      let w1 = FStar.IndefiniteDescription.indefinite_description_ghost C.x25519_private other in
      two f x w0 w1
    end else one f x w0
  end else begin
    let w = Seq.create 32 0uy in
    assert (covered f x w w)
  end

(** {2 The 32 seeds of one clamped scalar} *)

let tweak (w:C.x25519_private) (lo:nat{lo < 8}) (hi:nat{hi < 4}) : C.x25519_private =
  let b0 = U8.v (Seq.index w 0) in let b31 = U8.v (Seq.index w 31) in
  Seq.upd (Seq.upd w 0 (U8.uint_to_t (b0 - b0 % 8 + lo))) 31 (U8.uint_to_t (b31 % 64 + 64 * hi))

let low_mask (x:U.uint_t 8) : Lemma (U.logand #8 x 248 == x - x % 8) =
  let bx = BV.int2bv #8 x in
  BV.int2bv_logand #8 #x #248 #(BV.bvand bx (BV.int2bv #8 248)) ();
  BV.int2bv_logand #8 #x #7 #(BV.bvand bx (BV.int2bv #8 7)) ();
  BV.int2bv_sub #8 #x #(U.logand #8 x 7) #(BV.bvsub bx (BV.bvand bx (BV.int2bv #8 7))) ();
  assert (BV.bvand bx (BV.int2bv #8 248) == BV.bvsub bx (BV.bvand bx (BV.int2bv #8 7)));
  BV.int2bv_lemma_2 #8 (U.logand #8 x 248) (U.sub_mod #8 x (U.logand #8 x 7));
  U.logand_mask #8 x 3; assert_norm (pow2 3 == 8)

let high_mask (x:U.uint_t 8) : Lemma (U.logor #8 (U.logand #8 x 127) 64 == 64 + x % 64) =
  let bx = BV.int2bv #8 x in
  BV.int2bv_logand #8 #x #127 #(BV.bvand bx (BV.int2bv #8 127)) ();
  BV.int2bv_logor #8 #(U.logand #8 x 127) #64
    #(BV.bvor (BV.bvand bx (BV.int2bv #8 127)) (BV.int2bv #8 64)) ();
  BV.int2bv_logand #8 #x #63 #(BV.bvand bx (BV.int2bv #8 63)) ();
  BV.int2bv_add #8 #(U.logand #8 x 63) #64 #(BV.bvadd (BV.bvand bx (BV.int2bv #8 63)) (BV.int2bv #8 64)) ();
  assert (BV.bvor (BV.bvand bx (BV.int2bv #8 127)) (BV.int2bv #8 64) ==
          BV.bvadd (BV.bvand bx (BV.int2bv #8 63)) (BV.int2bv #8 64));
  BV.int2bv_lemma_2 #8 (U.logor #8 (U.logand #8 x 127) 64) (U.add_mod #8 (U.logand #8 x 63) 64);
  U.logand_mask #8 x 6; assert_norm (pow2 6 == 64 /\ pow2 8 == 256);
  assert (U.logand #8 x 63 == x % 64);
  M.small_mod (x % 64 + 64) 256;
  assert (U.add_mod #8 (U.logand #8 x 63) 64 == x % 64 + 64)

let clamp_eq (s w:C.x25519_private) : Lemma (requires sc s == sc w)
  (ensures s == tweak w (U8.v (Seq.index s 0) % 8) (U8.v (Seq.index s 31) / 64)) =
  let cs = Cv.clamp (S.classify_seq s) in let cw = Cv.clamp (S.classify_seq w) in
  let t = tweak w (U8.v (Seq.index s 0) % 8) (U8.v (Seq.index s 31) / 64) in
  let one (i:nat{i < 32}) : Lemma (Seq.index s i == Seq.index t i) =
    Bytes.le_nat_byte cs i; Bytes.le_nat_byte cw i;
    assert (S8.v (Seq.index cs i) == S8.v (Seq.index cw i));
    assert (Seq.index cs i == Cv.clamp_byte i (Seq.index (S.classify_seq s) i));
    assert (Seq.index cw i == Cv.clamp_byte i (Seq.index (S.classify_seq w) i));
    let bs = U8.v (Seq.index s i) in let bw = U8.v (Seq.index w i) in
    if i = 0 then (low_mask bs; low_mask bw)
    else if i = 31 then (high_mask bs; high_mask bw; M.euclidean_division_definition bs 64)
    else ();
    U8.v_inj (Seq.index s i) (Seq.index t i) in
  FStar.Classical.forall_intro one;
  Seq.lemma_eq_intro s t

let rec row (w:C.x25519_private) (lo:nat{lo < 8}) (hi:nat{hi <= 4})
  : Tot (list C.x25519_private) (decreases hi) =
  if hi = 0 then [] else tweak w lo (hi - 1) :: row w lo (hi - 1)

let rec grid (w:C.x25519_private) (lo:nat{lo <= 8}) : Tot (list C.x25519_private) (decreases lo) =
  if lo = 0 then [] else row w (lo - 1) 4 @ grid w (lo - 1)

let cands (w0 w1:C.x25519_private) = grid w0 8 @ grid w1 8

#push-options "--fuel 1 --ifuel 1"
let rec row_length (w:C.x25519_private) (lo:nat{lo < 8}) (hi:nat{hi <= 4})
  : Lemma (ensures L.length (row w lo hi) == hi) (decreases hi) =
  if hi = 0 then () else row_length w lo (hi - 1)

let rec grid_length (w:C.x25519_private) (lo:nat{lo <= 8})
  : Lemma (ensures L.length (grid w lo) == 4 * lo) (decreases lo) =
  if lo = 0 then () else (row_length w (lo - 1) 4; grid_length w (lo - 1);
    L.append_length (row w (lo - 1) 4) (grid w (lo - 1)))

let rec row_mem (w:C.x25519_private) (lo:nat{lo < 8}) (hi:nat{hi <= 4}) (h:nat{h < hi})
  : Lemma (ensures L.mem (tweak w lo h) (row w lo hi)) (decreases hi) =
  if h = hi - 1 then () else row_mem w lo (hi - 1) h

let rec grid_mem (w:C.x25519_private) (lo:nat{lo <= 8}) (l:nat{l < lo}) (h:nat{h < 4})
  : Lemma (ensures L.mem (tweak w l h) (grid w lo)) (decreases lo) =
  L.append_mem (row w (lo - 1) 4) (grid w (lo - 1)) (tweak w l h);
  if l = lo - 1 then row_mem w l 4 h else grid_mem w (lo - 1) l h

let rec mem_map (cs:list C.x25519_private) (v:C.x25519_private)
  : Lemma (requires L.mem v cs) (ensures L.mem (DH.encode v) (L.map DH.encode cs)) =
  match cs with | c::tl -> if c = v then () else mem_map tl v
#pop-options

let cands_length (w0 w1:C.x25519_private) : Lemma (L.length (cands w0 w1) == 64) =
  grid_length w0 8; grid_length w1 8; L.append_length (grid w0 8) (grid w1 8)

let cover (f:X.functions{X.realizes f}) (x:nat) (w0 w1:C.x25519_private) (v:C.x25519_private) : Lemma
  (requires covered f x w0 w1 /\ Prior.public f v = x)
  (ensures L.mem v (cands w0 w1)) =
  let lo = U8.v (Seq.index v 0) % 8 in let hi = U8.v (Seq.index v 31) / 64 in
  L.append_mem (grid w0 8) (grid w1 8) v;
  if FStar.IndefiniteDescription.strong_excluded_middle (sc v == sc w0)
  then (clamp_eq v w0; grid_mem w0 8 lo hi)
  else (clamp_eq v w1; grid_mem w1 8 lo hi)

(** {2 Probabilities} *)

let pm = W.point_mass 256

let prob_ext (#a:Type0) (d:D.dist a) (e1 e2:a -> Tot bool) : Lemma
  (requires forall x. e1 x == e2 x) (ensures D.probability d e1 == D.probability d e2) =
  D.expect_ext d (D.indicator e1) (D.indicator e2)

let uniform (c:TLS13.Bytes.bytes_of_len 32) : Lemma
  (D.probability #(TLS13.Bytes.bytes_of_len 32) (E.sample 32) (fun bytes -> bytes = c) == pm) =
  E.uniform_point 32 c; assert_norm (8 * 32 == 256)

let bridge (c:C.x25519_private) : Lemma
  (D.probability #C.x25519_private (E.sample 32) (fun (b:C.x25519_private) -> b = c) == pm) =
  uniform c;
  assert (D.probability #C.x25519_private (E.sample 32) (fun (b:C.x25519_private) -> b = c) ==
    D.probability #(TLS13.Bytes.bytes_of_len 32) (E.sample 32) (fun (b:TLS13.Bytes.bytes_of_len 32) -> b = c))
    by (FStar.Tactics.V2.norm [delta_only [`%C.x25519_private]]; FStar.Tactics.V2.trefl ())

let single_gen (c:C.x25519_private) (e:C.x25519_private -> Tot bool) : Lemma
  (requires forall v. e v == (v = c))
  (ensures D.probability #C.x25519_private (E.sample 32) e == pm) =
  prob_ext #C.x25519_private (E.sample 32) e (fun (b:C.x25519_private) -> b = c);
  bridge c

let single (c:C.x25519_private) : Lemma
  (D.probability #C.x25519_private (E.sample 32) (Prior.point #C.x25519_private DH.encode (DH.encode c)) == pm) =
  let aux (v:C.x25519_private) : Lemma (Prior.point #C.x25519_private DH.encode (DH.encode c) v == (v = c)) =
    DH.roundtrip v; DH.roundtrip c in
  FStar.Classical.forall_intro aux;
  single_gen c (Prior.point #C.x25519_private DH.encode (DH.encode c))

let charge_cons (#a:Type0) (d:D.dist a) (public:a -> nat) (x:nat) (tl:list nat) : Lemma
  (Prior.charge d public (x::tl) == D.probability d (Prior.point public x) +. Prior.charge d public tl) =
  assert (Prior.charge d public (x::tl) == D.probability d (Prior.point public x) +. Prior.charge d public tl)
    by (FStar.Tactics.trefl ())

let charge_nil (#a:Type0) (d:D.dist a) (public:a -> nat) : Lemma (Prior.charge d public [] == 0.0R) =
  assert (Prior.charge d public [] == 0.0R) by (FStar.Tactics.trefl ())

#push-options "--fuel 1 --ifuel 1"
let rec charge_eq (cs:list C.x25519_private) : Lemma
  (ensures Prior.charge #C.x25519_private (E.sample 32) DH.encode (L.map DH.encode cs) ==
    of_int (L.length cs) *. pm) (decreases cs) =
  match cs with
  | [] -> charge_nil #C.x25519_private (E.sample 32) DH.encode
  | c::tl ->
    charge_cons #C.x25519_private (E.sample 32) DH.encode (DH.encode c) (L.map DH.encode tl);
    single c; charge_eq tl;
    assert (of_int (L.length cs) == of_int (L.length tl) +. 1.0R)
#pop-options

let mono_prob (#a:Type0) (d:D.dist a) (e1 e2:a -> Tot bool) : Lemma
  (requires forall v. e1 v ==> e2 v) (ensures D.probability d e1 <=. D.probability d e2) =
  D.supported_all d (fun v -> D.indicator e1 v <=. D.indicator e2 v);
  D.expect_mono d (D.indicator e1) (D.indicator e2)

let pair (f:X.functions{X.realizes f}) (x:nat) : Lemma
  (exists (w:C.x25519_private & C.x25519_private). covered f x (fst w) (snd w)) =
  pick f x;
  let aux (w0 w1:C.x25519_private) : Lemma (requires covered f x w0 w1)
    (ensures exists (w:C.x25519_private & C.x25519_private). covered f x (fst w) (snd w)) =
    assert (covered f x (fst (w0, w1)) (snd (w0, w1))) in
  FStar.Classical.forall_intro_2 (fun w0 w1 -> FStar.Classical.move_requires (aux w0) w1)

let bounded (f:X.functions{X.realizes f}) (x:nat) (w0 w1:C.x25519_private) : Lemma
  (requires covered f x w0 w1)
  (ensures D.probability #C.x25519_private (E.sample 32) (Prior.point #C.x25519_private (Prior.public f) x)
    <=. 64.0R *. pm) =
  let cs = cands w0 w1 in let xs = L.map DH.encode cs in
  let d = E.sample 32 in
  let aux (v:C.x25519_private) : Lemma
    (Prior.point #C.x25519_private (Prior.public f) x v ==> Prior.hits #C.x25519_private DH.encode xs v) =
    if Prior.public f v = x then (cover f x w0 w1 v; mem_map cs v) in
  FStar.Classical.forall_intro aux;
  mono_prob #C.x25519_private d (Prior.point #C.x25519_private (Prior.public f) x)
    (Prior.hits #C.x25519_private DH.encode xs);
  Prior.bound #C.x25519_private d DH.encode xs;
  charge_eq cs; cands_length w0 w1

let point f x =
  pair f x;
  let w = FStar.IndefiniteDescription.indefinite_description_ghost (C.x25519_private & C.x25519_private)
    (fun (w:C.x25519_private & C.x25519_private) -> covered f x (fst w) (snd w)) in
  bounded f x (fst w) (snd w)

#push-options "--fuel 1 --ifuel 1"
let rec charge f xs =
  match xs with
  | [] -> charge_nil #C.x25519_private (E.sample 32) (Prior.public f)
  | x::tl ->
    charge_cons #C.x25519_private (E.sample 32) (Prior.public f) x tl;
    point f x; charge f tl;
    assert (of_int (L.length xs) == of_int (L.length tl) +. 1.0R)
#pop-options

let startup_risk f s = charge f (Prior.prior s)
