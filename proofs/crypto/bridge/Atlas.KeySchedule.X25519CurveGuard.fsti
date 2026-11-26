module Atlas.KeySchedule.X25519CurveGuard

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module Ed = Spec.Ed25519
module SM = Spec.Ed25519.Smul
module Mont = Spec.Curve25519.Montgomery
module W = Atlas.KeySchedule.X25519Wire

let public_check (f:X.functions) (wire:B.bytes) : bool =
  B.length wire = 32 && Some? (f.shared (B.zeros 32) wire)

let represents (wire:C.x25519_public) (p:Ed.ext_point) : GTot prop =
  W.canonical wire == TLS13.Crypto.Secret.declassify_seq (Hacl.Spec.Bytes.nat_to_le 32 (Mont.ucoord p))

// A proof about a class of inputs, not a condition on network delivery.
// No discrete logarithm or witness is used by the public check.
let classified (wire:C.x25519_public) : GTot prop =
  exists p. represents wire p /\ Spec.Ed25519.Group.on_curve p /\
    Ed.point_equal (SM.smul Ed.q (SM.smul 8 p)) Ed.point_at_infinity

val check (f:X.functions{X.realizes f}) (sk:C.x25519_private) (wire:C.x25519_public{classified wire})
  : Lemma (public_check f wire == Some? (C.x25519_shared sk wire))

val wrong_width (sk:C.x25519_private) (wire:B.bytes{B.length wire <> 32})
  : Lemma (C.x25519_shared sk wire == None)

val generated_class (sk:C.x25519_private) (wire:C.x25519_public)
  : Lemma (requires W.canonical wire == C.x25519_public_from_private sk)
    (ensures classified wire)

val torsion_class (wire:C.x25519_public) (p:Ed.ext_point)
  : Lemma (requires represents wire p /\ Spec.Ed25519.Group.on_curve p /\
      Ed.point_equal (SM.smul 8 p) Ed.point_at_infinity)
    (ensures classified wire /\ (forall (sk:C.x25519_private). C.x25519_shared sk wire == None))

// A fact about Curve25519 and its twist, not a hardness assumption.
// Clamped scalars are multiples of 8 in [2^254, 2^255); the ladder outputs
// zero iff ord(P) divides 2*sk. The curve has order 8*l and the twist 4*p'
// with l and p' prime, and no multiple of l or p' equals such a 2*sk. So
// rejection depends only on the share. Brzuska et al. abstract this away
// with an ideal prime-order group.
let scalar_blind : prop =
  forall (a b:C.x25519_private) (wire:C.x25519_public).
    Some? (C.x25519_shared a wire) == Some? (C.x25519_shared b wire)

val blind_check (f:X.functions{X.realizes f}) (sk:C.x25519_private) (wire:C.x25519_public)
  : Lemma (requires scalar_blind) (ensures public_check f wire == Some? (C.x25519_shared sk wire))
