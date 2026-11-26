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
