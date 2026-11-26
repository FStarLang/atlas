module Atlas.KeySchedule.X25519Cofactor

module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module G = Atlas.KeySchedule.X25519CurveGuard

val seed : C.x25519_private

// An address calculation only. Never substitute these bytes into the TLS
// transcript. The call is total on wire shares; its laws below have domains.
let address (f:X.functions) (wire:C.x25519_public) : option C.x25519_public =
  match f.shared seed wire with | None -> None | Some u -> f.shared seed u

val generated (f:X.functions{X.realizes f}) (sk:C.x25519_private) : Lemma
  (address f (f.public sk) == Some (f.public sk))

val preserves (f:X.functions{X.realizes f}) (sk:C.x25519_private) (wire:C.x25519_public{G.classified wire})
  : Lemma (match address f wire with | None -> f.shared sk wire == None
    | Some u -> Some? (f.shared sk wire) /\ f.shared sk u == f.shared sk wire)

val aliases (f:X.functions{X.realizes f}) (x y:C.x25519_public) (p r:Spec.Ed25519.ext_point)
  : Lemma (requires G.represents x p /\ G.represents y r /\ Spec.Ed25519.Group.on_curve p /\
      Spec.Ed25519.Group.on_curve r /\ Spec.Ed25519.point_equal (Spec.Ed25519.Smul.smul 8 p) (Spec.Ed25519.Smul.smul 8 r))
    (ensures address f x == address f y)

val exact (f:X.functions{X.realizes f}) (sk:C.x25519_private)
  (x y:C.x25519_public{G.classified x /\ G.classified y}) : Lemma
  (address f x == address f y <==> f.shared sk x == f.shared sk y)

let base_span (u:C.x25519_public) : GTot prop =
  exists (m:nat). G.represents u (Spec.Ed25519.Smul.smul m Spec.Ed25519.g)

val overwrite (f:X.functions{X.realizes f}) (original replacement:C.x25519_private)
  (wire:C.x25519_public{base_span wire}) : Lemma
  (requires f.public original == f.public replacement)
  (ensures f.shared original wire == f.shared replacement wire)
