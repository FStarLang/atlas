module Atlas.KeySchedule.X25519Wire

module C = TLS13.Crypto.Spec

// Normalize only the DH store address. Keep the original wire encoding for
// the TLS transcript, signature input and agreement observation.
val canonical (wire:C.x25519_public) : C.x25519_public

val stable (wire:C.x25519_public) : Lemma (canonical (canonical wire) == canonical wire)
val encoded (u:Spec.Curve25519.elem) : Lemma
  (let w = TLS13.Crypto.Secret.declassify_seq (Hacl.Spec.Bytes.nat_to_le 32 u) in canonical w == w)
val generated (sk:C.x25519_private) : Lemma (canonical (C.x25519_public_from_private sk) == C.x25519_public_from_private sk)
val shared (sk:C.x25519_private) (wire:C.x25519_public) : Lemma
  (C.x25519_shared sk (canonical wire) == C.x25519_shared sk wire)
