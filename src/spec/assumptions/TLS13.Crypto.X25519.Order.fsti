module TLS13.Crypto.X25519.Order

val prime : unit -> Lemma (FStar.Math.Euclid.is_prime Spec.Ed25519.q)
