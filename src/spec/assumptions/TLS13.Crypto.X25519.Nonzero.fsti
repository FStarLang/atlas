module TLS13.Crypto.X25519.Nonzero

module Seq = FStar.Seq
module S8 = Hacl.Secret.UInt8
module X = Spec.Curve25519

val honest_exchange (client server:Seq.lseq S8.t 32)
  : Lemma (snd (X.ecdh client (X.secret_to_public server)))
