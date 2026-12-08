module Atlas.KeySchedule.X25519

open FStar.Real
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module Entropy = Atlas.KeySchedule.Entropy
module K = Atlas.KeySchedule.HybridKEX

// Key-agreement realizations. [kem] realizes X25519MLKEM768.
noeq type functions = {
  public:C.x25519_private -> C.x25519_public;
  shared:C.x25519_private -> C.x25519_public -> option C.x25519_shared_secret;
  kem:K.functions
}

let realizes (f:functions) : prop =
  (forall sk. f.public sk == C.x25519_public_from_private sk) /\
  (forall sk pk. f.shared sk pk == C.x25519_shared sk pk) /\
  K.realizes f.kem

val concrete : unit -> GTot (f:functions{realizes f})

// An internal exchange result: shared secrets are not public observations.
type exchange = {
  client_public:C.x25519_public;
  server_public:C.x25519_public;
  client_shared:option C.x25519_shared_secret;
  server_shared:option C.x25519_shared_secret
}

let evaluate (f:functions) (seeds:C.x25519_private & C.x25519_private) : exchange =
  let (client,server) = seeds in
  let client_public = f.public client in
  let server_public = f.public server in
  {
    client_public; server_public;
    client_shared=f.shared client server_public;
    server_shared=f.shared server client_public
  }

let run (f:functions) : D.dist exchange =
  D.map (evaluate f) (Entropy.independent 32 32)

val agrees (f:functions{realizes f}) (client server:C.x25519_private)
  : Lemma (f.shared client (f.public server) == f.shared server (f.public client))

val run_agrees (f:functions{realizes f})
  : Lemma (D.supported (run f) (fun result -> result.client_shared == result.server_shared))

val run_normalized (f:functions)
  : Lemma (D.mass (run f) == 1.0R)

val accepts (f:functions{realizes f}) (client server:C.x25519_private)
  : Lemma (Some? (f.shared client (f.public server)))

val run_succeeds (f:functions{realizes f})
  : Lemma (D.supported (run f) (fun result ->
      Some? result.client_shared /\ Some? result.server_shared))

val zero_rejection_probability (f:functions{realizes f})
  : Lemma (D.probability (run f) (fun result ->
      None? result.client_shared || None? result.server_shared) == 0.0R)
