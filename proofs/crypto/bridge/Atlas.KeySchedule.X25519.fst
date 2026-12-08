module Atlas.KeySchedule.X25519

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Entropy = Atlas.KeySchedule.Entropy
module K = Atlas.KeySchedule.HybridKEX

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete () =
  let public = F.tabulate 32
    (fun sk -> C.x25519_public_from_private (E.to_bytes sk)) (B.zeros 32) in
  let shared = F.tabulate2 32 32
    (fun sk pk -> C.x25519_shared (E.to_bytes sk) (E.to_bytes pk)) None in
  let f = {
    public=(fun sk -> public (E.from_bytes sk));
    shared=(fun sk pk -> shared (E.from_bytes sk) (E.from_bytes pk));
    kem=K.concrete ()
  } in
  let public_law (sk:C.x25519_private) : Lemma
      (f.public sk == C.x25519_public_from_private sk) =
    E.bytes_inverse sk in
  let shared_law (sk:C.x25519_private) (pk:C.x25519_public) : Lemma
      (f.shared sk pk == C.x25519_shared sk pk) =
    E.bytes_inverse sk;
    E.bytes_inverse pk in
  FStar.Classical.forall_intro public_law;
  FStar.Classical.forall_intro (fun sk -> FStar.Classical.forall_intro (shared_law sk));
  f

let agrees f client server =
  C.lemma_x25519_shared_agreement client server (f.public client) (f.public server)

let run_agrees f =
  let post = fun result -> result.client_shared == result.server_shared in
  let law (seeds:C.x25519_private & C.x25519_private) : Lemma (post (evaluate f seeds)) =
    agrees f (fst seeds) (snd seeds) in
  FStar.Classical.forall_intro law;
  D.supported_all (Entropy.independent 32 32) (fun seeds -> post (evaluate f seeds));
  D.supported_map (Entropy.independent 32 32) (evaluate f) post

let run_normalized f =
  Entropy.normalized 32;
  Entropy.independent_expectation 32 32 (fun _ -> 1.0R) (fun _ -> 1.0R);
  D.expect_map (Entropy.independent 32 32) (evaluate f) (fun _ -> 1.0R)

let accepts f client server =
  C.lemma_x25519_shared_accepts client server

let run_succeeds f =
  let post = fun result -> Some? result.client_shared /\ Some? result.server_shared in
  let law (seeds:C.x25519_private & C.x25519_private) : Lemma (post (evaluate f seeds)) =
    accepts f (fst seeds) (snd seeds);
    accepts f (snd seeds) (fst seeds) in
  FStar.Classical.forall_intro law;
  D.supported_all (Entropy.independent 32 32) (fun seeds -> post (evaluate f seeds));
  D.supported_map (Entropy.independent 32 32) (evaluate f) post

let zero_rejection_probability f =
  let failure = D.indicator (fun result ->
    None? result.client_shared || None? result.server_shared) in
  run_succeeds f;
  D.supported_mono (run f)
    (fun result -> Some? result.client_shared /\ Some? result.server_shared)
    (fun result -> failure result == 0.0R);
  D.expect_supported_ext (run f) failure (fun _ -> 0.0R);
  D.expect_scale (run f) 0.0R (fun _ -> 1.0R)
