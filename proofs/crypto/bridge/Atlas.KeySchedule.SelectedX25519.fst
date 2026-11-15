module Atlas.KeySchedule.SelectedX25519

module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Lem = TLS13.ConnectionState.Lemmas
module Seq = FStar.Seq
module X = Atlas.KeySchedule.X25519
module KEX = TLS13.KEX

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let client st start ch sh sk peer shared =
  Lem.lemma_consistent_shared_secret_stable_client_x25519_projection st;
  assert (Corr.client_x25519_key_share_projection st);
  assert (CS.start_kex_private start C.KexX25519 == Some sk);
  assert (C.widen_secret (C.kex_shared C.KexX25519 sk peer) == Some shared);
  C.lemma_widen_secret (C.x25519_shared sk peer)

let server st selection ch sh sk own peer shared =
  Lem.lemma_consistent_shared_secret_stable_server_x25519_projection st;
  assert (Corr.server_x25519_key_share_projection st);
  assert (CS.server_kex_private selection C.KexX25519 == Some sk);
  assert (Seq.equal own (CS.server_kex_public selection C.KexX25519));
  Seq.lemma_eq_elim own (CS.server_kex_public selection C.KexX25519);
  assert (C.widen_secret (C.kex_shared C.KexX25519 sk peer) == Some shared);
  C.lemma_widen_secret (C.x25519_shared sk peer)

let matched f client_state server_state start selection ch sh client_seed server_seed
  server_public client_shared server_shared =
  client client_state start ch sh client_seed server_public client_shared;
  server server_state selection ch sh server_seed server_public
    (C.x25519_public_from_private client_seed) server_shared;
  X.agrees f client_seed server_seed

let honest_call f own peer output ok =
  X.accepts f own peer;
  KEX.lemma_kex_shared_call_x25519 own (f.X.public peer) output ok
