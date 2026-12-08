module Atlas.KeySchedule.HandshakeSeedFactorOffer

(* [HandshakeSeedFactor] for both builds: the handshake presamples the
   client X25519 exponent [client], the client hybrid initiator seed [hs]
   (ignored by the classical build) and the server exponent [server]. *)

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module Client = Atlas.KeySchedule.ClientStartupGeneric
module Server = Atlas.KeySchedule.ServerHelloFactor
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Old = Atlas.KeySchedule.HandshakeSeedFactor
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let next (history:RT.trace) (start:Startup.outcome) : RT.trace =
  L.append history start.draws

let with_seeds (policy:Random.failure_policy) (history:RT.trace)
  (control:Handshake.controller) (client:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (server:B.bytes_of_len 32)
  : D.dist Handshake.outcome =
  if not control.start then D.Return Handshake.NotStarted
  else D.bind (Client.with_seeds policy history client hs) (Old.after_client policy history control server)

let seeded (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  (test:Handshake.outcome -> Tot real) (client server:B.bytes_of_len 32) : real =
  D.expect (Entropy.sample 96) (fun hs -> D.expect (with_seeds policy history control client hs server) test)

let with_client (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  (client:B.bytes_of_len 32) (server:B.bytes_of_len 32) : D.dist Handshake.outcome =
  D.bind (Entropy.sample 96) (fun hs -> with_seeds policy history control client hs server)

let model (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  : D.dist Handshake.outcome =
  D.bind (Entropy.independent 32 32) (fun (client,server) -> with_client policy history control client server)

private let after_client_expectation (policy:Random.failure_policy) (history:RT.trace)
  (control:Handshake.controller) (start:Startup.outcome) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test ==
      D.expect (Entropy.sample 32) (fun server ->
        D.expect (Old.after_client policy history control server start) test))
  =
  Entropy.normalized 32;
  if not start.successful then (
    Factor.constant (Entropy.sample 32) (test (Handshake.ClientStopped start));
    D.expect_ext (Entropy.sample 32) (fun _ -> test (Handshake.ClientStopped start))
      (fun server -> D.expect (Old.after_client policy history control server start) test)
  ) else match control.receive start with
  | None ->
    Factor.constant (Entropy.sample 32) (test (Handshake.ClientStopped start));
    D.expect_ext (Entropy.sample 32) (fun _ -> test (Handshake.ClientStopped start))
      (fun server -> D.expect (Old.after_client policy history control server start) test)
  | Some ready ->
    D.expect_bind (Refresh.run (Random.ideal_source policy) (next history start) ready)
      (Handshake.after_hello (Random.ideal_source policy) (next history start) control start) test;
    Server.expectation (Random.ideal_source policy) policy (next history start) ready
      (fun hello -> D.expect (Handshake.after_hello (Random.ideal_source policy)
        (next history start) control start hello) test);
    let one (server:B.bytes_of_len 32)
      : Lemma (
          D.expect (Old.after_client policy history control server start) test ==
          D.expect (Server.with_seed (policy (RT.public_history (next history start)) 128) ready server)
            (fun hello -> D.expect (Handshake.after_hello (Random.ideal_source policy)
              (next history start) control start hello) test)) =
      D.expect_bind (Server.with_seed (policy (RT.public_history (next history start)) 128) ready server)
        (Handshake.after_hello (Random.ideal_source policy) (next history start) control start) test in
    FStar.Classical.forall_intro one;
    D.expect_ext (Entropy.sample 32)
      (fun server -> D.expect (Server.with_seed (policy (RT.public_history (next history start)) 128) ready server)
        (fun hello -> D.expect (Handshake.after_hello (Random.ideal_source policy)
          (next history start) control start hello) test))
      (fun server -> D.expect (Old.after_client policy history control server start) test)

let inner (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  (test:Handshake.outcome -> Tot real) (client:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (server:B.bytes_of_len 32)
  : real =
  D.expect (with_seeds policy history control client hs server) test

private let with_client_expectation (policy:Random.failure_policy)
  (history:RT.trace) (control:Handshake.controller{control.start})
  (client:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Client.with_seeds policy history client hs)
        (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test) ==
      D.expect (Entropy.sample 32) (inner policy history control test client hs))
  =
  FStar.Classical.forall_intro (fun start -> after_client_expectation policy history control start test);
  D.expect_ext (Client.with_seeds policy history client hs)
    (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test)
    (fun start -> D.expect (Entropy.sample 32)
      (fun server -> D.expect (Old.after_client policy history control server start) test));
  Factor.exchange (Client.with_seeds policy history client hs) (Entropy.sample 32)
    (fun start server -> D.expect (Old.after_client policy history control server start) test);
  let one (server:B.bytes_of_len 32)
    : Lemma (
        inner policy history control test client hs server ==
        D.expect (Client.with_seeds policy history client hs)
          (fun start -> D.expect (Old.after_client policy history control server start) test)) =
    D.expect_bind (Client.with_seeds policy history client hs) (Old.after_client policy history control server) test in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun server -> D.expect (Client.with_seeds policy history client hs)
      (fun start -> D.expect (Old.after_client policy history control server start) test))
    (inner policy history control test client hs)

private let swap (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  (test:Handshake.outcome -> Tot real) (client:B.bytes_of_len 32)
  : Lemma (
      D.expect (Entropy.sample 96) (fun hs -> D.expect (Entropy.sample 32) (inner policy history control test client hs)) ==
      D.expect (Entropy.sample 32) (seeded policy history control test client))
  =
  Factor.exchange (Entropy.sample 96) (Entropy.sample 32) (inner policy history control test client);
  let one (server:B.bytes_of_len 32)
    : Lemma (D.expect (Entropy.sample 96) (fun hs -> inner policy history control test client hs server) ==
        seeded policy history control test client server) =
    D.expect_ext (Entropy.sample 96) (fun hs -> inner policy history control test client hs server)
      (fun hs -> D.expect (with_seeds policy history control client hs server) test) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun server -> D.expect (Entropy.sample 96) (fun hs -> inner policy history control test client hs server))
    (seeded policy history control test client);
  D.expect_ext (Entropy.sample 96)
    (fun hs -> D.expect (Entropy.sample 32) (inner policy history control test client hs))
    (fun x -> D.expect (Entropy.sample 32) (inner policy history control test client x))

let expectation (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (control:Handshake.controller)
  (test:Handshake.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Handshake.run rng history control) test ==
        D.expect (Entropy.independent 32 32) (fun (client,server) ->
          seeded policy history control test client server))
  =
  Handshake.run_refines rng policy history control;
  Entropy.independent_joint_expectation 32 32 (seeded policy history control test);
  if control.start then (
    D.expect_bind (Startup.run (Random.ideal_source policy) history)
      (Handshake.after_client (Random.ideal_source policy) history control) test;
    Client.factor_expectation (Random.ideal_source policy) policy history
      (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test);
    let one (client:B.bytes_of_len 32)
      : Lemma (D.expect (Entropy.sample 96) (fun hs ->
            D.expect (Client.with_seeds policy history client hs)
              (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test)) ==
          D.expect (Entropy.sample 32) (seeded policy history control test client)) =
      FStar.Classical.forall_intro (fun hs -> with_client_expectation policy history control client hs test);
      D.expect_ext (Entropy.sample 96)
        (fun hs -> D.expect (Client.with_seeds policy history client hs)
          (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test))
        (fun hs -> D.expect (Entropy.sample 32) (inner policy history control test client hs));
      swap policy history control test client in
    FStar.Classical.forall_intro one;
    D.expect_ext (Entropy.sample 32)
      (fun s -> D.expect (Entropy.sample 96) (fun hs ->
        D.expect (Client.with_seeds policy history s hs)
          (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test)))
      (fun x -> D.expect (Entropy.sample 32) (seeded policy history control test x))
  ) else (
    Entropy.normalized 32;
    Entropy.normalized 96;
    let one (client server:B.bytes_of_len 32)
      : Lemma (seeded policy history control test client server == test Handshake.NotStarted) =
      Factor.constant (Entropy.sample 96) (test Handshake.NotStarted);
      D.expect_ext (Entropy.sample 96) (fun _ -> test Handshake.NotStarted)
        (fun hs -> D.expect (with_seeds policy history control client hs server) test) in
    FStar.Classical.forall_intro_2 one;
    let two (client:B.bytes_of_len 32)
      : Lemma (D.expect (Entropy.sample 32) (seeded policy history control test client) ==
          test Handshake.NotStarted) =
      Factor.constant (Entropy.sample 32) (test Handshake.NotStarted);
      D.expect_ext (Entropy.sample 32) (fun _ -> test Handshake.NotStarted)
        (seeded policy history control test client) in
    FStar.Classical.forall_intro two;
    Factor.constant (Entropy.sample 32) (test Handshake.NotStarted);
    D.expect_ext (Entropy.sample 32) (fun _ -> test Handshake.NotStarted)
      (fun x -> D.expect (Entropy.sample 32) (seeded policy history control test x))
  )

let equivalent (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (control:Handshake.controller)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (Handshake.run rng history control) (model policy history control))
  =
  let law (test:Handshake.outcome -> Tot real)
    : Lemma (D.expect (Handshake.run rng history control) test == D.expect (model policy history control) test) =
    expectation rng policy history control test;
    D.expect_bind (Entropy.independent 32 32)
      (fun (client,server) -> with_client policy history control client server) test;
    let one (client server:B.bytes_of_len 32)
      : Lemma (D.expect (with_client policy history control client server) test ==
          seeded policy history control test client server) =
      D.expect_bind (Entropy.sample 96) (fun hs -> with_seeds policy history control client hs server) test in
    FStar.Classical.forall_intro_2 one;
    D.expect_ext (Entropy.independent 32 32)
      (fun seeds -> D.expect ((fun (client,server) -> with_client policy history control client server) seeds) test)
      (fun (client,server) -> seeded policy history control test client server) in
  FStar.Classical.forall_intro law

let normalized (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  : Lemma (D.mass (model policy history control) == 1.0R)
  =
  equivalent (Random.ideal_source policy) policy history control;
  Handshake.run_normalized (Random.ideal_source policy) policy history control

(* The classical build: the hybrid seed is ignored. *)
let with_seeds_classical (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (client:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (server:B.bytes_of_len 32)
  : Lemma (with_seeds policy history control client hs server == Old.with_seeds policy history control client server)
  = ()
