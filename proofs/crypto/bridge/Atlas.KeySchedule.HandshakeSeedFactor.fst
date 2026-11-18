module Atlas.KeySchedule.HandshakeSeedFactor

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module Client = Atlas.KeySchedule.ClientStartupFactor
module Server = Atlas.KeySchedule.ServerHelloFactor
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Handshake = Atlas.KeySchedule.HandshakeSampling
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let next (history:RT.trace) (start:Startup.outcome) : RT.trace =
  L.append history start.draws

let after_client (policy:Random.failure_policy) (history:RT.trace) (control:Handshake.controller)
  (server:B.bytes_of_len 32) (start:Startup.outcome) : D.dist Handshake.outcome =
  if not start.successful then D.Return (Handshake.ClientStopped start)
  else match control.receive start with
  | None -> D.Return (Handshake.ClientStopped start)
  | Some ready ->
    D.bind (Server.with_seed (policy (RT.public_history (next history start)) 128) ready server)
      (Handshake.after_hello (Random.ideal_source policy) (next history start) control start)

let with_seeds (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (client server:B.bytes_of_len 32) : D.dist Handshake.outcome =
  if not control.start then D.Return Handshake.NotStarted
  else D.bind (Client.with_seed policy history client) (after_client policy history control server)

let model (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) : D.dist Handshake.outcome =
  D.bind (Entropy.independent 32 32) (fun (client,server) -> with_seeds policy history control client server)

private let after_client_expectation (policy:Random.failure_policy) (history:RT.trace)
  (control:Handshake.controller) (start:Startup.outcome) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test ==
      D.expect (Entropy.sample 32) (fun server ->
        D.expect (after_client policy history control server start) test))
  =
  Entropy.normalized 32;
  if not start.successful then (
    Factor.constant (Entropy.sample 32) (test (Handshake.ClientStopped start));
    D.expect_ext (Entropy.sample 32) (fun _ -> test (Handshake.ClientStopped start))
      (fun server -> D.expect (after_client policy history control server start) test)
  ) else match control.receive start with
  | None ->
    Factor.constant (Entropy.sample 32) (test (Handshake.ClientStopped start));
    D.expect_ext (Entropy.sample 32) (fun _ -> test (Handshake.ClientStopped start))
      (fun server -> D.expect (after_client policy history control server start) test)
  | Some ready ->
    D.expect_bind (Refresh.run (Random.ideal_source policy) (next history start) ready)
      (Handshake.after_hello (Random.ideal_source policy) (next history start) control start) test;
    Server.expectation (Random.ideal_source policy) policy (next history start) ready
      (fun hello -> D.expect (Handshake.after_hello (Random.ideal_source policy)
        (next history start) control start hello) test);
    let one (server:B.bytes_of_len 32)
      : Lemma (
          D.expect (after_client policy history control server start) test ==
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
      (fun server -> D.expect (after_client policy history control server start) test)

private let with_client_expectation (policy:Random.failure_policy)
  (history:RT.trace{not KEX.client_offers_hybrid}) (control:Handshake.controller{control.start})
  (client:B.bytes_of_len 32) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Client.with_seed policy history client)
        (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test) ==
      D.expect (Entropy.sample 32) (fun server -> D.expect (with_seeds policy history control client server) test))
  =
  FStar.Classical.forall_intro (fun start -> after_client_expectation policy history control start test);
  D.expect_ext (Client.with_seed policy history client)
    (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test)
    (fun start -> D.expect (Entropy.sample 32)
      (fun server -> D.expect (after_client policy history control server start) test));
  Factor.exchange (Client.with_seed policy history client) (Entropy.sample 32)
    (fun start server -> D.expect (after_client policy history control server start) test);
  let one (server:B.bytes_of_len 32)
    : Lemma (
        D.expect (with_seeds policy history control client server) test ==
        D.expect (Client.with_seed policy history client)
          (fun start -> D.expect (after_client policy history control server start) test)) =
    D.expect_bind (Client.with_seed policy history client) (after_client policy history control server) test in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun server -> D.expect (Client.with_seed policy history client)
      (fun start -> D.expect (after_client policy history control server start) test))
    (fun server -> D.expect (with_seeds policy history control client server) test)

let expectation (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace{not KEX.client_offers_hybrid}) (control:Handshake.controller)
  (test:Handshake.outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.expect (Handshake.run rng history control) test ==
        D.expect (Entropy.independent 32 32) (fun (client,server) ->
          D.expect (with_seeds policy history control client server) test))
  =
  Handshake.run_refines rng policy history control;
  if control.start then (
    D.expect_bind (Startup.run (Random.ideal_source policy) history)
      (Handshake.after_client (Random.ideal_source policy) history control) test;
    Client.expectation (Random.ideal_source policy) policy history
      (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test);
    FStar.Classical.forall_intro (fun client -> with_client_expectation policy history control client test);
    D.expect_ext (Entropy.sample 32)
      (fun client -> D.expect (Client.with_seed policy history client)
        (fun start -> D.expect (Handshake.after_client (Random.ideal_source policy) history control start) test))
      (fun client -> D.expect (Entropy.sample 32)
        (fun server -> D.expect (with_seeds policy history control client server) test));
    Entropy.independent_joint_expectation 32 32
      (fun client server -> D.expect (with_seeds policy history control client server) test)
  ) else (
    Entropy.normalized 32;
    Entropy.independent_expectation 32 32 (fun _ -> 1.0R) (fun _ -> 1.0R);
    D.expect_ext (Entropy.independent 32 32) (fun pair -> 1.0R *. 1.0R) (fun _ -> 1.0R);
    Factor.constant (Entropy.independent 32 32) (test Handshake.NotStarted);
    D.expect_ext (Entropy.independent 32 32) (fun _ -> test Handshake.NotStarted)
      (fun (client,server) -> D.expect (with_seeds policy history control client server) test)
  )

let equivalent (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace{not KEX.client_offers_hybrid}) (control:Handshake.controller)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (Handshake.run rng history control) (model policy history control))
  =
  let law (test:Handshake.outcome -> Tot real)
    : Lemma (D.expect (Handshake.run rng history control) test == D.expect (model policy history control) test) =
    expectation rng policy history control test;
    D.expect_bind (Entropy.independent 32 32)
      (fun (client,server) -> with_seeds policy history control client server) test;
    D.expect_ext (Entropy.independent 32 32)
      (fun seeds -> D.expect ((fun (client,server) -> with_seeds policy history control client server) seeds) test)
      (fun (client,server) -> D.expect (with_seeds policy history control client server) test) in
  FStar.Classical.forall_intro law

let normalized (policy:Random.failure_policy)
  (history:RT.trace{not KEX.client_offers_hybrid}) (control:Handshake.controller)
  : Lemma (D.mass (model policy history control) == 1.0R)
  =
  equivalent (Random.ideal_source policy) policy history control;
  Handshake.run_normalized (Random.ideal_source policy) policy history control
