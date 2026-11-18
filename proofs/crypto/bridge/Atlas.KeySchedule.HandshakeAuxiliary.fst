module Atlas.KeySchedule.HandshakeAuxiliary

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Public = Atlas.KeySchedule.EntropyPublic
module Exchange = Atlas.KeySchedule.EntropyFactor
module Client = Atlas.KeySchedule.ClientStartupAuxiliary
module Server = Atlas.KeySchedule.ServerHelloAuxiliary
module ClientFactor = Atlas.KeySchedule.ClientStartupFactor
module ServerFactor = Atlas.KeySchedule.ServerHelloFactor
module Factor = Atlas.KeySchedule.HandshakeSeedFactor
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Law = Atlas.KeySchedule.HandshakeProgramLaw
module Signing = Atlas.KeySchedule.Signing
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type continuation = {
  server: Server.sample;
  signing: option Signing.nonce
}

type sample = {
  client: Client.sample;
  rest: continuation
}

unfold let client_history (history:RT.trace{not KEX.client_offers_hybrid}) (value:Client.sample) : RT.trace =
  L.append history (Client.observed (B.zeros 32) value).draws

unfold let server_history (history:RT.trace{not KEX.client_offers_hybrid})
  (client:Client.sample) (server:Server.sample) : RT.trace =
  L.append (client_history history client) [(Server.observed true (B.zeros 32) server).draw]

let after_server (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (client:Client.sample) (server:Server.sample) : D.dist continuation =
  D.map #(option (B.bytes_of_len 32)) #continuation (fun signing -> {server; signing})
    (Random.ideal_source policy (server_history history client server) 32)

let after_client (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (client:Client.sample) : D.dist continuation =
  D.bind (Server.run (policy (RT.public_history (client_history history client)) 128))
    (after_server policy history client)

let complete (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (client:Client.sample) : D.dist sample =
  D.map (fun rest -> {client; rest}) (after_client policy history client)

let run (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) : D.dist sample =
  D.bind (Client.run policy history) (complete policy history)

let observed_after_client (control:Handshake.controller{not KEX.client_offers_hybrid})
  (client server:B.bytes_of_len 32) (startup:Client.sample) (value:continuation) : Handshake.outcome =
  let start = Client.observed client startup in
  if not start.successful then Handshake.ClientStopped start
  else match control.receive start with
  | None -> Handshake.ClientStopped start
  | Some ready ->
    Handshake.observed_after_hello control start (Server.observed ready server value.server) value.signing

let observed (control:Handshake.controller{not KEX.client_offers_hybrid})
  (client server:B.bytes_of_len 32) (value:sample) : Handshake.outcome =
  if not control.start then Handshake.NotStarted else observed_after_client control client server value.client value.rest

private let server_normalized (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (client:Client.sample) (server:Server.sample) : Lemma (D.mass (after_server policy history client server) == 1.0R) =
  assert (after_server policy history client server ==
    D.map #(option (B.bytes_of_len 32)) #continuation (fun signing -> {server; signing})
      (Random.ideal_source policy (server_history history client server) 32)) by (FStar.Tactics.trefl ());
  Entropy.attempt_normalized 32 (policy (RT.public_history (server_history history client server)) 32);
  D.expect_map #(option (B.bytes_of_len 32)) #continuation
    (Random.ideal_source policy (server_history history client server) 32)
    (fun signing -> {server; signing}) (fun _ -> 1.0R)

private let client_normalized (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (client:Client.sample) : Lemma (D.mass (after_client policy history client) == 1.0R) =
  let failure = policy (RT.public_history (client_history history client)) 128 in
  Server.normalized failure;
  FStar.Classical.forall_intro (server_normalized policy history client);
  D.expect_bind (Server.run failure) (after_server policy history client) (fun _ -> 1.0R);
  D.expect_ext (Server.run failure) (fun server -> D.mass (after_server policy history client server)) (fun _ -> 1.0R)

let normalized (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  : Lemma (D.mass (run policy history) == 1.0R) =
  Client.normalized policy history;
  let one (client:Client.sample) : Lemma (D.mass (complete policy history client) == 1.0R) =
    client_normalized policy history client;
    D.expect_map (after_client policy history client) (fun rest -> {client; rest}) (fun _ -> 1.0R) in
  FStar.Classical.forall_intro one;
  D.expect_bind (Client.run policy history) (complete policy history) (fun _ -> 1.0R);
  D.expect_ext (Client.run policy history) (fun client -> D.mass (complete policy history client)) (fun _ -> 1.0R)

private let server_expectation (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (client server:B.bytes_of_len 32)
  (startup:Client.sample) (refresh:Server.sample) (ready:bool) (test:Handshake.outcome -> Tot real)
  : Lemma
      (requires (Client.observed client startup).successful /\
        control.receive (Client.observed client startup) == Some ready)
      (ensures
        D.expect (Handshake.after_hello (Random.ideal_source policy)
          (L.append history (Client.observed client startup).draws) control (Client.observed client startup)
          (Server.observed ready server refresh)) test ==
        D.expect (after_server policy history startup refresh)
          (fun value -> test (observed_after_client control client server startup value)))
  =
  let start = Client.observed client startup in
  let hello = Server.observed ready server refresh in
  let next = L.append history start.draws in
  Client.public_history history client (B.zeros 32) startup;
  Server.public_history next (client_history history startup) server (B.zeros 32) ready true refresh;
  Public.source policy (L.append next [hello.draw]) (server_history history startup refresh) 32;
  Entropy.attempt_normalized 32 (policy (RT.public_history (L.append next [hello.draw])) 32);
  Law.presample_after_hello (Random.ideal_source policy) next control start hello test;
  assert (after_server policy history startup refresh ==
    D.map #(option (B.bytes_of_len 32)) #continuation (fun signing -> {server=refresh; signing})
      (Random.ideal_source policy (server_history history startup refresh) 32)) by (FStar.Tactics.trefl ());
  D.expect_map_as #(option (B.bytes_of_len 32)) #continuation
    (Random.ideal_source policy (server_history history startup refresh) 32)
    (fun signing -> {server=refresh; signing})
    (fun value -> test (observed_after_client control client server startup value))
    (fun signing -> test (Handshake.observed_after_hello control start hello signing))

private let client_expectation (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (client server:B.bytes_of_len 32)
  (startup:Client.sample) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Factor.after_client policy history control server (Client.observed client startup)) test ==
      D.expect (after_client policy history startup)
        (fun value -> test (observed_after_client control client server startup value)))
  =
  let start = Client.observed client startup in
  let next = L.append history start.draws in
  let failure = policy (RT.public_history (client_history history startup)) 128 in
  Client.public_history history client (B.zeros 32) startup;
  if not start.successful || None? (control.receive start) then (
    client_normalized policy history startup;
    Exchange.constant (after_client policy history startup) (test (Handshake.ClientStopped start));
    D.expect_ext (after_client policy history startup) (fun _ -> test (Handshake.ClientStopped start))
      (fun value -> test (observed_after_client control client server startup value))
  ) else (
    let ready = Some?.v (control.receive start) in
    D.expect_bind (ServerFactor.with_seed failure ready server)
      (Handshake.after_hello (Random.ideal_source policy) next control start) test;
    Server.expectation failure ready server
      (fun hello -> D.expect (Handshake.after_hello (Random.ideal_source policy) next control start hello) test);
    FStar.Classical.forall_intro (fun refresh ->
      server_expectation policy history control client server startup refresh ready test);
    D.expect_ext (Server.run failure)
      (fun refresh -> (fun hello ->
        D.expect (Handshake.after_hello (Random.ideal_source policy) next control start hello) test)
        (Server.observed ready server refresh))
      (fun refresh -> D.expect (after_server policy history startup refresh)
        (fun value -> test (observed_after_client control client server startup value)));
    D.expect_bind (Server.run failure) (after_server policy history startup)
      (fun value -> test (observed_after_client control client server startup value))
  )

private let complete_expectation (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (client server:B.bytes_of_len 32)
  (startup:Client.sample) (test:Handshake.outcome -> Tot real)
  : Lemma
      (requires control.start)
      (ensures
        D.expect (Factor.after_client policy history control server (Client.observed client startup)) test ==
        D.expect (complete policy history startup) (fun value -> test (observed control client server value)))
  =
  client_expectation policy history control client server startup test;
  D.expect_map_as (after_client policy history startup) (fun rest -> {client=startup; rest})
    (fun value -> test (observed control client server value))
    (fun rest -> test (observed_after_client control client server startup rest))

let with_seeds (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (client server:B.bytes_of_len 32) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Factor.with_seeds policy history control client server) test ==
      D.expect (run policy history) (fun value -> test (observed control client server value)))
  =
  if control.start then (
    D.expect_bind (ClientFactor.with_seed policy history client)
      (Factor.after_client policy history control server) test;
    Client.expectation policy history client
      (fun start -> D.expect (Factor.after_client policy history control server start) test);
    FStar.Classical.forall_intro (fun startup ->
      complete_expectation policy history control client server startup test);
    D.expect_ext (Client.run policy history)
      (fun startup -> (fun start -> D.expect (Factor.after_client policy history control server start) test)
        (Client.observed client startup))
      (fun startup -> D.expect (complete policy history startup)
        (fun value -> test (observed control client server value)));
    D.expect_bind (Client.run policy history) (complete policy history)
      (fun value -> test (observed control client server value))
  ) else (
    normalized policy history;
    Exchange.constant (run policy history) (test Handshake.NotStarted);
    D.expect_ext (run policy history) (fun _ -> test Handshake.NotStarted)
      (fun value -> test (observed control client server value))
  )

let with_auxiliary (control:Handshake.controller{not KEX.client_offers_hybrid}) (value:sample)
  : D.dist Handshake.outcome =
  D.map (fun seeds -> observed control (fst seeds) (snd seeds) value) (Entropy.independent 32 32)

let model (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) : D.dist Handshake.outcome =
  D.bind (run policy history) (with_auxiliary control)

let expectation (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller) (test:Handshake.outcome -> Tot real)
  : Lemma (D.expect (Factor.model policy history control) test == D.expect (model policy history control) test)
  =
  D.expect_bind (Entropy.independent 32 32)
    (fun (client,server) -> Factor.with_seeds policy history control client server) test;
  FStar.Classical.forall_intro (fun seeds -> with_seeds policy history control (fst seeds) (snd seeds) test);
  D.expect_ext (Entropy.independent 32 32)
    (fun seeds -> D.expect ((fun (client,server) -> Factor.with_seeds policy history control client server) seeds) test)
    (fun seeds -> D.expect (run policy history) (fun value -> test (observed control (fst seeds) (snd seeds) value)));
  Exchange.exchange (Entropy.independent 32 32) (run policy history)
    (fun seeds value -> test (observed control (fst seeds) (snd seeds) value));
  let one (value:sample)
    : Lemma (
        D.expect (with_auxiliary control value) test ==
        D.expect (Entropy.independent 32 32) (fun seeds -> test (observed control (fst seeds) (snd seeds) value))) =
    D.expect_map_as (Entropy.independent 32 32)
      (fun seeds -> observed control (fst seeds) (snd seeds) value) test
      (fun seeds -> test (observed control (fst seeds) (snd seeds) value)) in
  FStar.Classical.forall_intro one;
  D.expect_ext (run policy history)
    (fun value -> D.expect (Entropy.independent 32 32)
      (fun seeds -> (fun seeds value -> test (observed control (fst seeds) (snd seeds) value)) seeds value))
    (fun value -> D.expect (with_auxiliary control value) test);
  D.expect_bind (run policy history) (with_auxiliary control) test

let equivalent (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (control:Handshake.controller)
  : Lemma (D.equivalent (Factor.model policy history control) (model policy history control))
  = FStar.Classical.forall_intro (expectation policy history control)
