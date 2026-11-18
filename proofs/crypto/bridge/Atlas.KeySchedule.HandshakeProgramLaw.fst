module Atlas.KeySchedule.HandshakeProgramLaw

open FStar.Real

module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Random = Atlas.KeySchedule.RandomTrace
module Program = Atlas.KeySchedule.EntropyProgram
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Hello = Atlas.KeySchedule.ServerHelloSampling
module Flight = Atlas.KeySchedule.ServerFlightSampling
module PostHello = Atlas.KeySchedule.ServerPostHello
module D = SSProve.Distribution
module Factor = Atlas.KeySchedule.EntropyFactor
module Signing = Atlas.KeySchedule.Signing
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let flight (rng:Random.source) (history:RT.trace) (input:Handshake.flight_input)
  (test:Flight.outcome -> Tot real)
  : Lemma (
      D.expect (PostHello.run_application rng history input.family input.fuel input.write input.index
        input.initial input.hello input.traffic) test ==
      (if Canonical.signing input then
        D.expect (rng history 32) (fun sample ->
          test (PostHello.observed_application input.family input.fuel input.write input.index
            input.initial input.hello input.traffic sample))
       else test (PostHello.observed_application input.family input.fuel input.write input.index
         input.initial input.hello input.traffic None)))
  =
  let installed result = test (PostHello.with_application input.fuel (PostHello.with_installations 2 result)) in
  D.expect_map (PostHello.run rng history input.family input.fuel input.write input.index
    input.initial input.hello input.traffic) (PostHello.with_application input.fuel) test;
  assert (PostHello.run_application rng history input.family input.fuel input.write input.index
    input.initial input.hello input.traffic ==
    D.map (PostHello.with_application input.fuel)
      (PostHello.run rng history input.family input.fuel input.write input.index
        input.initial input.hello input.traffic)) by (FStar.Tactics.trefl ());
  if input.fuel <= 2 then ()
  else (
    assert (PostHello.run rng history input.family input.fuel input.write input.index
      input.initial input.hello input.traffic ==
      D.map (PostHello.with_installations 2)
        (Flight.run rng history input.family (PostHello.protected_budget input.fuel) input.write
          (input.index+2) input.initial input.hello input.traffic));
    D.expect_map_as (Flight.run rng history input.family (PostHello.protected_budget input.fuel) input.write
      (input.index+2) input.initial input.hello input.traffic) (PostHello.with_installations 2)
      (fun result -> test (PostHello.with_application input.fuel result)) installed;
    assert (D.expect (PostHello.run_application rng history input.family input.fuel input.write input.index
      input.initial input.hello input.traffic) test ==
      D.expect (Flight.run rng history input.family (PostHello.protected_budget input.fuel) input.write
        (input.index+2) input.initial input.hello input.traffic) installed);
    match Flight.prepare input.family (PostHello.protected_budget input.fuel) input.write
      (input.index+2) input.initial input.hello input.traffic with
    | Flight.Stopped _ -> ()
    | Flight.Signing first ->
      assert (Canonical.signing input);
      assert (Flight.run rng history input.family (PostHello.protected_budget input.fuel) input.write
        (input.index+2) input.initial input.hello input.traffic ==
        Flight.sample_after rng history input.family (PostHello.protected_budget input.fuel) input.write
          (input.index+2) input.hello input.traffic first);
      assert (Flight.sample_after rng history input.family (PostHello.protected_budget input.fuel) input.write
          (input.index+2) input.hello input.traffic first ==
        D.map (Flight.signed input.family (PostHello.protected_budget input.fuel) input.write
          (input.index+2) input.hello input.traffic first) (rng history 32))
        by (FStar.Tactics.trefl ());
      D.expect_map_as (rng history 32)
        (Flight.signed input.family (PostHello.protected_budget input.fuel) input.write
          (input.index+2) input.hello input.traffic first)
        installed (fun sample ->
          test (PostHello.observed_application input.family input.fuel input.write input.index
            input.initial input.hello input.traffic sample))
  )

let after_hello (rng:Random.source) (history:RT.trace) (control:Handshake.controller)
  (start:Startup.outcome) (hello:Hello.outcome) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Canonical.after_hello control start hello) rng
        (L.append history [hello.draw])) test ==
      D.expect (Handshake.after_hello rng history control start hello) test)
  =
  if Some? hello.decision then ()
  else match control.flight start hello with
  | None -> ()
  | Some input ->
    let next = L.append history [hello.draw] in
    let finish result = test (Handshake.ServerFlight start hello result) in
    flight rng next input finish;
    D.expect_map_as (PostHello.run_application rng next input.family input.fuel input.write input.index
      input.initial input.hello input.traffic) (Handshake.ServerFlight start hello) test finish;
    assert (Handshake.after_hello rng history control start hello ==
      D.map (Handshake.ServerFlight start hello)
        (PostHello.run_application rng next input.family input.fuel input.write input.index
          input.initial input.hello input.traffic));
    if Canonical.signing input then (
      assert (Canonical.after_hello control start hello ==
        Program.sample 32 (Handshake.observed_after_hello control start hello));
      Program.sample_expectation rng next 32 (Handshake.observed_after_hello control start hello) test;
      D.expect_ext (rng next 32)
        (fun sample -> test (Handshake.observed_after_hello control start hello sample))
        (fun sample -> finish (PostHello.observed_application input.family input.fuel input.write input.index
          input.initial input.hello input.traffic sample))
    )

let after_client (rng:Random.source) (history:RT.trace) (control:Handshake.controller)
  (start:Startup.outcome) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Canonical.after_client control start) rng
        (L.append history start.draws)) test ==
      D.expect (Handshake.after_client rng history control start) test)
  =
  if not start.successful then ()
  else match control.receive start with
  | None -> ()
  | Some ready ->
    let next = L.append history start.draws in
    let expected hello = D.expect (Handshake.after_hello rng next control start hello) test in
    Program.call rng next 128 (Canonical.refreshed control start ready) test;
    FStar.Classical.forall_intro (fun value -> after_hello rng next control start (Hello.observed ready value) test);
    D.expect_ext (rng next 128)
      (fun value -> D.expect (Program.run (Canonical.refreshed control start ready value) rng
        (L.append next [{RT.width=128; RT.value=value}])) test)
      (fun value -> expected (Hello.observed ready value));
    assert (Hello.run rng next ready == D.map (Hello.observed ready) (rng next 128))
      by (FStar.Tactics.trefl ());
    D.expect_map_as (rng next 128) (Hello.observed ready) expected
      (fun value -> expected (Hello.observed ready value));
    D.expect_bind (Hello.run rng next ready) (Handshake.after_hello rng next control start) test

unfold let after = Startup.after_classical_draw

private let after_three (rng:Random.source) (history:RT.trace)
  (control:Handshake.controller{not KEX.client_offers_hybrid})
  (random own auxiliary:Program.response 32) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Canonical.auxiliary control random own auxiliary) rng
        (after (after (after history random) own) auxiliary)) test ==
      D.expect (Handshake.after_client rng history control
        (Startup.observed (Startup.classical_samples random own auxiliary))) test)
  =
  let first : RT.event = {RT.width=32; RT.value=random} in
  let second : RT.event = {RT.width=32; RT.value=own} in
  let third : RT.event = {RT.width=32; RT.value=auxiliary} in
  FStar.List.Tot.Properties.append_assoc history [first] [second];
  FStar.List.Tot.Properties.append_assoc history [first;second] [third];
  assert (L.append [first;second] [third] == [first;second;third]) by (FStar.Tactics.trefl ());
  assert (after (after (after history random) own) auxiliary ==
    L.append history [first;second;third]);
  after_client rng history control (Startup.observed (Startup.classical_samples random own auxiliary)) test

private let auxiliary (rng:Random.source) (history:RT.trace)
  (control:Handshake.controller{not KEX.client_offers_hybrid})
  (random own:Program.response 32) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Canonical.own control random own) rng
        (after (after history random) own)) test ==
      D.expect (rng (after (after history random) own) 32) (fun auxiliary ->
        D.expect (Handshake.after_client rng history control
          (Startup.observed (Startup.classical_samples random own auxiliary))) test))
  =
  let next = after (after history random) own in
  Program.call rng next 32 (Canonical.auxiliary control random own) test;
  FStar.Classical.forall_intro (fun value -> after_three rng history control random own value test);
  D.expect_ext (rng next 32)
    (fun value -> D.expect (Program.run (Canonical.auxiliary control random own value) rng
      (L.append next [{RT.width=32; RT.value=value}])) test)
    (fun value -> D.expect (Handshake.after_client rng history control
      (Startup.observed (Startup.classical_samples random own value))) test)

private let own (rng:Random.source) (history:RT.trace)
  (control:Handshake.controller{not KEX.client_offers_hybrid})
  (random:Program.response 32) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Canonical.random control random) rng (after history random)) test ==
      D.expect (rng (after history random) 32) (fun own ->
        D.expect (rng (after (after history random) own) 32) (fun auxiliary ->
          D.expect (Handshake.after_client rng history control
            (Startup.observed (Startup.classical_samples random own auxiliary))) test)))
  =
  let next = after history random in
  Program.call rng next 32 (Canonical.own control random) test;
  FStar.Classical.forall_intro (fun value -> auxiliary rng history control random value test);
  D.expect_ext (rng next 32)
    (fun value -> D.expect (Program.run (Canonical.own control random value) rng
      (L.append next [{RT.width=32; RT.value=value}])) test)
    (fun own -> D.expect (rng (after (after history random) own) 32) (fun auxiliary ->
      D.expect (Handshake.after_client rng history control
        (Startup.observed (Startup.classical_samples random own auxiliary))) test))

let expectation (rng:Random.source) (history:RT.trace)
  (control:Handshake.controller{not KEX.client_offers_hybrid}) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Canonical.run control) rng history) test ==
      D.expect (Handshake.run rng history control) test)
  =
  if control.start then (
    Program.call rng history 32 (Canonical.random control) test;
    FStar.Classical.forall_intro (fun value -> own rng history control value test);
    D.expect_ext (rng history 32)
      (fun value -> D.expect (Program.run (Canonical.random control value) rng
        (L.append history [{RT.width=32; RT.value=value}])) test)
      (fun random -> D.expect (rng (after history random) 32) (fun own ->
        D.expect (rng (after (after history random) own) 32) (fun auxiliary ->
          D.expect (Handshake.after_client rng history control
            (Startup.observed (Startup.classical_samples random own auxiliary))) test)));
    Startup.classical_expectation rng history
      (fun start -> D.expect (Handshake.after_client rng history control start) test);
    D.expect_bind (Startup.run rng history) (Handshake.after_client rng history control) test
  )

let equivalent (rng:Random.source) (history:RT.trace)
  (control:Handshake.controller{not KEX.client_offers_hybrid})
  : Lemma (D.equivalent (Program.run (Canonical.run control) rng history) (Handshake.run rng history control))
  = FStar.Classical.forall_intro (expectation rng history control)

private let unsigned (input:Handshake.flight_input) (sample:option Signing.nonce)
  : Lemma
      (requires not (Canonical.signing input))
      (ensures
        PostHello.observed_application input.family input.fuel input.write input.index
          input.initial input.hello input.traffic sample ==
        PostHello.observed_application input.family input.fuel input.write input.index
          input.initial input.hello input.traffic None)
  =
  if input.fuel <= 2 then ()
  else match Flight.prepare input.family (PostHello.protected_budget input.fuel) input.write
    (input.index+2) input.initial input.hello input.traffic with
  | Flight.Stopped _ -> ()
  | Flight.Signing _ -> false_elim ()

let presample_after_hello (rng:Random.source) (history:RT.trace) (control:Handshake.controller)
  (start:Startup.outcome) (hello:Hello.outcome) (test:Handshake.outcome -> Tot real)
  : Lemma
      (requires D.mass (rng (L.append history [hello.draw]) 32) == 1.0R)
      (ensures D.expect (Handshake.after_hello rng history control start hello) test ==
        D.expect (rng (L.append history [hello.draw]) 32)
          (fun sample -> test (Handshake.observed_after_hello control start hello sample)))
  =
  let next = L.append history [hello.draw] in
  after_hello rng history control start hello test;
  if None? hello.decision && Some? (control.flight start hello) &&
      Canonical.signing (Some?.v (control.flight start hello)) then (
    Program.sample_expectation rng next 32 (Handshake.observed_after_hello control start hello) test
  ) else (
    let one (sample:option Signing.nonce)
      : Lemma (Handshake.observed_after_hello control start hello sample ==
          Handshake.observed_after_hello control start hello None) =
      if Some? hello.decision then ()
      else match control.flight start hello with
      | None -> ()
      | Some input -> unsigned input sample in
    FStar.Classical.forall_intro one;
    Factor.constant (rng next 32) (test (Handshake.observed_after_hello control start hello None));
    D.expect_ext (rng next 32)
      (fun _ -> test (Handshake.observed_after_hello control start hello None))
      (fun sample -> test (Handshake.observed_after_hello control start hello sample))
  )
