module Atlas.KeySchedule.HandshakeSampling

open FStar.Real

module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Hello = Atlas.KeySchedule.ServerHelloSampling
module Flight = Atlas.KeySchedule.ServerFlightSampling
module PostHello = Atlas.KeySchedule.ServerPostHello
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type flight_input = {
  family: Flight.family;
  fuel: nat;
  write: Write.writer;
  index: nat;
  initial: TLS.Types.bytes;
  hello: TLS.Types.bytes;
  traffic: TLS.Secrets.secret;
}

noeq type controller = {
  start: bool;
  receive: Startup.outcome -> option bool;
  flight: Startup.outcome -> Hello.outcome -> option flight_input;
}

type outcome =
  | NotStarted
  | ClientStopped: startup:Startup.outcome -> outcome
  | ServerStopped: startup:Startup.outcome -> hello:Hello.outcome -> outcome
  | ServerFlight: startup:Startup.outcome -> hello:Hello.outcome -> flight:Flight.outcome -> outcome

let draws (result:outcome) : RT.trace =
  match result with
  | NotStarted -> []
  | ClientStopped startup -> startup.draws
  | ServerStopped startup hello -> L.append startup.draws [hello.draw]
  | ServerFlight startup hello flight -> L.append startup.draws (hello.draw::flight.draws)

let after_hello (rng:Random.source) (history:RT.trace) (control:controller)
  (startup:Startup.outcome) (hello:Hello.outcome) : D.dist outcome =
  if Some? hello.decision then D.Return (ServerStopped startup hello)
  else match control.flight startup hello with
  | None -> D.Return (ServerStopped startup hello)
  | Some input ->
    D.map (ServerFlight startup hello)
      (PostHello.run_application rng (L.append history [hello.draw]) input.family input.fuel input.write input.index
        input.initial input.hello input.traffic)

let observed_after_hello (control:controller) (startup:Startup.outcome)
  (hello:Hello.outcome) (sample:option Signing.nonce) : outcome =
  if Some? hello.decision then ServerStopped startup hello
  else match control.flight startup hello with
  | None -> ServerStopped startup hello
  | Some input ->
    ServerFlight startup hello
      (PostHello.observed_application input.family input.fuel input.write input.index
        input.initial input.hello input.traffic sample)

private let installation_distribution (rng:Random.source) (history:RT.trace)
  (input:flight_input{input.fuel <= 2})
  : Lemma (
      PostHello.run_application rng history input.family input.fuel input.write input.index
        input.initial input.hello input.traffic ==
      D.Return (PostHello.stopped input.fuel input.initial))
  =
  assert (PostHello.run_application rng history input.family input.fuel input.write input.index
      input.initial input.hello input.traffic ==
    D.Return (PostHello.stopped input.fuel input.initial))
    by (FStar.Tactics.norm [delta_only [`%PostHello.run_application; `%PostHello.run;
      `%PostHello.with_application; `%PostHello.stopped; `%D.map; `%D.bind]; iota; zeta];
      FStar.Tactics.smt ())

let installation_exhausted (rng:Random.source) (history:RT.trace) (control:controller)
  (startup:Startup.outcome) (hello:Hello.outcome) (input:flight_input)
  : Lemma
      (requires None? hello.decision /\ control.flight startup hello == Some input /\ input.fuel <= 2)
      (ensures D.equivalent (after_hello rng history control startup hello)
        (D.Return (ServerFlight startup hello (PostHello.stopped input.fuel input.initial))))
  =
  installation_distribution rng (L.append history [hello.draw]) input;
  let law (test:outcome -> Tot real)
    : Lemma (D.expect (after_hello rng history control startup hello) test ==
        test (ServerFlight startup hello (PostHello.stopped input.fuel input.initial))) =
    D.expect_map (D.Return (PostHello.stopped input.fuel input.initial))
      (ServerFlight startup hello) test in
  FStar.Classical.forall_intro law

let after_client (rng:Random.source) (history:RT.trace) (control:controller)
  (startup:Startup.outcome) : D.dist outcome =
  if not startup.successful then D.Return (ClientStopped startup)
  else match control.receive startup with
  | None -> D.Return (ClientStopped startup)
  | Some ready ->
    let next = L.append history startup.draws in
    D.bind (Hello.run rng next ready) (after_hello rng next control startup)

let run (rng:Random.source) (history:RT.trace) (control:controller) : D.dist outcome =
  if not control.start then D.Return NotStarted
  else D.bind (Startup.run rng history) (after_client rng history control)

let after_hello_refines (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (control:controller) (startup:Startup.outcome) (hello:Hello.outcome)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (after_hello rng history control startup hello)
        (after_hello (Random.ideal_source policy) history control startup hello))
  =
  if Some? hello.decision then ()
  else match control.flight startup hello with
  | None -> ()
  | Some input ->
    let next = L.append history [hello.draw] in
    PostHello.run_application_refines rng policy next input.family input.fuel input.write input.index
      input.initial input.hello input.traffic;
    let law (test:outcome -> Tot real)
      : Lemma (D.expect (after_hello rng history control startup hello) test ==
          D.expect (after_hello (Random.ideal_source policy) history control startup hello) test) =
      D.expect_map (PostHello.run_application rng next input.family input.fuel input.write input.index
        input.initial input.hello input.traffic) (ServerFlight startup hello) test;
      D.expect_map (PostHello.run_application (Random.ideal_source policy) next input.family input.fuel input.write input.index
        input.initial input.hello input.traffic) (ServerFlight startup hello) test in
    FStar.Classical.forall_intro law

let after_client_refines (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (control:controller) (startup:Startup.outcome)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (after_client rng history control startup)
        (after_client (Random.ideal_source policy) history control startup))
  =
  if not startup.successful then ()
  else match control.receive startup with
  | None -> ()
  | Some ready ->
    let next = L.append history startup.draws in
    Hello.run_refines rng policy next ready;
    FStar.Classical.forall_intro (fun hello -> after_hello_refines rng policy next control startup hello);
    let law (test:outcome -> Tot real)
      : Lemma (D.expect (after_client rng history control startup) test ==
          D.expect (after_client (Random.ideal_source policy) history control startup) test) =
      D.bind_congr (Hello.run rng next ready) (Hello.run (Random.ideal_source policy) next ready)
        (after_hello rng next control startup) (after_hello (Random.ideal_source policy) next control startup) test in
    FStar.Classical.forall_intro law

let run_refines (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace) (control:controller)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (run rng history control) (run (Random.ideal_source policy) history control))
  =
  if control.start then (
    Startup.run_refines rng policy history;
    FStar.Classical.forall_intro (fun startup -> after_client_refines rng policy history control startup);
    let law (test:outcome -> Tot real)
      : Lemma (D.expect (run rng history control) test ==
          D.expect (run (Random.ideal_source policy) history control) test) =
      D.bind_congr (Startup.run rng history) (Startup.run (Random.ideal_source policy) history)
        (after_client rng history control) (after_client (Random.ideal_source policy) history control) test in
    FStar.Classical.forall_intro law
  )

let after_hello_normalized (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (control:controller) (startup:Startup.outcome) (hello:Hello.outcome)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (after_hello rng history control startup hello) == 1.0R)
  =
  if Some? hello.decision then ()
  else match control.flight startup hello with
  | None -> ()
  | Some input ->
    let next = L.append history [hello.draw] in
    PostHello.run_application_normalized rng policy next input.family input.fuel input.write input.index
      input.initial input.hello input.traffic;
    D.expect_map (PostHello.run_application rng next input.family input.fuel input.write input.index
      input.initial input.hello input.traffic) (ServerFlight startup hello) (fun _ -> 1.0R)

let after_client_normalized (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (control:controller) (startup:Startup.outcome)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (after_client rng history control startup) == 1.0R)
  =
  if not startup.successful then ()
  else match control.receive startup with
  | None -> ()
  | Some ready ->
    let next = L.append history startup.draws in
    FStar.Classical.forall_intro (fun hello -> after_hello_normalized rng policy next control startup hello);
    D.expect_bind (Hello.run rng next ready) (after_hello rng next control startup) (fun _ -> 1.0R);
    D.expect_ext (Hello.run rng next ready)
      (fun hello -> D.mass (after_hello rng next control startup hello)) (fun _ -> 1.0R);
    Hello.run_normalized rng policy next ready

let run_normalized (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace) (control:controller)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run rng history control) == 1.0R)
  =
  if control.start then (
    FStar.Classical.forall_intro (fun startup -> after_client_normalized rng policy history control startup);
    D.expect_bind (Startup.run rng history) (after_client rng history control) (fun _ -> 1.0R);
    D.expect_ext (Startup.run rng history)
      (fun startup -> D.mass (after_client rng history control startup)) (fun _ -> 1.0R);
    Startup.run_normalized rng policy history
  )
