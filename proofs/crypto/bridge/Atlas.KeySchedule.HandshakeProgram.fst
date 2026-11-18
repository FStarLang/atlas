module Atlas.KeySchedule.HandshakeProgram

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Handshake = Atlas.KeySchedule.HandshakeSampling
module PostHello = Atlas.KeySchedule.ServerPostHello
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module Signing = Atlas.KeySchedule.Signing
module Program = Atlas.KeySchedule.EntropyProgram
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let signing (input:Handshake.flight_input) : bool =
  if input.fuel <= 2 then false
  else Sampling.Signing? (Sampling.prepare input.family (PostHello.protected_budget input.fuel)
    input.write (input.index+2) input.initial input.hello input.traffic)

let after_hello (control:Handshake.controller) (start:Startup.outcome) (hello:Refresh.outcome)
  : Program.code Handshake.outcome =
  if Some? hello.decision then O.Ret (Handshake.ServerStopped start hello)
  else match control.flight start hello with
  | None -> O.Ret (Handshake.ServerStopped start hello)
  | Some input ->
    if signing input then Program.sample 32 (Handshake.observed_after_hello control start hello)
    else O.Ret (Handshake.observed_after_hello control start hello None)

let refreshed (control:Handshake.controller) (start:Startup.outcome) (ready:bool)
  (value:Program.response 128) : Program.code Handshake.outcome =
  after_hello control start (Refresh.observed ready value)

let after_client (control:Handshake.controller) (start:Startup.outcome) : Program.code Handshake.outcome =
  if not start.successful then O.Ret (Handshake.ClientStopped start)
  else match control.receive start with
  | None -> O.Ret (Handshake.ClientStopped start)
  | Some ready -> O.Call 128 (refreshed control start ready)

let auxiliary (control:Handshake.controller{not KEX.client_offers_hybrid})
  (random own value:Program.response 32) : Program.code Handshake.outcome =
  after_client control (Startup.observed (Startup.classical_samples random own value))

let own (control:Handshake.controller{not KEX.client_offers_hybrid})
  (random value:Program.response 32) : Program.code Handshake.outcome =
  O.Call 32 (auxiliary control random value)

let random (control:Handshake.controller{not KEX.client_offers_hybrid})
  (value:Program.response 32) : Program.code Handshake.outcome =
  O.Call 32 (own control value)

let run (control:Handshake.controller{not KEX.client_offers_hybrid}) : Program.code Handshake.outcome =
  if not control.start then O.Ret Handshake.NotStarted
  else O.Call 32 (random control)

let after_hello_sequential (control:Handshake.controller) (start:Startup.outcome) (hello:Refresh.outcome)
  : Lemma (Program.sequential (after_hello control start hello))
  =
  if Some? hello.decision then ()
  else match control.flight start hello with
  | None -> ()
  | Some input -> if signing input then () else ()

let after_client_sequential (control:Handshake.controller) (start:Startup.outcome)
  : Lemma (Program.sequential (after_client control start))
  =
  if not start.successful then ()
  else match control.receive start with
  | None -> ()
  | Some ready ->
    FStar.Classical.forall_intro (fun value -> after_hello_sequential control start (Refresh.observed ready value))

let sequential (control:Handshake.controller{not KEX.client_offers_hybrid})
  : Lemma (Program.sequential (run control))
  =
  if control.start then (
    FStar.Classical.forall_intro (fun (random:option (B.bytes_of_len 32)) ->
      FStar.Classical.forall_intro (fun (own:option (B.bytes_of_len 32)) ->
        FStar.Classical.forall_intro (fun (auxiliary:option (B.bytes_of_len 32)) ->
          after_client_sequential control (Startup.observed (Startup.classical_samples random own auxiliary)));
        Program.call_sequential 32 (auxiliary control random own));
      Program.call_sequential 32 (own control random));
    Program.call_sequential 32 (random control)
  )

let flight_draws (result:Handshake.outcome) : RT.trace =
  match result with
  | Handshake.ServerFlight _ _ flight -> flight.draws
  | _ -> []

private let flight_trace (input:Handshake.flight_input) (sample:option Signing.nonce)
  : Lemma (
      let output = PostHello.observed_application input.family input.fuel input.write input.index
        input.initial input.hello input.traffic sample in
      if signing input then output.draws == [{RT.width=32; RT.value=sample}]
      else output.draws == [] /\
        output == PostHello.observed_application input.family input.fuel input.write input.index
          input.initial input.hello input.traffic None)
  =
  if input.fuel <= 2 then ()
  else match Sampling.prepare input.family (PostHello.protected_budget input.fuel)
    input.write (input.index+2) input.initial input.hello input.traffic with
  | Sampling.Stopped _ -> ()
  | Sampling.Signing _ -> ()

let after_hello_trace (control:Handshake.controller) (start:Startup.outcome)
  (hello:Refresh.outcome) (sample:option Signing.nonce)
  : Lemma (
      let result = Handshake.observed_after_hello control start hello sample in
      Program.executes (after_hello control start hello) (flight_draws result) result)
  =
  if Some? hello.decision then ()
  else match control.flight start hello with
  | None -> ()
  | Some input ->
    flight_trace input sample;
    if signing input then () else ()

let receipt (control:Handshake.controller) (result:Handshake.outcome) : prop =
  match result with
  | Handshake.NotStarted -> not control.start
  | Handshake.ClientStopped start -> control.start /\ (not start.successful \/ control.receive start == None)
  | Handshake.ServerStopped start hello | Handshake.ServerFlight start hello _ ->
    control.start /\ start.successful /\
    (exists (choice:bool & option Signing.nonce).
      let ready,sample = choice in
      control.receive start == Some ready /\ hello == Refresh.observed ready hello.draw.value /\
      result == Handshake.observed_after_hello control start hello sample)

private let after_client_trace (control:Handshake.controller) (start:Startup.outcome)
  (result:Handshake.outcome) (suffix:RT.trace)
  : Lemma
      (requires receipt control result /\
        (match result with
         | Handshake.ClientStopped actual -> actual == start /\ suffix == []
         | Handshake.ServerStopped actual hello | Handshake.ServerFlight actual hello _ ->
           actual == start /\ suffix == hello.draw::flight_draws result
         | _ -> False))
      (ensures Program.executes (after_client control start) suffix result)
  =
  match result with
  | Handshake.ClientStopped _ ->
    if not start.successful then () else ()
  | Handshake.ServerStopped _ hello | Handshake.ServerFlight _ hello _ ->
    let ready,sample = FStar.IndefiniteDescription.indefinite_description_ghost (bool & option Signing.nonce)
      (fun (ready,sample) ->
        control.receive start == Some ready /\ hello == Refresh.observed ready hello.draw.value /\
        result == Handshake.observed_after_hello control start hello sample) in
    after_hello_trace control start hello sample
  | _ -> false_elim ()

private let triple (#a:Type0) (xs:list a{L.length xs == 3})
  : result:(a & a & a){let first,second,third = result in xs == [first;second;third]} =
  match xs with
  | first::one ->
    assert (L.length one == 2);
    (match one with
     | second::two ->
       assert (L.length two == 1);
       (match two with
        | third::rest ->
          assert (L.length rest == 0);
          (match rest with | [] -> first,second,third | _ -> false_elim ())
        | [] -> false_elim ())
     | [] -> false_elim ())
  | [] -> false_elim ()

private let startup_trace (control:Handshake.controller{not KEX.client_offers_hybrid})
  (start:Startup.outcome) (suffix:RT.trace) (result:Handshake.outcome)
  : Lemma
      (requires control.start /\ Program.executes (after_client control start) suffix result)
      (ensures Program.executes (run control) (L.append start.draws suffix) result)
  =
  assert (Startup.widths == [32;32;32])
    by (FStar.Tactics.norm [delta_only [`%Startup.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  assert (L.map (fun event -> event.RT.width) start.draws == [32;32;32]);
  assert (L.length ([32;32;32] <: list nat) == 3) by (FStar.Tactics.trefl ());
  FStar.List.Tot.Properties.map_lemma (fun event -> event.RT.width) start.draws;
  assert (L.length start.draws == 3);
  let first,second,third = triple start.draws in
    assert (L.map (fun event -> event.RT.width) [first;second;third] ==
      [first.width;second.width;third.width]) by (FStar.Tactics.trefl ());
    assert (first.width == 32 /\ second.width == 32 /\ third.width == 32);
    assert (start == Startup.observed (Startup.classical_samples first.value second.value third.value));
    Program.call_trace 32
      (auxiliary control first.value second.value)
      third.value suffix result;
    Program.call_trace 32
      (own control first.value)
      second.value (third::suffix) result;
    Program.call_trace 32
      (random control)
      first.value (second::third::suffix) result;
    assert (L.append [first;second;third] suffix == first::second::third::suffix) by (FStar.Tactics.trefl ())

let trace (control:Handshake.controller{not KEX.client_offers_hybrid}) (result:Handshake.outcome)
  : Lemma
      (requires receipt control result)
      (ensures Program.executes (run control) (Handshake.draws result) result)
  =
  match result with
  | Handshake.NotStarted -> ()
  | Handshake.ClientStopped start ->
    after_client_trace control start result [];
    FStar.List.Tot.Properties.append_l_nil start.draws;
    startup_trace control start [] result
  | Handshake.ServerStopped start hello | Handshake.ServerFlight start hello _ ->
    after_client_trace control start result (hello.draw::flight_draws result);
    startup_trace control start (hello.draw::flight_draws result) result
