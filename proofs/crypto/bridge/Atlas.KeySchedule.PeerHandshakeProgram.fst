module Atlas.KeySchedule.PeerHandshakeProgram

module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module PeerStartup = Atlas.KeySchedule.PeerStartup
module RT = TLS13.Crypto.RandomTrace
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Startup = Atlas.KeySchedule.ClientStartupSampling
module ClientEntropy = Atlas.KeySchedule.ClientEntropyPrefix
module Hello = Atlas.KeySchedule.ServerHelloSampling
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Program = Atlas.KeySchedule.EntropyProgram
module Signing = Atlas.KeySchedule.Signing
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let refreshed (control:Handshake.controller) (start:Startup.outcome)
  (hello:Hello.outcome) (ready:bool) (sample:option Signing.nonce)
  : Lemma
      (requires control.start /\ start.successful /\ control.receive start == Some ready /\
        hello == Hello.observed ready hello.draw.value)
      (ensures Canonical.receipt control (Handshake.observed_after_hello control start hello sample))
  =
  let result = Handshake.observed_after_hello control start hello sample in
  FStar.Classical.exists_intro
    (fun (choice:bool & option Signing.nonce) ->
      let ready,sample = choice in
      control.receive start == Some ready /\
      hello == Hello.observed ready hello.draw.value /\
      result == Handshake.observed_after_hello control start hello sample)
    (ready,sample);
  if Some? hello.decision then ()
  else match control.flight start hello with | None -> () | Some _ -> ()

let receipt (control:Handshake.controller) (r:Public.execution)
  (initial:Initial.initial_outcome) (refresh:option Hello.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Observation.receipt control r initial refresh result)
      (ensures Canonical.receipt control result)
  =
  reveal_opaque (`%Observation.receipt) Observation.receipt;
  let sample = ID.indefinite_description_ghost (option Signing.nonce)
    (fun sample -> result == Observation.observed control initial.startup refresh sample) in
  match initial.startup with
  | None -> ()
  | Some start ->
    (match refresh with
     | None -> ()
     | Some hello ->
       let ready = ID.indefinite_description_ghost bool
         (fun ready -> control.receive start == Some ready /\
           hello == Hello.observed ready hello.draw.value) in
       refreshed control start hello ready sample)

let trace (control:Handshake.controller{not KEX.client_offers_hybrid}) (r:Public.execution)
  (initial:Initial.initial_outcome) (refresh:option Hello.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Observation.receipt control r initial refresh result)
      (ensures Program.executes (Canonical.run control)
        (L.append (Observation.startup_draws initial.startup) r.server_draws) result)
  =
  receipt control r initial refresh result;
  reveal_opaque (`%Observation.receipt) Observation.receipt;
  Canonical.trace control result

let recorded (r:Public.execution) (events:RT.trace) : prop =
  if PeerStartup.reached r then
    match r.client_steps with
    | first::_ -> exists startup. first.final_history == L.append r.history startup /\
        events == L.append startup r.server_draws
    | [] -> False
  else events == r.server_draws

let whole_history (r:Public.execution) (events:RT.trace) : prop =
  L.append r.history events == L.append r.final_history r.server_draws

let whole_history_recorded (identity secret:TLS13.Bytes.bytes) (r:Public.execution) (events:RT.trace)
  : Lemma
      (requires Public.valid identity secret r /\ whole_history r events)
      (ensures recorded r events)
  =
  let startup = ClientEntropy.actual identity secret r in
  match startup with
  | None -> FStar.List.Tot.Properties.append_injective r.history r.history events r.server_draws
  | Some start ->
    FStar.List.Tot.Properties.append_assoc r.history start.draws r.server_draws;
    FStar.List.Tot.Properties.append_injective r.history r.history events (L.append start.draws r.server_draws);
    (match r.client_steps with
     | first::_ ->
       FStar.Classical.exists_intro
         (fun startup -> first.final_history == L.append r.history startup /\
           events == L.append startup r.server_draws) start.draws
     | [] -> false_elim ())

let recorded_trace (control:Handshake.controller{not KEX.client_offers_hybrid}) (r:Public.execution)
  (initial:Initial.initial_outcome) (refresh:option Hello.outcome) (result:Handshake.outcome)
  (events:RT.trace)
  : Lemma
      (requires Observation.receipt control r initial refresh result /\
        control.start == PeerStartup.reached r /\ recorded r events)
      (ensures Program.executes (Canonical.run control) events result)
  =
  trace control r initial refresh result;
  reveal_opaque (`%Observation.receipt) Observation.receipt;
  match initial.startup with
  | None -> ()
  | Some start ->
    (match r.client_steps with
     | first::_ ->
       let startup = ID.indefinite_description_ghost RT.trace
         (fun startup -> first.final_history == L.append r.history startup /\
           events == L.append startup r.server_draws) in
       FStar.List.Tot.Properties.append_injective r.history r.history start.draws startup
     | [] -> false_elim ())
