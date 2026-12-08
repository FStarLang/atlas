module Atlas.KeySchedule.HandshakeProgramOffer

(* [HandshakeProgram.run] for both builds: the client startup draws are
   [ClientStartupOffer.program], followed by [HandshakeProgram.after_client]. *)

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Offer = Atlas.KeySchedule.ClientStartupOffer
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Signing = Atlas.KeySchedule.Signing
module Old = Atlas.KeySchedule.HandshakeProgram
module Program = Atlas.KeySchedule.EntropyProgram
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let run (control:Handshake.controller) : Program.code Handshake.outcome =
  if not control.start then O.Ret Handshake.NotStarted
  else Offer.program (Old.after_client control)

let sequential (control:Handshake.controller)
  : Lemma (Program.sequential (run control))
  =
  if control.start then (
    FStar.Classical.forall_intro (Old.after_client_sequential control);
    Offer.program_sequential (Old.after_client control)
  )

private let after_client_trace (control:Handshake.controller) (start:Startup.outcome)
  (result:Handshake.outcome) (suffix:RT.trace)
  : Lemma
      (requires Old.receipt control result /\
        (match result with
         | Handshake.ClientStopped actual -> actual == start /\ suffix == []
         | Handshake.ServerStopped actual hello | Handshake.ServerFlight actual hello _ ->
           actual == start /\ suffix == hello.draw::Old.flight_draws result
         | _ -> False))
      (ensures Program.executes (Old.after_client control start) suffix result)
  =
  match result with
  | Handshake.ClientStopped _ ->
    if not start.successful then () else ()
  | Handshake.ServerStopped _ hello | Handshake.ServerFlight _ hello _ ->
    let ready,sample = FStar.IndefiniteDescription.indefinite_description_ghost (bool & option Signing.nonce)
      (fun (ready,sample) ->
        control.receive start == Some ready /\ hello == Refresh.observed ready hello.draw.value /\
        result == Handshake.observed_after_hello control start hello sample) in
    Old.after_hello_trace control start hello sample
  | _ -> false_elim ()

private let startup_trace (control:Handshake.controller)
  (start:Startup.outcome) (suffix:RT.trace) (result:Handshake.outcome)
  : Lemma
      (requires control.start /\ Program.executes (Old.after_client control start) suffix result)
      (ensures Program.executes (run control) (L.append start.draws suffix) result)
  =
  let (r,o,x,hy) = Offer.decompose start.draws in
  assert (start == Startup.observed (Offer.samples r o x hy));
  Offer.program_trace (Old.after_client control) r o x hy suffix result

let trace (control:Handshake.controller) (result:Handshake.outcome)
  : Lemma
      (requires Old.receipt control result)
      (ensures Program.executes (run control) (Handshake.draws result) result)
  =
  match result with
  | Handshake.NotStarted -> ()
  | Handshake.ClientStopped start ->
    after_client_trace control start result [];
    FStar.List.Tot.Properties.append_l_nil start.draws;
    startup_trace control start [] result
  | Handshake.ServerStopped start hello | Handshake.ServerFlight start hello _ ->
    after_client_trace control start result (hello.draw::Old.flight_draws result);
    startup_trace control start (hello.draw::Old.flight_draws result) result
