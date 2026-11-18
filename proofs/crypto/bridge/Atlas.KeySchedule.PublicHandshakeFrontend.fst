module Atlas.KeySchedule.PublicHandshakeFrontend

module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module DH = Atlas.KeySchedule.DH
module Output = Atlas.KeySchedule.HandshakePublicOutput
module Inputs = Atlas.KeySchedule.HandshakePublicInputs
module Adversary = Atlas.KeySchedule.PublicHandshakeAdversary
module Run = Atlas.KeySchedule.AdaptiveFlightExecution
module Serialize = Atlas.KeySchedule.HelloSerializer
module Transcript = Atlas.KeySchedule.Transcript
module Client = Atlas.KeySchedule.ClientHelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module Check = TLS.Check
module Hello = Atlas.KeySchedule.Hellos
module Material = Atlas.KeySchedule.Derivations
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let prepared p256 config serialize start receive select packet write index value =
  let one (client server:C.x25519_public)
    : Lemma (
        match Output.prepare p256 config start receive select packet write index value client server with
        | Output.Stopped _ -> True
        | Output.Protected view _ ->
          (let _,left,right = view in left == client /\ right == server) /\ Serialize.realizes serialize view) =
    if not start then ()
    else match Inputs.receive p256 config receive value.client client with
    | None -> ()
    | Some ready ->
      (match Inputs.project p256 config value.client value.rest.server ready client server with
       | None -> ()
       | Some view ->
         assert (Client.metadata_ready config);
         assert (Serialize.canonical config view);
         match select view with | None -> () | Some _ -> ()) in
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (one client))

let compatible parse exchange serialize select signing test =
  let one (client server:C.x25519_private)
    : Lemma (Adversary.compatible parse (driver serialize select signing test)
        (DH.encode (exchange.X.public client)) (DH.encode (exchange.X.public server))) =
    DH.roundtrip (exchange.public client);
    DH.roundtrip (exchange.public server);
    match select (exchange.public client) (exchange.public server) with
    | Output.Stopped _ -> ()
    | Output.Protected view _ ->
      let input,left,right = view in
      assert (left == exchange.public client /\ right == exchange.public server);
      assert (Serialize.realizes serialize view);
      let hello = Hello.concrete input in
      Hello.bounded input left right;
      Hello.compatible 16762 parse input hello left right B.empty;
      Seq.append_empty_r (Hello.raw input left right) in
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (one client))

private let observed_key (p:P.primitives) (exchange:X.functions)
  (selected:Adversary.protected) (client server:C.x25519_private)
  : Lemma (
      fst (Run.pair_result p exchange (Adversary.adapter selected) client server) ==
      selected.observe
        (Material.no_psk p (DH.shared exchange (DH.encode client) (DH.encode (exchange.public server)))
          selected.hello []).server_handshake)
  =
  assert (fst (Run.pair_result p exchange (Adversary.adapter selected) client server) ==
      selected.observe
        (Material.no_psk p (DH.shared exchange (DH.encode client) (DH.encode (exchange.public server)))
          selected.hello []).server_handshake)
    by (FStar.Tactics.norm [delta_only [`%Run.pair_result; `%Run.evaluate; `%Run.finished;
      `%Run.layout_transcript; `%Adversary.adapter; `%Material.no_psk]; iota; zeta]; FStar.Tactics.smt ())

let correspondence p exchange serialize select signing test client server =
  DH.roundtrip (exchange.public client);
  DH.roundtrip (exchange.public server);
  match select (exchange.public client) (exchange.public server) with
  | Output.Stopped _ -> ()
  | Output.Protected view plan ->
    assert (Adversary.public_result p exchange (driver serialize select signing test) (client,server) ==
      fst (Run.pair_result p exchange (Adversary.adapter (protected serialize signing test view plan)) client server))
      by (FStar.Tactics.norm [delta_only [`%Adversary.public_result; `%Adversary.evaluate; `%driver]; iota; zeta];
        FStar.Tactics.smt ());
    observed_key p exchange (protected serialize signing test view plan) client server
