module Atlas.KeySchedule.PairedHandshakeProgram

open FStar.Real

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module ClientAuxiliary = Atlas.KeySchedule.ClientStartupAuxiliary
module ServerAuxiliary = Atlas.KeySchedule.ServerHelloAuxiliary
module Auxiliary = Atlas.KeySchedule.HandshakeAuxiliary
module Inputs = Atlas.KeySchedule.HandshakePublicInputs
module Sample = Atlas.KeySchedule.HelloSampling
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Server = Atlas.KeySchedule.HandshakePublicOutput
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Write = Atlas.KeySchedule.WriteReplay
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Plans = Atlas.KeySchedule.PairedHandshakePlans
module Mixture = Atlas.KeySchedule.PairedHandshakeMixture
module Public = Atlas.KeySchedule.ClientPublicPrefix
module Material = Atlas.KeySchedule.Derivations
module Receiving = Atlas.KeySchedule.ClientStartupReceiving
module Replay = Atlas.KeySchedule.PairedStartupReplay
module PostHello = Atlas.KeySchedule.ServerPostHello
module KEX = TLS13.KEX
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Program = Atlas.KeySchedule.EntropyProgram
module Map = Atlas.KeySchedule.EntropyObservation
module Law = Atlas.KeySchedule.HandshakeProgramLaw
module Factor = Atlas.KeySchedule.HandshakeSeedFactor
module Entropy = Atlas.KeySchedule.Entropy
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module D = SSProve.Distribution
module Exchange = Atlas.KeySchedule.EntropyFactor
module Check = TLS.Check
module Transcript = Atlas.KeySchedule.Transcript
module Cost = Atlas.KeySchedule.PublicHandshakeMixture
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let client_sample (result:Handshake.outcome) : option Startup.outcome =
  match result with
  | Handshake.NotStarted -> None
  | Handshake.ClientStopped start | Handshake.ServerStopped start _ | Handshake.ServerFlight start _ _ -> Some start

let view (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (fallback:Sample.public_view) (result:Handshake.outcome) : Sample.public_view =
  match result with
  | Handshake.NotStarted | Handshake.ClientStopped _ -> fallback
  | Handshake.ServerStopped start hello | Handshake.ServerFlight start hello _ ->
    (match Sample.project x p256 config start hello with | None -> fallback | Some selected -> selected)

let material (p:P.primitives) (x:X.functions) (config:Initial.config)
  (serialize:Serialize.serializer) (start:Startup.outcome{start.successful}) (selected:Sample.public_view)
  : Material.material =
  let _,own,_ = Metadata.seeds start.draws in
  let _,_,peer = selected in
  Material.no_psk p (DH.shared x (DH.encode own) (DH.encode peer)) (serialize selected) []

let observe (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fuel:nat) (connected:bool) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (write:Write.writer) (index:nat) (result:Handshake.outcome) : option Pair.observation =
  let selected = view x p256 config fallback result in
  let plan = Plans.with_hello (base selected) packet selected in
  let prefix = Entry.observe x p256 config client_serialize fuel plan.write plan.write_index connected (client_sample result) in
  match Observation.sent x p256 config packet write index result with
  | None -> None
  | Some sent ->
    (match result with
     | Handshake.ServerFlight start hello _ ->
       (match Sample.project x p256 config start hello with
        | None -> None
        | Some selected ->
          let keys = material p x config serialize start selected in
          Some (Pair.observe_prefix plan sent prefix keys.client_handshake keys.server_handshake))
     | _ ->
       Some (Pair.observe_prefix plan sent prefix (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256)))

private let material_matches (p:P.primitives) (x:X.functions) (config:Initial.config)
  (serialize:Serialize.serializer) (value:ClientAuxiliary.sample)
  (own peer:C.x25519_private) (selected:Sample.public_view)
  : Lemma
      (requires (ClientAuxiliary.observed own value).successful /\ (let _,_,key = selected in key == x.public peer))
      (ensures material p x config serialize (ClientAuxiliary.observed own value) selected ==
        Material.no_psk p (DH.shared x (DH.encode own) (DH.encode (x.public peer))) (serialize selected) [])
  =
  Replay.keys p x value own peer (serialize selected);
  reveal_opaque (`%Receiving.keys) Receiving.keys

private let flight_result (control:Handshake.controller{not KEX.client_offers_hybrid})
  (own peer:C.x25519_private) (value:Auxiliary.sample) (ready:bool) (input:Handshake.flight_input)
  : Lemma
      (requires control.start /\
        (let startup = ClientAuxiliary.observed own value.client in
         let hello = ServerAuxiliary.observed ready peer value.rest.server in
         startup.successful /\ control.receive startup == Some ready /\ None? hello.decision /\
         control.flight startup hello == Some input))
      (ensures Auxiliary.observed control own peer value ==
        Handshake.ServerFlight (ClientAuxiliary.observed own value.client)
          (ServerAuxiliary.observed ready peer value.rest.server)
          (PostHello.observed_application input.family input.fuel input.write input.index
            input.initial input.hello input.traffic value.rest.signing))
  =
  assert (Auxiliary.observed control own peer value ==
    Handshake.ServerFlight (ClientAuxiliary.observed own value.client)
      (ServerAuxiliary.observed ready peer value.rest.server)
      (PostHello.observed_application input.family input.fuel input.write input.index
        input.initial input.hello input.traffic value.rest.signing))
    by (FStar.Tactics.norm [delta_only [`%Auxiliary.observed; `%Auxiliary.observed_after_client;
      `%Handshake.observed_after_hello]; iota; zeta]; FStar.Tactics.smt ())

let correspondence (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (test:Pair.observation -> Tot bool) (value:Auxiliary.sample) (own peer:C.x25519_private)
  : Lemma (
      let control = Controller.controller p x p256 serialize config (connected && fuel > 0) receive select in
      observe p x p256 config client_serialize serialize fuel connected fallback base packet write index
        (Auxiliary.observed control own peer value) ==
        Some (Mixture.observation p x (Plans.observer p256 config client_serialize serialize fuel connected
          receive fallback base packet select write index test) value (own,peer)))
  =
  let start = connected && fuel > 0 in
  let control = Controller.controller p x p256 serialize config start receive select in
  let selected = Plans.view p256 config start receive fallback value (x.public own) (x.public peer) in
  let plan = Plans.plans p256 config start receive fallback base packet value (x.public own) (x.public peer) in
  Public.correspondence x p256 config client_serialize fuel connected plan.write plan.write_index value.client own;
  Inputs.client_matches x p256 config own value.client;
  Inputs.receive_matches x p256 config receive own value.client;
  Server.correspondence p x p256 config serialize start receive select packet write index value own peer;
  if not start then ()
  else match Inputs.receive p256 config receive value.client (x.public own) with
  | None -> ()
  | Some ready ->
    let startup = ClientAuxiliary.observed own value.client in
    let hello = ServerAuxiliary.observed ready peer value.rest.server in
    Inputs.project_matches x p256 config own peer value.client value.rest.server ready;
    (match Inputs.project p256 config value.client value.rest.server ready (x.public own) (x.public peer) with
     | None -> ()
     | Some actual ->
       assert (selected == actual);
       assert (plan == Plans.with_hello (base actual) packet actual);
       (match select actual with
        | None ->
          Controller.unselected p x p256 serialize config select startup hello actual;
          assert (Auxiliary.observed control own peer value == Handshake.ServerStopped startup hello);
          assert (view x p256 config fallback (Auxiliary.observed control own peer value) == actual);
          assert (Observation.sent x p256 config packet write index
            (Auxiliary.observed control own peer value) == Some (Transport.run packet actual write index).sent)
        | Some flight ->
          (match value.rest.server with
           | None -> false_elim ()
           | Some (random,tail) ->
             Inputs.partition random peer tail;
             X.accepts x peer own;
             X.agrees x own peer;
             DH.honest_shared x own peer;
             let bytes = B.append random (B.append peer tail) in
             let shared = Some?.v (x.shared peer (x.public own)) in
             Controller.selected p x p256 serialize config select startup hello actual bytes shared flight;
             material_matches p x config serialize value.client own peer actual;
             flight_result control own peer value ready (Controller.input p serialize actual shared flight);
             assert (Handshake.ServerFlight? (Auxiliary.observed control own peer value));
             assert (view x p256 config fallback (Auxiliary.observed control own peer value) == actual);
             assert (client_sample (Auxiliary.observed control own peer value) == Some startup))))

let program (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  : Program.code (option Pair.observation) =
  let control = Controller.controller p x p256 serialize config (connected && fuel > 0) receive select in
  Map.map (Canonical.run control)
    (observe p x p256 config client_serialize serialize fuel connected fallback base packet write index)

let trace (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat) (result:Handshake.outcome)
  : Lemma
      (requires Canonical.receipt
        (Controller.controller p x p256 serialize config (connected && fuel > 0) receive select) result)
      (ensures Program.executes
        (program p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index)
        (Handshake.draws result)
        (observe p x p256 config client_serialize serialize fuel connected fallback base packet write index result))
  =
  let control = Controller.controller p x p256 serialize config (connected && fuel > 0) receive select in
  Canonical.trace control result;
  Map.trace (Canonical.run control)
    (observe p x p256 config client_serialize serialize fuel connected fallback base packet write index)
    (Handshake.draws result) result

let distribution (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (test:Pair.observation -> Tot bool)
  (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures (
        let code = program p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index in
        let observer = Plans.observer p256 config client_serialize serialize fuel connected
          receive fallback base packet select write index test in
        Program.sequential code /\
        D.equivalent (Program.run code rng history) (D.map Some (Mixture.observations p x observer policy history)) /\
        D.mass (Program.run code rng history) == 1.0R /\
        D.probability (Program.run code rng history) (fun result -> None? result) == 0.0R))
  =
  let control = Controller.controller p x p256 serialize config (connected && fuel > 0) receive select in
  let code = program p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index in
  let project = observe p x p256 config client_serialize serialize fuel connected fallback base packet write index in
  let observer = Plans.observer p256 config client_serialize serialize fuel connected
    receive fallback base packet select write index test in
  Canonical.sequential control;
  Map.sequential (Canonical.run control) project;
  Factor.equivalent rng policy history control;
  let law (measure:option Pair.observation -> Tot real)
    : Lemma (D.expect (Program.run code rng history) measure ==
        D.expect (D.map Some (Mixture.observations p x observer policy history)) measure) =
    Map.expectation (Canonical.run control) project rng history measure;
    Law.expectation rng history control (fun result -> measure (project result));
    Auxiliary.expectation policy history control (fun result -> measure (project result));
    let one (value:Auxiliary.sample)
      : Lemma (
          D.expect (Auxiliary.with_auxiliary control value) (fun result -> measure (project result)) ==
          D.expect (D.map (Mixture.observation p x observer value) (Entropy.independent 32 32))
            (fun result -> measure (Some result))) =
      FStar.Classical.forall_intro (fun (seeds:C.x25519_private & C.x25519_private) ->
        correspondence p x p256 config client_serialize serialize fuel connected receive fallback base packet
          select write index test value (fst seeds) (snd seeds));
      assert (Auxiliary.with_auxiliary control value ==
        D.map (fun seeds -> Auxiliary.observed control (fst seeds) (snd seeds) value) (Entropy.independent 32 32))
        by (FStar.Tactics.trefl ());
      D.expect_map_as (Entropy.independent 32 32)
        (fun seeds -> Auxiliary.observed control (fst seeds) (snd seeds) value)
        (fun result -> measure (project result))
        (fun seeds -> measure (Some (Mixture.observation p x observer value seeds)));
      D.expect_map (Entropy.independent 32 32) (Mixture.observation p x observer value)
        (fun result -> measure (Some result)) in
    FStar.Classical.forall_intro one;
    D.expect_bind (Auxiliary.run policy history) (Auxiliary.with_auxiliary control)
      (fun result -> measure (project result));
    D.expect_ext (Auxiliary.run policy history)
      (fun value -> D.expect (Auxiliary.with_auxiliary control value) (fun result -> measure (project result)))
      (fun value -> D.expect (D.map (Mixture.observation p x observer value) (Entropy.independent 32 32))
        (fun result -> measure (Some result)));
    D.expect_bind (Auxiliary.run policy history)
      (fun value -> D.map (Mixture.observation p x observer value) (Entropy.independent 32 32))
      (fun result -> measure (Some result));
    D.expect_map (Mixture.observations p x observer policy history) Some measure in
  FStar.Classical.forall_intro law;
  Mixture.normalized p x observer policy history;
  D.expect_map (Mixture.observations p x observer policy history) Some (fun _ -> 1.0R);
  D.expect_map (Mixture.observations p x observer policy history) Some (D.indicator (fun result -> None? result));
  Exchange.constant (Mixture.observations p x observer policy history) 0.0R

let event (test:Pair.observation -> Tot bool) (result:option Pair.observation) : bool =
  match result with | None -> false | Some observation -> test observation

private let event_probability (actual:D.dist (option Pair.observation)) (expected:D.dist Pair.observation)
  (test:Pair.observation -> Tot bool)
  : Lemma
      (requires D.equivalent actual (D.map Some expected))
      (ensures D.probability actual (event test) == D.probability expected test)
  =
  D.expect_map expected Some (D.indicator (event test));
  D.expect_ext expected (fun result -> D.indicator (event test) (Some result)) (D.indicator test)

private let transfer_security (p:P.primitives) (parse:Check.transcript{Transcript.agrees 16762 parse})
  (x:X.functions{X.realizes x}) (limit:nat{32 <= limit}) (observer:Mixture.observer{Mixture.valid observer})
  (on_win:bool) (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (actual:D.dist (option Pair.observation)) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires D.equivalent actual (D.map Some (Mixture.observations p x observer policy history)) /\
        Mixture.assumptions p parse x limit observer on_win preprocess
          entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures G.gap_le (D.probability actual (event observer.test))
        (D.probability (Mixture.ideal p parse x limit observer on_win policy history) (fun b -> b))
        (Cost.cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost))
  =
  Mixture.observation_security p parse x limit observer on_win policy history preprocess
    entry sodh xtr xpd hash endpoint_hash early output_cost;
  event_probability actual (Mixture.observations p x observer policy history) observer.test

let security (p:P.primitives) (parse:Check.transcript{Transcript.agrees 16762 parse})
  (x:X.functions{X.realizes x}) (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer{Serialize.agrees config serialize})
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (test:Pair.observation -> Tot bool) (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  (limit:nat{32 <= limit}) (on_win:bool) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires Random.per_call rng policy /\
        Mixture.assumptions p parse x limit
          (Plans.observer p256 config client_serialize serialize fuel connected
            receive fallback base packet select write index test)
          on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures (
        let code = program p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index in
        let observer = Plans.observer p256 config client_serialize serialize fuel connected
          receive fallback base packet select write index test in
        G.gap_le (D.probability (Program.run code rng history) (event test))
          (D.probability (Mixture.ideal p parse x limit observer on_win policy history) (fun b -> b))
          (Cost.cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost) /\
        Program.sequential code /\ D.mass (Program.run code rng history) == 1.0R /\
        D.probability (Program.run code rng history) (fun result -> None? result) == 0.0R))
  =
  let observer = Plans.observer p256 config client_serialize serialize fuel connected
    receive fallback base packet select write index test in
  assert (observer.test == test);
  Plans.valid p256 config client_serialize serialize fuel connected receive fallback base packet select write index test;
  distribution p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index
    test rng policy history;
  transfer_security p parse x limit observer on_win policy history
    (Program.run (program p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index)
      rng history)
    preprocess entry sodh xtr xpd hash endpoint_hash early output_cost;
  D.expect_ext
    (Program.run (program p x p256 config client_serialize serialize fuel connected receive fallback base packet select write index)
      rng history)
    (D.indicator (event observer.test)) (D.indicator (event test))
