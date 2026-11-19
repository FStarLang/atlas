module Atlas.KeySchedule.PairedHandshakeNative

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Startup = Atlas.KeySchedule.PeerStartup
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Native = Atlas.KeySchedule.PeerHandshakeProgram
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Paired = Atlas.KeySchedule.PairedHandshakeProgram
module Plans = Atlas.KeySchedule.PairedHandshakePlans
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Client = Atlas.KeySchedule.ClientStartupHandshake
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Send = Atlas.KeySchedule.ClientHelloSendReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Sample = Atlas.KeySchedule.HelloSampling
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Read = Atlas.KeySchedule.ReadReplay
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module History = Common.TCP.History
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let matches (r:Public.execution) (result:option Pair.observation) : prop =
  match result with
  | None -> False
  | Some output ->
    E.to_bytes output.server_sent == HT.sent B.empty r.server_steps /\
    E.to_bytes output.client_sent == CH.sent B.empty r.client_steps /\
    E.to_bytes output.client_received == CH.received B.empty r.client_steps /\
    output.client_status == (match r.client_last with | None -> r.client_status | Some inner -> inner) /\
    (output.client_status <> DS.DriverWorkflowOk ==> output.client_status == r.client_status)

let provenance (control:Handshake.controller) (r:Public.execution)
  (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Observation.receipt control r initial refresh result /\ control.start == Startup.reached r)
      (ensures Paired.client_sample result == initial.startup /\
        Client.recorded r.history (Paired.client_sample result) r.client_steps /\
        (None? (Paired.client_sample result) <==> None? r.client_last \/ r.client_fuel == 0) /\
        Canonical.receipt control result)
  =
  Native.receipt control r initial refresh result;
  reveal_opaque (`%Observation.receipt) Observation.receipt;
  let sample = ID.indefinite_description_ghost (option Signing.nonce)
    (fun sample -> result == Observation.observed control initial.startup refresh sample) in
  match initial.startup,refresh with
  | None,_ -> ()
  | Some start,None -> ()
  | Some start,Some hello ->
    if Some? hello.Refresh.decision then ()
    else match control.flight start hello with | None -> () | Some _ -> ()

private let unselected (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Atlas.KeySchedule.ClientInitialReplay.config)
  (serialize:Serialize.serializer) (next:Controller.selection)
  (start:Atlas.KeySchedule.ClientStartupSampling.outcome) (hello:Refresh.outcome)
  (selected:Sample.public_view)
  : Lemma
      (requires Sample.project x p256 config start hello == Some selected /\
        Controller.prepare p x p256 serialize config next start hello == None)
      (ensures next selected == None)
  =
  assert (start.successful /\ Metadata.metadata_ready config /\ None? hello.decision);
  let material = Refresh.successful_material hello in
  let client,key = Metadata.sampled_start x p256 config start.draws in
  assert (selected == (Sample.public_inputs client key material,key,Sample.server_share x material));
  match next selected with | None -> () | Some _ -> ()

private let empty_prefix (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  : Lemma (History.bytes_exact_prefix (E.to_bytes []) (Wire.packet hello) /\
      B.length (E.to_bytes []) < B.length (Wire.packet hello))
  =
  Atlas.KeySchedule.CleartextWire.framing (TLS13.Messages.ServerHello hello);
  Seq.lemma_eq_intro (E.to_bytes []) (Seq.slice (Wire.packet hello) 0 0)

let stopped_prefix (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Atlas.KeySchedule.ClientInitialReplay.config)
  (serialize:Serialize.serializer) (start:bool) (receive:Metadata.receive)
  (fallback:Sample.public_view) (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (family:Transport.families) (fuel:nat) (write:Write.writer) (index:nat)
  (result:Handshake.outcome) (sent:TLS.Types.bytes)
  : Lemma
      (requires Canonical.receipt
          (Controller.controller p x p256 serialize config start receive
            (Transport.select packet family fuel write index)) result /\
        not (Handshake.ServerFlight? result) /\
        Observation.sent x p256 config packet write index result == Some sent)
      (ensures (
        let selected = Paired.view x p256 config fallback result in
        let hello = Transport.message selected in
        History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello) /\
        B.length (E.to_bytes sent) < B.length (Wire.packet hello)))
  =
  let control = Controller.controller p x p256 serialize config start receive
    (Transport.select packet family fuel write index) in
  let selected = Paired.view x p256 config fallback result in
  let input,_,peer = selected in
  Atlas.KeySchedule.ServerHello.constructed input.server_random peer input.client.random input.suite;
  Atlas.KeySchedule.ServerHello.length input.server_random peer input.client.random input.suite;
  empty_prefix (Transport.message selected);
  match result with
  | Handshake.NotStarted | Handshake.ClientStopped _ -> ()
  | Handshake.ServerFlight _ _ _ -> false_elim ()
  | Handshake.ServerStopped startup hello ->
    if Some? hello.decision then ()
    else (
      let ready,sample = ID.indefinite_description_ghost (bool & option Signing.nonce)
        (fun choice ->
          let ready,sample = choice in
          control.receive startup == Some ready /\ hello == Refresh.observed ready hello.draw.value /\
          result == Handshake.observed_after_hello control startup hello sample) in
      assert (control.flight startup hello == None);
      match Sample.project x p256 config startup hello with
      | None -> false_elim ()
      | Some actual ->
        unselected p x p256 config serialize (Transport.select packet family fuel write index) startup hello actual;
        E.bytes_inverse (Wire.packet (Transport.message actual));
        E.bytes_inverse (Seq.slice (E.to_bytes (packet actual)) 0 (write index [] (packet actual)))
    )

let stopped (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not TLS13.KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config client_serialize})
  (serialize:Serialize.serializer) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (receive:Metadata.receive) (family:Transport.families) (fuel:nat) (write:Write.writer) (index:nat)
  (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Observation.receipt
          (Controller.controller p x p256 serialize r.client_config (Startup.reached r) receive
            (Transport.select packet family fuel write index)) r initial refresh result /\
        not (Handshake.ServerFlight? result) /\
        Observation.sent x p256 r.client_config packet write index result ==
          Some (E.from_bytes (HT.sent B.empty r.server_steps)) /\
        (let selected = Paired.view x p256 r.client_config fallback result in
         let plan = Plans.with_hello (base selected) packet selected in
         let sent = E.from_bytes (HT.sent B.empty r.server_steps) in
         Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\
         plan.suites == Some r.client_config.config_cipher_suites /\
         Send.policy plan.write plan.write_index (snd (L.splitAt 2 r.client_steps)) /\
         Stop.initial_policy plan sent r.client_steps))
      (ensures matches r (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
        (Some? r.client_last) fallback base packet write index result))
  =
  let control = Controller.controller p x p256 serialize r.client_config (Startup.reached r) receive
    (Transport.select packet family fuel write index) in
  provenance control r initial refresh result;
  let selected = Paired.view x p256 r.client_config fallback result in
  let plan = Plans.with_hello (base selected) packet selected in
  let sent = E.from_bytes (HT.sent B.empty r.server_steps) in
  E.bytes_inverse (HT.sent B.empty r.server_steps);
  Plans.profile (base selected) packet selected;
  stopped_prefix p x p256 r.client_config serialize (Startup.reached r) receive fallback packet
    family fuel write index result sent;
  let sampled = Stop.initial_actual x p256 r.client_config client_serialize plan sent
    (Transport.message selected) (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256)
    r.client_after r.history r.final_history r.client_fuel r.client_steps r.client_status r.client_last in
  Client.unique r.history sampled (Paired.client_sample result) r.client_steps;
  let prefix = Entry.observe x p256 r.client_config client_serialize r.client_fuel
    plan.write plan.write_index (Some? r.client_last) sampled in
  let output = Pair.observe_prefix plan sent prefix (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256) in
  assert (output.server_sent == sent);
  assert (matches r (Some output))
    by (FStar.Tactics.norm [delta_only [`%matches]; iota; zeta]; FStar.Tactics.smt ());
  assert (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
    (Some? r.client_last) fallback base packet write index result == Some output)
    by (FStar.Tactics.norm [delta_only [`%Paired.observe]; iota; zeta]; FStar.Tactics.smt ());
  match result with
  | Handshake.NotStarted | Handshake.ClientStopped _ | Handshake.ServerStopped _ _ -> ()
  | Handshake.ServerFlight _ _ _ -> false_elim ()
