module Atlas.KeySchedule.HandshakePublicOutput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module KEX = TLS13.KEX
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module E = Atlas.KeySchedule.Encoding
module P = TLS.Crypto
module Material = Atlas.KeySchedule.Derivations
module Inputs = Atlas.KeySchedule.HandshakePublicInputs
module Client = Atlas.KeySchedule.ClientHelloSampling
module ClientAux = Atlas.KeySchedule.ClientStartupAuxiliary
module ServerAux = Atlas.KeySchedule.ServerHelloAuxiliary
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module Sample = Atlas.KeySchedule.HelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module PostHello = Atlas.KeySchedule.ServerPostHello
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type stage =
  | Stopped: TLS.Types.bytes -> stage
  | Protected: Sample.public_view -> Controller.flight_plan -> stage

let prepare (p256:Client.p256_public_function) (config:CS.connection_config)
  (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (value:Aux.sample) (client server:C.x25519_public) : stage =
  if not start then Stopped []
  else match Inputs.receive p256 config receive value.client client with
  | None -> Stopped []
  | Some ready ->
    (match Inputs.project p256 config value.client value.rest.server ready client server with
     | None -> Stopped []
     | Some view ->
       (match select view with
        | None -> Stopped (Transport.run packet view write index).sent
        | Some plan -> Protected view plan))

let output (serialize:Serialize.serializer) (signing:option Signing.nonce)
  (selected:stage) (traffic:TLS.Secrets.secret) : TLS.Types.bytes =
  match selected with
  | Stopped sent -> sent
  | Protected view plan ->
    (PostHello.observed_application plan.family plan.fuel plan.write plan.index
      plan.initial (serialize view) traffic signing).output.sent

let real_output (p:P.primitives) (x:X.functions)
  (serialize:Serialize.serializer) (signing:option Signing.nonce)
  (selected:stage) (client server:C.x25519_private) : TLS.Types.bytes =
  match selected with
  | Stopped sent -> sent
  | Protected view _ ->
    let shared = DH.shared x (DH.encode client) (DH.encode (x.public server)) in
    let traffic = (Material.no_psk p shared (serialize view) []).server_handshake in
    output serialize signing selected traffic

let correspondence (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (config:CS.connection_config{not KEX.client_offers_hybrid})
  (serialize:Serialize.serializer) (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (value:Aux.sample) (client server:C.x25519_private)
  : Lemma (
      let control = Controller.controller p x p256 serialize config start receive select in
      let selected = prepare p256 config start receive select packet write index value (x.public client) (x.public server) in
      Observation.sent x p256 config packet write index (Aux.observed control client server value) ==
        Some (real_output p x serialize value.rest.signing selected client server))
  =
  let control = Controller.controller p x p256 serialize config start receive select in
  let startup = ClientAux.observed client value.client in
  Inputs.client_matches x p256 config client value.client;
  Inputs.receive_matches x p256 config receive client value.client;
  if not start then ()
  else match Inputs.receive p256 config receive value.client (x.public client) with
  | None -> ()
  | Some ready ->
    let refresh = ServerAux.observed ready server value.rest.server in
    assert (startup.successful);
    Inputs.project_matches x p256 config client server value.client value.rest.server ready;
    (match Inputs.project p256 config value.client value.rest.server ready (x.public client) (x.public server) with
     | None ->
       assert (Some? refresh.decision);
       assert (Handshake.observed_after_hello control startup refresh value.rest.signing ==
         Handshake.ServerStopped startup refresh)
     | Some view ->
       (match select view with
        | None -> Controller.unselected p x p256 serialize config select startup refresh view
        | Some plan ->
          (match value.rest.server with
           | None -> false_elim ()
           | Some (random,tail) ->
             Inputs.partition random server tail;
             X.accepts x server client;
             X.agrees x client server;
             DH.honest_shared x client server;
             let material = B.append random (B.append server tail) in
             let shared = Some?.v (x.shared server (x.public client)) in
             assert (let _,key,_ = view in key == x.public client);
             Controller.selected p x p256 serialize config select startup refresh view material shared plan;
             assert (control.flight startup refresh == Some (Controller.input p serialize view shared plan));
             assert (DH.shared x (DH.encode client) (DH.encode (x.public server)) == E.encode shared);
             assert (Aux.observed control client server value ==
               Handshake.ServerFlight startup refresh
                 (PostHello.observed_application plan.family plan.fuel plan.write plan.index
                   plan.initial (serialize view) (Controller.input p serialize view shared plan).traffic value.rest.signing));
             assert (real_output p x serialize value.rest.signing (Protected view plan) client server ==
               output serialize value.rest.signing (Protected view plan)
                 (Controller.input p serialize view shared plan).traffic))))
