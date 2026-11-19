module Atlas.KeySchedule.PublicHandshakeFrontend

module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module DH = Atlas.KeySchedule.DH
module Output = Atlas.KeySchedule.HandshakePublicOutput
module Adversary = Atlas.KeySchedule.PublicHandshakeAdversary
module Serialize = Atlas.KeySchedule.HelloSerializer
module Transcript = Atlas.KeySchedule.Transcript
module Client = Atlas.KeySchedule.ClientHelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module Check = TLS.Check

type selection = C.x25519_public -> C.x25519_public -> Output.stage

let valid (serialize:Serialize.serializer) (select:selection) : prop =
  forall client server.
    match select client server with
    | Output.Stopped _ -> True
    | Output.Protected view _ ->
      (let _,left,right = view in left == client /\ right == server) /\ Serialize.realizes serialize view

let protected (serialize:Serialize.serializer) (signing:option Signing.nonce)
  (test:TLS.Types.bytes -> bool) (view:Atlas.KeySchedule.HelloSampling.public_view)
  (plan:Controller.flight_plan) : Adversary.protected = {
  Adversary.hello=serialize view;
  Adversary.observe=(fun _ traffic -> test (Output.output serialize signing (Output.Protected view plan) traffic))
}

let driver (serialize:Serialize.serializer) (select:selection)
  (signing:option Signing.nonce) (test:TLS.Types.bytes -> bool) : Adversary.driver =
  fun client server ->
    match select (DH.decode client) (DH.decode server) with
    | Output.Stopped sent -> Adversary.Stopped (test sent)
    | Output.Protected view plan ->
      Adversary.Protected (protected serialize signing test view plan)

val prepared (p256:Client.p256_public_function) (config:CS.connection_config)
  (serialize:Serialize.serializer{Serialize.agrees config serialize})
  (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat) (value:Aux.sample)
  : Lemma (valid serialize (Output.prepare p256 config start receive select packet write index value))

val compatible (parse:Check.transcript{Transcript.agrees 16762 parse}) (exchange:X.functions)
  (serialize:Serialize.serializer) (select:selection{valid serialize select})
  (signing:option Signing.nonce) (test:TLS.Types.bytes -> bool)
  : Lemma (Adversary.pair_compatible parse exchange (driver serialize select signing test))

val correspondence (p:P.primitives) (exchange:X.functions)
  (serialize:Serialize.serializer) (select:selection)
  (signing:option Signing.nonce) (test:TLS.Types.bytes -> bool)
  (client server:C.x25519_private)
  : Lemma (
      Adversary.public_result p exchange (driver serialize select signing test) (client,server) ==
      test (Output.real_output p exchange serialize signing
        (select (exchange.public client) (exchange.public server)) client server))
