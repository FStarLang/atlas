module Atlas.KeySchedule.HandshakeOutputDistribution

module CS = TLS13.Spec.StateMachine
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module Client = Atlas.KeySchedule.ClientHelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Write = Atlas.KeySchedule.WriteReplay
module Output = Atlas.KeySchedule.HandshakePublicOutput
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Mixture = Atlas.KeySchedule.PublicHandshakeMixture
module Factor = Atlas.KeySchedule.HandshakeSeedFactor
module Random = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution

let observer (p256:Client.p256_public_function) (config:CS.connection_config)
  (serialize:Serialize.serializer) (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (test:option TLS.Types.bytes -> Tot bool) : Mixture.observer = {
  Mixture.serialize=serialize;
  Mixture.select=Output.prepare p256 config start receive select packet write index;
  Mixture.test=(fun sent -> test (Some sent))
}

let event (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (test:option TLS.Types.bytes -> Tot bool) (result:Handshake.outcome) : bool =
  test (Observation.sent x p256 config packet write index result)

val valid (p256:Client.p256_public_function) (config:CS.connection_config)
  (serialize:Serialize.serializer{Serialize.agrees config serialize})
  (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (test:option TLS.Types.bytes -> Tot bool)
  : Lemma (Mixture.valid (observer p256 config serialize start receive select packet write index test))

val equivalent (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (config:CS.connection_config{not KEX.client_offers_hybrid})
  (serialize:Serialize.serializer) (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (test:option TLS.Types.bytes -> Tot bool) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma (
      D.equivalent
        (D.map (event x p256 config packet write index test)
          (Factor.model policy history (Controller.controller p x p256 serialize config start receive select)))
        (Mixture.model p x (observer p256 config serialize start receive select packet write index test) policy history))
