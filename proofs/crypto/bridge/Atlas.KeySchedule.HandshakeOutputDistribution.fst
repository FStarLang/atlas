module Atlas.KeySchedule.HandshakeOutputDistribution

open FStar.Real

module CS = TLS13.Spec.StateMachine
module KEX = TLS13.KEX
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module Client = Atlas.KeySchedule.ClientHelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Write = Atlas.KeySchedule.WriteReplay
module Output = Atlas.KeySchedule.HandshakePublicOutput
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Mixture = Atlas.KeySchedule.PublicHandshakeMixture
module Factor = Atlas.KeySchedule.HandshakeSeedFactor
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module A = Atlas.KeySchedule.PublicHandshakeAdversary
module F = Atlas.KeySchedule.PublicHandshakeFrontend
module Entropy = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let valid p256 config serialize start receive select packet write index test =
  FStar.Classical.forall_intro (fun value ->
    F.prepared p256 config serialize start receive select packet write index value)

private let one (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (config:CS.connection_config{not KEX.client_offers_hybrid})
  (serialize:Serialize.serializer) (start:bool) (receive:Client.receive) (select:Controller.selection)
  (packet:Transport.serializer) (write:Write.writer) (index:nat)
  (test:option TLS.Types.bytes -> Tot bool) (value:Aux.sample) (measure:bool -> Tot real)
  : Lemma (
      let control = Controller.controller p x p256 serialize config start receive select in
      let o = observer p256 config serialize start receive select packet write index test in
      D.expect (Aux.with_auxiliary control value)
        (fun result -> measure (event x p256 config packet write index test result)) ==
      D.expect (A.model p x (Mixture.driver o value)) measure)
  =
  let control = Controller.controller p x p256 serialize config start receive select in
  let o = observer p256 config serialize start receive select packet write index test in
  let point (seeds:TLS13.Crypto.Spec.x25519_private & TLS13.Crypto.Spec.x25519_private)
    : Lemma (
        event x p256 config packet write index test (Aux.observed control (fst seeds) (snd seeds) value) ==
        A.public_result p x (Mixture.driver o value) seeds) =
    Output.correspondence p x p256 config serialize start receive select packet write index value
      (fst seeds) (snd seeds);
    F.correspondence p x serialize
      (Output.prepare p256 config start receive select packet write index value)
      value.rest.signing (fun sent -> test (Some sent)) (fst seeds) (snd seeds) in
  FStar.Classical.forall_intro point;
  assert (Aux.with_auxiliary control value ==
    D.map (fun seeds -> Aux.observed control (fst seeds) (snd seeds) value) (Entropy.independent 32 32))
    by (FStar.Tactics.trefl ());
  assert (A.model p x (Mixture.driver o value) ==
    D.map (A.public_result p x (Mixture.driver o value)) (Entropy.independent 32 32))
    by (FStar.Tactics.trefl ());
  D.expect_map_as (Entropy.independent 32 32)
    (fun seeds -> Aux.observed control (fst seeds) (snd seeds) value)
    (fun result -> measure (event x p256 config packet write index test result))
    (fun seeds -> measure (A.public_result p x (Mixture.driver o value) seeds));
  D.expect_map (Entropy.independent 32 32) (A.public_result p x (Mixture.driver o value)) measure

let equivalent p x p256 config serialize start receive select packet write index test policy history =
  let control = Controller.controller p x p256 serialize config start receive select in
  let o = observer p256 config serialize start receive select packet write index test in
  let law (measure:bool -> Tot real)
    : Lemma (
        D.expect (D.map (event x p256 config packet write index test) (Factor.model policy history control)) measure ==
        D.expect (Mixture.model p x o policy history) measure) =
    D.expect_map (Factor.model policy history control) (event x p256 config packet write index test) measure;
    Aux.expectation policy history control (fun result -> measure (event x p256 config packet write index test result));
    D.expect_bind (Aux.run policy history) (Aux.with_auxiliary control)
      (fun result -> measure (event x p256 config packet write index test result));
    FStar.Classical.forall_intro (fun value ->
      one p x p256 config serialize start receive select packet write index test value measure);
    D.expect_ext (Aux.run policy history)
      (fun value -> D.expect (Aux.with_auxiliary control value)
        (fun result -> measure (event x p256 config packet write index test result)))
      (fun value -> D.expect (A.model p x (Mixture.driver o value)) measure);
    D.expect_bind (Aux.run policy history) (fun value -> A.model p x (Mixture.driver o value)) measure in
  FStar.Classical.forall_intro law
