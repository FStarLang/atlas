module Atlas.KeySchedule.PairedHandshakeMixture

open FStar.Real

module A = Atlas.KeySchedule.PublicHandshakeAdversary
module F = Atlas.KeySchedule.PairedHandshakeFrontend
module Mixture = Atlas.KeySchedule.PublicHandshakeMixture
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module Check = TLS.Check
module Serialize = Atlas.KeySchedule.HelloSerializer
module Transcript = Atlas.KeySchedule.Transcript
module G = SSProve.Game
module D = SSProve.Distribution
module C = TLS13.Crypto.Spec
module Entropy = Atlas.KeySchedule.Entropy

noeq type observer = {
  serialize: Serialize.serializer;
  select: Aux.sample -> Tot F.selection;
  test: F.observation -> Tot bool
}

let valid (o:observer) : prop =
  forall value. F.valid o.serialize (o.select value)

let driver (o:observer) (value:Aux.sample) : A.driver =
  F.driver o.serialize (o.select value) value.rest.signing o.test

let observation (p:P.primitives) (x:X.functions) (o:observer) (value:Aux.sample)
  (seeds:C.x25519_private & C.x25519_private) : F.observation =
  F.real_output p x o.serialize value.rest.signing
    (o.select value (x.public (fst seeds)) (x.public (snd seeds))) (fst seeds) (snd seeds)

let observations (p:P.primitives) (x:X.functions) (o:observer)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) : D.dist F.observation =
  D.bind (Aux.run policy history) (fun value -> D.map (observation p x o value) (Entropy.independent 32 32))

let model (p:P.primitives) (x:X.functions) (o:observer)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) =
  Mixture.family_model p x (driver o) policy history

let ideal (p:P.primitives) (parse:Check.transcript) (x:X.functions)
  (limit:nat) (o:observer) (on_win:bool)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) =
  Mixture.family_ideal p parse x limit (driver o) on_win policy history

let assumptions (p:P.primitives) (parse:Check.transcript) (x:X.functions)
  (limit:nat) (o:observer) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real) : prop =
  Mixture.family_assumptions p parse x limit (driver o) on_win preprocess
    entry sodh xtr xpd hash endpoint_hash early output_cost

val equivalent (p:P.primitives) (x:X.functions) (o:observer)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  : Lemma (D.equivalent (D.map o.test (observations p x o policy history)) (model p x o policy history))

val normalized (p:P.primitives) (x:X.functions) (o:observer)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  : Lemma (D.mass (observations p x o policy history) == 1.0R)

val security (p:P.primitives) (parse:Check.transcript{Transcript.agrees 16762 parse})
  (x:X.functions{X.realizes x}) (limit:nat{32 <= limit})
  (o:observer{valid o}) (on_win:bool)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires assumptions p parse x limit o on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures G.indistinguishable
        (model p x o policy history) (ideal p parse x limit o on_win policy history) (fun b -> b)
        (Mixture.cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost))

val observation_security (p:P.primitives) (parse:Check.transcript{Transcript.agrees 16762 parse})
  (x:X.functions{X.realizes x}) (limit:nat{32 <= limit})
  (o:observer{valid o}) (on_win:bool)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires assumptions p parse x limit o on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures
        G.gap_le (D.probability (observations p x o policy history) o.test)
          (D.probability (ideal p parse x limit o on_win policy history) (fun b -> b))
          (Mixture.cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost) /\
        D.mass (observations p x o policy history) == 1.0R)
