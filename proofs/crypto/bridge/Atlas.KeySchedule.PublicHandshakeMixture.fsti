module Atlas.KeySchedule.PublicHandshakeMixture

open FStar.Real

module A = Atlas.KeySchedule.PublicHandshakeAdversary
module F = Atlas.KeySchedule.PublicHandshakeFrontend
module Aux = Atlas.KeySchedule.HandshakeAuxiliary
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = TLS.Crypto
module Check = TLS.Check
module Serialize = Atlas.KeySchedule.HelloSerializer
module Transcript = Atlas.KeySchedule.Transcript
module D = SSProve.Distribution
module G = SSProve.Game

type driver_family = Aux.sample -> Tot A.driver

let family_model (p:P.primitives) (x:X.functions) (family:driver_family)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) : D.dist bool =
  D.bind (Aux.run policy history) (fun value -> A.model p x (family value))

let family_ideal (p:P.primitives) (parse:Check.transcript) (x:X.functions)
  (limit:nat) (family:driver_family) (on_win:bool)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) : D.dist bool =
  D.bind (Aux.run policy history) (fun value ->
    TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (family value)) on_win)

let family_assumptions (p:P.primitives) (parse:Check.transcript) (x:X.functions)
  (limit:nat) (family:driver_family) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real) : prop =
  forall value.
    TLS.DPatternReduction.assumptions p parse (DH.completion x) 0 limit
      (A.program (family value)) on_win preprocess /\
    (forall bit. TLS.RealHybrid.assumptions
      (TLS.RealHybrid.context p parse (DH.completion x) 0 limit (A.program (family value)) on_win bit)
      entry sodh xtr xpd hash) /\
    (forall bit. TLS.EndpointReduction.assumptions
      (TLS.RealHybrid.context p parse (DH.completion x) 0 limit (A.program (family value)) on_win bit)
      endpoint_hash early output_cost)

noeq type observer = {
  serialize: Serialize.serializer;
  select: Aux.sample -> Tot F.selection;
  test: TLS.Types.bytes -> Tot bool
}

let valid (o:observer) : prop =
  forall value. F.valid o.serialize (o.select value)

let driver (o:observer) (value:Aux.sample) : A.driver =
  F.driver o.serialize (o.select value) value.rest.signing o.test

let model (p:P.primitives) (x:X.functions) (o:observer)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) : D.dist bool =
  D.bind (Aux.run policy history) (fun value -> A.model p x (driver o value))

let ideal (p:P.primitives) (parse:Check.transcript) (x:X.functions)
  (limit:nat) (o:observer) (on_win:bool)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid}) : D.dist bool =
  D.bind (Aux.run policy history) (fun value ->
    TLS.OutputSimulator.observe p (DH.completion x) 0 limit parse (A.program (driver o value)) on_win)

let assumptions (p:P.primitives) (parse:Check.transcript) (x:X.functions)
  (limit:nat) (o:observer) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real) : prop =
  forall value.
    TLS.DPatternReduction.assumptions p parse (DH.completion x) 0 limit
      (A.program (driver o value)) on_win preprocess /\
    (forall bit. TLS.RealHybrid.assumptions
      (TLS.RealHybrid.context p parse (DH.completion x) 0 limit (A.program (driver o value)) on_win bit)
      entry sodh xtr xpd hash) /\
    (forall bit. TLS.EndpointReduction.assumptions
      (TLS.RealHybrid.context p parse (DH.completion x) 0 limit (A.program (driver o value)) on_win bit)
      endpoint_hash early output_cost)

let cost (limit:nat) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real) : real =
  (TLS.DPatternReduction.cost preprocess +.
    TLS.RealHybrid.chain_cost limit entry sodh xtr xpd hash) +.
      (endpoint_hash +. (early +. output_cost))

val family_security (p:P.primitives) (parse:Check.transcript)
  (x:X.functions{X.realizes x}) (limit:nat{32 <= limit})
  (family:driver_family) (on_win:bool)
  (policy:Random.failure_policy) (history:RT.trace{not KEX.client_offers_hybrid})
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires (forall value. A.pair_compatible parse x (family value)) /\
        family_assumptions p parse x limit family on_win preprocess
          entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures G.indistinguishable
        (family_model p x family policy history) (family_ideal p parse x limit family on_win policy history)
        (fun b -> b) (cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost))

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
        (cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost))
