module Atlas.KeySchedule.PublicHandshakeAdversary

open FStar.Real

module A = Atlas.KeySchedule.AdaptiveFlight
module Run = Atlas.KeySchedule.AdaptiveFlightExecution
module DH = Atlas.KeySchedule.DH
module DHExecution = Atlas.KeySchedule.DHExecution
module X = Atlas.KeySchedule.X25519
module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module Schedule = Atlas.KeySchedule.NoPSKExecution
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module Entropy = Atlas.KeySchedule.Entropy
module Material = Atlas.KeySchedule.Derivations

noeq type protected = {
  hello: TLS.Types.bytes;
  observe: TLS.Secrets.secret -> TLS.Secrets.secret -> bool
}

noeq type selection =
  | Stopped: bool -> selection
  | Protected: protected -> selection

type driver = nat -> nat -> selection

let adapter (selected:protected) : A.driver = {
  A.hello=(fun _ _ -> selected.hello);
  A.flight=(fun _ -> None);
  A.finish=(fun hello _ -> hello);
  A.failed=(fun _ _ _ client server -> selected.observe client server);
  A.observe=(fun _ _ _ _ _ _ _ _ -> false)
}

let dispatch (d:driver) (client server:nat) : Atlas.KeySchedule.Adaptive.code =
  match d client server with
  | Stopped result -> O.Ret result
  | Protected selected -> A.combine_schedule (adapter selected) client server

let server_generation (d:driver) (client:nat) : Atlas.KeySchedule.Adaptive.code =
  O.Call (Core.Generate DH.group_id) (dispatch d client)

let program (d:driver) : Atlas.KeySchedule.Adaptive.code =
  O.Call (Core.Generate DH.group_id) (server_generation d)

let compatible (parse:Check.transcript) (d:driver) (client server:nat) : prop =
  match d client server with
  | Stopped _ -> True
  | Protected selected -> Schedule.compatible parse client server selected.hello selected.hello

let pair_compatible (parse:Check.transcript) (exchange:X.functions) (d:driver) : prop =
  forall (client server:C.x25519_private).
    compatible parse d (DH.encode (exchange.public client)) (DH.encode (exchange.public server))

let evaluate (p:P.primitives) (exchange:X.functions) (d:driver)
  (client server:C.x25519_private) : bool & B.state =
  match d (DH.encode (exchange.public client)) (DH.encode (exchange.public server)) with
  | Stopped result -> result,DHExecution.written exchange server (DHExecution.written exchange client B.initial)
  | Protected selected -> Run.pair_result p exchange (adapter selected) client server

let public_result (p:P.primitives) (exchange:X.functions) (d:driver)
  (seeds:C.x25519_private & C.x25519_private) : bool =
  fst (evaluate p exchange d (fst seeds) (snd seeds))

let model (p:P.primitives) (exchange:X.functions) (d:driver) : D.dist bool =
  D.map (public_result p exchange d) (Entropy.independent 32 32)

val protected_result (p:P.primitives) (exchange:X.functions)
  (selected:protected) (client server:C.x25519_private)
  : Lemma (
      fst (Run.pair_result p exchange (adapter selected) client server) ==
        (let keys = Material.no_psk p
          (DH.shared exchange (DH.encode client) (DH.encode (exchange.public server))) selected.hello [] in
         selected.observe keys.client_handshake keys.server_handshake))

val bounded (d:driver) : Lemma (Q.bounded (program d) 16)

val run (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (d:driver) (test:E.result (bool & B.state) -> Tot real)
  : Lemma
      (requires pair_compatible parse exchange d)
      (ensures D.expect
        (E.run (O.link (program d) (Check.implementation parse (DH.completion exchange) false 0))
          (B.step p Core.real_policy) B.initial) test ==
        D.expect (Entropy.independent 32 32) (fun (client,server) ->
          test (E.Normal (evaluate p exchange d client server))))

val observe (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (d:driver) (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (requires pair_compatible parse exchange d)
      (ensures D.expect
        (Check.observe p parse (DH.completion exchange) Core.real_policy false 0 (program d) on_win) test ==
        D.expect (model p exchange d) test)

val security (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (canonical_limit:nat) (d:driver) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires pair_compatible parse exchange d /\ 32 <= canonical_limit /\
        TLS.DPatternReduction.assumptions p parse (DH.completion exchange) 0 canonical_limit
          (program d) on_win preprocess /\
        (forall bit. TLS.RealHybrid.assumptions
          (TLS.RealHybrid.context p parse (DH.completion exchange) 0 canonical_limit (program d) on_win bit)
          entry sodh xtr xpd hash) /\
        (forall bit. TLS.EndpointReduction.assumptions
          (TLS.RealHybrid.context p parse (DH.completion exchange) 0 canonical_limit (program d) on_win bit)
          endpoint_hash early output_cost))
      (ensures SSProve.Game.indistinguishable
        (model p exchange d)
        (TLS.OutputSimulator.observe p (DH.completion exchange) 0 canonical_limit parse (program d) on_win)
        (fun b -> b)
        ((TLS.DPatternReduction.cost preprocess +.
          TLS.RealHybrid.chain_cost canonical_limit entry sodh xtr xpd hash) +.
          (endpoint_hash +. (early +. output_cost))))
