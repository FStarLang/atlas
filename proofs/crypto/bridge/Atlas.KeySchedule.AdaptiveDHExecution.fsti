module Atlas.KeySchedule.AdaptiveDHExecution

open FStar.Real

module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module DHExecution = Atlas.KeySchedule.DHExecution
module Entropy = Atlas.KeySchedule.Entropy
module A = Atlas.KeySchedule.Adaptive
module Execution = Atlas.KeySchedule.AdaptiveExecution
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Material = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan

let compatible (p:P.primitives) (parse:Check.transcript) (f:X.functions) (d:A.driver) : prop =
  forall (client server:C.x25519_private).
    let x = DH.encode (f.public client) in
    let y = DH.encode (f.public server) in
    let shared = DH.shared f (DH.encode client) y in
    Schedule.compatible parse x y (d.hello x y) (Execution.finished p d x y shared)

let evaluate (p:P.primitives) (f:X.functions) (d:A.driver)
  (client server:C.x25519_private) : bool & B.state =
  let x = DH.encode (f.public client) in
  let y = DH.encode (f.public server) in
  let shared = DH.shared f (DH.encode client) y in
  let hello = d.hello x y in
  let fin = Execution.finished p d x y shared in
  let r = Schedule.make_nodes x y hello fin in
  let m = Material.no_psk p shared hello fin in
  (d.observe x y hello fin m.client_handshake m.server_handshake m.client_application m.server_application,
   Plan.finish p (DHExecution.combined f client server) (Schedule.witnesses r m))

val generate (p:P.primitives) (parse:Check.transcript) (f:X.functions) (s:B.state)
  (continue:nat -> A.code) (test:E.result (bool & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (O.Call (Core.Generate DH.group_id) continue)
        (Plan.checked_handler p parse (DH.completion f)) s) test ==
       D.expect (Entropy.sample 32) (fun seed ->
         D.expect (E.run (continue (DH.encode (f.public seed)))
           (Plan.checked_handler p parse (DH.completion f)) (DHExecution.written f seed s)) test))

val run (p:P.primitives) (parse:Check.transcript) (f:X.functions{X.realizes f}) (d:A.driver)
  (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires compatible p parse f d)
      (ensures D.expect
        (E.run (O.link (A.program d) (Check.implementation parse (DH.completion f) false 0))
          (B.step p Core.real_policy) B.initial) test ==
        D.expect (Entropy.independent 32 32) (fun (client,server) ->
          test (E.Normal (evaluate p f d client server))))

let public_result (p:P.primitives) (f:X.functions) (d:A.driver)
  (seeds:C.x25519_private & C.x25519_private) : bool =
  fst (evaluate p f d (fst seeds) (snd seeds))

let model (p:P.primitives) (f:X.functions) (d:A.driver) : D.dist bool =
  D.map (public_result p f d) (Entropy.independent 32 32)

val observe (p:P.primitives) (parse:Check.transcript) (f:X.functions{X.realizes f}) (d:A.driver)
  (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (requires compatible p parse f d)
      (ensures D.expect (Check.observe p parse (DH.completion f) Core.real_policy false 0 (A.program d) on_win) test ==
        D.expect (model p f d) test)

val security (p:P.primitives) (parse:Check.transcript) (f:X.functions{X.realizes f})
  (canonical_limit:nat) (d:A.driver) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires compatible p parse f d /\ 32 <= canonical_limit /\
        TLS.DPatternReduction.assumptions p parse (DH.completion f) 0 canonical_limit (A.program d) on_win preprocess /\
        (forall bit. TLS.RealHybrid.assumptions
          (TLS.RealHybrid.context p parse (DH.completion f) 0 canonical_limit (A.program d) on_win bit)
          entry sodh xtr xpd hash) /\
        (forall bit. TLS.EndpointReduction.assumptions
          (TLS.RealHybrid.context p parse (DH.completion f) 0 canonical_limit (A.program d) on_win bit)
          endpoint_hash early output_cost))
      (ensures SSProve.Game.indistinguishable
        (model p f d)
        (TLS.OutputSimulator.observe p (DH.completion f) 0 canonical_limit parse (A.program d) on_win)
        (fun b -> b)
        ((TLS.DPatternReduction.cost preprocess +.
          TLS.RealHybrid.chain_cost canonical_limit entry sodh xtr xpd hash) +.
          (endpoint_hash +. (early +. output_cost))))
