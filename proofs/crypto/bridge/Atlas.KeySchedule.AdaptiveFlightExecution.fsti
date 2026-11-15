module Atlas.KeySchedule.AdaptiveFlightExecution

module A = Atlas.KeySchedule.AdaptiveFlight
module Bytes = TLS13.Bytes
module Encoding = Atlas.KeySchedule.Encoding
module Material = Atlas.KeySchedule.Derivations
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module P = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hello = Atlas.KeySchedule.Hellos
module Flight = Atlas.KeySchedule.ServerFlight
module Finished = Atlas.KeySchedule.Finished
module Transcript = Atlas.KeySchedule.Transcript
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module DHExecution = Atlas.KeySchedule.DHExecution
module Entropy = Atlas.KeySchedule.Entropy
module O = SSProve.Oracle

open FStar.Real

let finished (p:P.primitives) (d:A.driver) (x y:nat) (shared:SSProve.Word.word 256)
  : option TLS.Types.bytes =
  let hello = d.hello x y in
  match d.flight hello with
  | None -> None
  | Some tail ->
    let before = Encoding.from_bytes (Bytes.append (Encoding.to_bytes hello) (Encoding.to_bytes tail)) in
    Some (d.finish before (Material.no_psk p shared hello []).server_handshake)

// On failure this is only a layout for the unexecuted application nodes.
let layout_transcript (p:P.primitives) (d:A.driver) (x y:nat) (shared:SSProve.Word.word 256)
  : TLS.Types.bytes =
  match finished p d x y shared with
  | None -> d.hello x y
  | Some bytes -> bytes

let compatible (p:P.primitives) (parse:Check.transcript)
  (d:A.driver) (x y:nat) (shared:SSProve.Word.word 256) : prop =
  Schedule.compatible parse x y (d.hello x y) (layout_transcript p d x y shared)

let evaluate (p:P.primitives) (s:B.state) (d:A.driver)
  (x y:nat) (shared:SSProve.Word.word 256) : bool & B.state =
  let hello = d.hello x y in
  let fin = layout_transcript p d x y shared in
  let r = Schedule.make_nodes x y hello fin in
  let m = Material.no_psk p shared hello fin in
  match finished p d x y shared with
  | None ->
    (d.failed x y hello m.client_handshake m.server_handshake,
      Plan.finish p s (Schedule.handshake_witnesses r m))
  | Some _ ->
    (d.observe x y hello fin m.client_handshake m.server_handshake m.client_application m.server_application,
      Plan.finish p s (Schedule.witnesses r m))

let pair_compatible (p:P.primitives) (parse:Check.transcript) (exchange:X.functions) (d:A.driver) : prop =
  forall (client server:TLS13.Crypto.Spec.x25519_private).
    compatible p parse d (DH.encode (exchange.public client)) (DH.encode (exchange.public server))
      (DH.shared exchange (DH.encode client) (DH.encode (exchange.public server)))

let pair_result (p:P.primitives) (exchange:X.functions) (d:A.driver)
  (client server:TLS13.Crypto.Spec.x25519_private) : bool & B.state =
  evaluate p (DHExecution.combined exchange client server) d
    (DH.encode (exchange.public client)) (DH.encode (exchange.public server))
    (DH.shared exchange (DH.encode client) (DH.encode (exchange.public server)))

let public_result (p:P.primitives) (exchange:X.functions) (d:A.driver)
  (seeds:TLS13.Crypto.Spec.x25519_private & TLS13.Crypto.Spec.x25519_private) : bool =
  fst (pair_result p exchange d (fst seeds) (snd seeds))

let model (p:P.primitives) (exchange:X.functions) (d:A.driver) : D.dist bool =
  D.map (public_result p exchange d) (Entropy.independent 32 32)

val constructed (p:P.primitives)
  (parse:Check.transcript{Transcript.agrees (16798 + Flight.suffix_bound) parse})
  (input:Hello.public_inputs)
  (d:A.driver{Hello.realizes input d.hello /\
    Finished.realizes (16762 + Flight.suffix_bound) d.finish})
  (client server:TLS13.Crypto.Spec.x25519_public) (shared:SSProve.Word.word 256)
  : Lemma (compatible p parse d (DH.encode client) (DH.encode server) shared)

val pair_constructed (p:P.primitives) (exchange:X.functions)
  (parse:Check.transcript{Transcript.agrees (16798 + Flight.suffix_bound) parse})
  (input:Hello.public_inputs)
  (d:A.driver{Hello.realizes input d.hello /\
    Finished.realizes (16762 + Flight.suffix_bound) d.finish})
  : Lemma (pair_compatible p parse exchange d)

val schedule (p:P.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (d:A.driver) (x y:nat) (shared:SSProve.Word.word 256)
  (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires Schedule.initial s x y shared /\ compatible p parse d x y shared)
      (ensures
        D.expect (E.run (A.schedule d x y) (Plan.checked_handler p parse dh) s) test ==
          test (E.Normal (evaluate p s d x y shared)))

val run (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (d:A.driver) (test:E.result (bool & B.state) -> Tot real)
  : Lemma
      (requires pair_compatible p parse exchange d)
      (ensures D.expect
        (E.run (O.link (A.program d) (Check.implementation parse (DH.completion exchange) false 0))
          (B.step p Core.real_policy) B.initial) test ==
        D.expect (Entropy.independent 32 32) (fun (client,server) ->
          test (E.Normal (pair_result p exchange d client server))))

val observe (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (d:A.driver) (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (requires pair_compatible p parse exchange d)
      (ensures D.expect
        (Check.observe p parse (DH.completion exchange) Core.real_policy false 0 (A.program d) on_win) test ==
        D.expect (model p exchange d) test)

val security (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (canonical_limit:nat) (d:A.driver) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires pair_compatible p parse exchange d /\ 32 <= canonical_limit /\
        TLS.DPatternReduction.assumptions p parse (DH.completion exchange) 0 canonical_limit
          (A.program d) on_win preprocess /\
        (forall bit. TLS.RealHybrid.assumptions
          (TLS.RealHybrid.context p parse (DH.completion exchange) 0 canonical_limit (A.program d) on_win bit)
          entry sodh xtr xpd hash) /\
        (forall bit. TLS.EndpointReduction.assumptions
          (TLS.RealHybrid.context p parse (DH.completion exchange) 0 canonical_limit (A.program d) on_win bit)
          endpoint_hash early output_cost))
      (ensures SSProve.Game.indistinguishable
        (model p exchange d)
        (TLS.OutputSimulator.observe p (DH.completion exchange) 0 canonical_limit parse (A.program d) on_win)
        (fun b -> b)
        ((TLS.DPatternReduction.cost preprocess +.
          TLS.RealHybrid.chain_cost canonical_limit entry sodh xtr xpd hash) +.
          (endpoint_hash +. (early +. output_cost))))
