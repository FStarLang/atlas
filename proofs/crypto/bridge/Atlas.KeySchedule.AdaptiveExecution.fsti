module Atlas.KeySchedule.AdaptiveExecution

module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module D = SSProve.Distribution
module E = SSProve.Stopped
module A = Atlas.KeySchedule.Adaptive
module Plan = Atlas.KeySchedule.Plan
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Material = Atlas.KeySchedule.Derivations
module F = Atlas.KeySchedule.Finished

let finished (p:C.primitives) (d:A.driver) (x y:nat) (shared:SSProve.Word.word 256) : TLS.Types.bytes =
  let hello = d.hello x y in
  d.finish_transcript hello (Material.no_psk p shared hello []).server_handshake

let answer (h:H.handle) (key:K.stored) : A.answer =
  ({K.algorithm=H.algorithm h; K.value=key.value},key.honest)

val finished_material (p:C.primitives) (d:A.driver) (f:F.builder)
  (x y:nat) (shared:SSProve.Word.word 256) (before:TLS.Types.bytes)
  : Lemma
      (requires forall (key:SSProve.Word.word 256).
        d.finish_transcript (d.hello x y) key == f before key)
      (ensures
        Material.no_psk p shared (d.hello x y) (finished p d x y shared) ==
          F.material p f shared (d.hello x y) before)

val get (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (h:H.output_handle) (key:K.stored)
  : Lemma
      (requires (s.stores (H.name_of h)).keys h == Some key)
      (ensures Plan.checked_handler p parse dh (Core.GetOutput h) s ==
        D.Return (E.Normal (answer h key,s)))

val outputs (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (left right:H.output_handle) (first second:K.stored) (continue:A.answer -> A.answer -> A.code)
  : Lemma
      (requires (s.stores (H.name_of left)).keys left == Some first /\
        (s.stores (H.name_of right)).keys right == Some second)
      (ensures E.run (A.outputs left right continue) (Plan.checked_handler p parse dh) s ==
        E.run (continue (answer left first) (answer right second)) (Plan.checked_handler p parse dh) s)

val schedule (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (d:A.driver) (x y:nat) (shared:SSProve.Word.word 256)
  (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires Schedule.initial s x y shared /\
        Schedule.compatible parse x y (d.hello x y) (finished p d x y shared))
      (ensures
        (let hello = d.hello x y in
         let fin = finished p d x y shared in
         let r = Schedule.make_nodes x y hello fin in
         let m = Material.no_psk p shared hello fin in
         D.expect (E.run (A.schedule d x y) (Plan.checked_handler p parse dh) s) test ==
           test (E.Normal
             (d.observe x y hello fin m.client_handshake m.server_handshake m.client_application m.server_application,
              Plan.finish p s (Schedule.witnesses r m)))))
