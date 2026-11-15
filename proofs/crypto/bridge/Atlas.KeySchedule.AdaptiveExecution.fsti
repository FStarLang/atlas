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

val answer_value (h:H.handle) (key:K.stored)
  : Lemma ((fst (answer h key)).K.value == key.value)

val shapes (x y:nat) (hello fin:TLS.Types.bytes)
  (old:Schedule.nodes{Schedule.layout x y hello [] old})
  (r:Schedule.nodes{Schedule.layout x y hello fin r}) (m:Material.material)
  : Lemma
      (Plan.operations (Schedule.handshake_witnesses r m) == A.handshake_commands old /\
       Plan.operations (Schedule.application_witnesses r m) == A.application_commands r /\
       Schedule.witnesses r m ==
         FStar.List.Tot.append (Schedule.handshake_witnesses r m) (Schedule.application_witnesses r m) /\
       old.client_handshake == r.client_handshake /\ old.server_handshake == r.server_handshake)

val plan_then (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (entries:list Plan.entry) (ops:list Plan.legal_operation)
  (continue:unit -> A.code) (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires Plan.operations entries == ops /\ Plan.ready p s entries /\
        (forall e. FStar.List.Tot.mem e entries ==> Plan.authorized parse e.Plan.operation))
      (ensures D.expect (E.run (SSProve.Oracle.bind (Plan.program ops) continue)
        (Plan.checked_handler p parse dh) s) test ==
        D.expect (E.run (continue ()) (Plan.checked_handler p parse dh) (Plan.finish p s entries)) test)

val application (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (d:A.driver) (x y:nat) (hello fin:TLS.Types.bytes) (m:Material.material)
  (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires
        (let r = Schedule.make_nodes x y hello fin in
         let es = Schedule.application_witnesses r m in
         let next = Plan.finish p s es in
         Plan.ready p s es /\
         (forall e. FStar.List.Tot.mem e es ==> Plan.authorized parse e.Plan.operation) /\
         (next.stores TLS.Types.CAT).keys (Plan.address r.client_application) ==
           Some {K.value=m.client_application; K.honest=true} /\
         (next.stores TLS.Types.SAT).keys (Plan.address r.server_application) ==
           Some {K.value=m.server_application; K.honest=true}))
      (ensures
        (let r = Schedule.make_nodes x y hello fin in
         D.expect (E.run (A.application d x y hello fin m.client_handshake m.server_handshake)
           (Plan.checked_handler p parse dh) s) test ==
         test (E.Normal
           (d.observe x y hello fin m.client_handshake m.server_handshake m.client_application m.server_application,
            Plan.finish p s (Schedule.application_witnesses r m)))))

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
