module Atlas.KeySchedule.AdaptiveExecution

module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module Core = TLS.Core
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Plan = Atlas.KeySchedule.Plan
module A = Atlas.KeySchedule.Adaptive
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Material = Atlas.KeySchedule.Derivations
module L = FStar.List.Tot
module C = TLS.Crypto
module Check = TLS.Check
module F = Atlas.KeySchedule.Finished

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let finished_material p d f x y shared before =
  assert (finished p d x y shared == f before (F.handshake_key p shared (d.hello x y)))

let get p parse dh s h key =
  E.run_invoke (B.Get (H.name_of h) h) (B.step p Core.real_policy) s;
  assert (K.get h (s.stores (H.name_of h)) == D.Return (answer h key));
  assert (B.step p Core.real_policy (B.Get (H.name_of h) h) s ==
    D.Return (E.Normal (answer h key,s)));
  E.run_invoke (Core.GetOutput h) (Plan.handler p dh) s

let outputs p parse dh s left right first second continue =
  get p parse dh s left first;
  get p parse dh s right second;
  E.call_normal #Core.request #bool #B.state #Core.response (Core.GetOutput left)
    (fun value -> O.Call (Core.GetOutput right) (continue value))
    (Plan.checked_handler p parse dh) s s (answer left first);
  E.call_normal #Core.request #bool #B.state #Core.response (Core.GetOutput right) (continue (answer left first))
    (Plan.checked_handler p parse dh) s s (answer right second)

let outputs_return (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (left right:H.output_handle) (first second:K.stored) (observe:A.answer -> A.answer -> bool)
  : Lemma
      (requires (s.stores (H.name_of left)).keys left == Some first /\
        (s.stores (H.name_of right)).keys right == Some second)
      (ensures E.run (A.outputs left right (fun a b -> O.Ret (observe a b)))
        (Plan.checked_handler p parse dh) s ==
        D.Return (E.Normal (observe (answer left first) (answer right second),s))) =
  outputs p parse dh s left right first second (fun a b -> O.Ret (observe a b))

let answer_value (h:H.handle) (key:K.stored)
  : Lemma ((fst (answer h key)).K.value == key.value) =
  assert ((fst (answer h key)).K.value == key.value) by (FStar.Tactics.trefl ())

let shapes x y hello fin
  (old:Schedule.nodes{Schedule.layout x y hello [] old})
  (r:Schedule.nodes{Schedule.layout x y hello fin r}) (m:Material.material)
  : Lemma
      (Plan.operations (Schedule.handshake_witnesses r m) == A.handshake_commands old /\
       Plan.operations (Schedule.application_witnesses r m) == A.application_commands r /\
       Schedule.witnesses r m ==
         L.append (Schedule.handshake_witnesses r m) (Schedule.application_witnesses r m) /\
       old.client_handshake == r.client_handshake /\ old.server_handshake == r.server_handshake) =
  assert (A.handshake_commands old == A.handshake_commands r)
    by (FStar.Tactics.norm [delta_only [`%A.handshake_commands]; iota; zeta]; FStar.Tactics.smt ());
  assert (Plan.operations (Schedule.handshake_witnesses r m) == A.handshake_commands r /\
    Plan.operations (Schedule.application_witnesses r m) == A.application_commands r /\
    Schedule.witnesses r m ==
      L.append (Schedule.handshake_witnesses r m) (Schedule.application_witnesses r m))
    by (FStar.Tactics.norm [delta_only [`%Plan.operations; `%Schedule.handshake_witnesses;
      `%Schedule.application_witnesses; `%Schedule.witnesses; `%A.handshake_commands;
      `%A.application_commands; `%L.splitAt; `%L.map; `%L.append; `%fst; `%snd]; iota; zeta; primops])

let plan_then (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (entries:list Plan.entry) (ops:list Plan.legal_operation)
  (continue:unit -> A.code) (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires Plan.operations entries == ops /\ Plan.ready p s entries /\
        (forall e. L.mem e entries ==> Plan.authorized parse e.Plan.operation))
      (ensures D.expect (E.run (O.bind (Plan.program ops) continue) (Plan.checked_handler p parse dh) s) test ==
        D.expect (E.run (continue ()) (Plan.checked_handler p parse dh) (Plan.finish p s entries)) test) =
  Plan.run_checked p parse dh s entries;
  E.run_bind (Plan.program ops) continue (Plan.checked_handler p parse dh) s test

let application (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (d:A.driver) (x y:nat) (hello fin:TLS.Types.bytes) (m:Material.material)
  (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires
        (let r = Schedule.make_nodes x y hello fin in
         let es = Schedule.application_witnesses r m in
         let next = Plan.finish p s es in
         Plan.ready p s es /\
         (forall e. L.mem e es ==> Plan.authorized parse e.Plan.operation) /\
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
            Plan.finish p s (Schedule.application_witnesses r m))))) =
  let r = Schedule.make_nodes x y hello fin in
  let es = Schedule.application_witnesses r m in
  let next = Plan.finish p s es in
  shapes x y hello fin (Schedule.make_nodes x y hello []) r m;
  outputs_return p parse dh next (Plan.address r.client_application) (Plan.address r.server_application)
    {K.value=m.client_application; K.honest=true} {K.value=m.server_application; K.honest=true}
    (fun client server -> d.observe x y hello fin m.client_handshake m.server_handshake
      (fst client).K.value (fst server).K.value);
  assert (A.application_outputs d x y hello fin m.client_handshake m.server_handshake r () ==
    A.outputs (Plan.address r.client_application) (Plan.address r.server_application)
      (fun a b -> O.Ret ((fun (client:A.answer) (server:A.answer) ->
        d.observe x y hello fin m.client_handshake m.server_handshake
          (fst client).K.value (fst server).K.value) a b)))
    by (FStar.Tactics.trefl ());
  answer_value (Plan.address r.client_application) {K.value=m.client_application; K.honest=true};
  answer_value (Plan.address r.server_application) {K.value=m.server_application; K.honest=true};
  assert (E.run (A.application_outputs d x y hello fin m.client_handshake m.server_handshake r ())
    (Plan.checked_handler p parse dh) next ==
      D.Return (E.Normal
        (d.observe x y hello fin m.client_handshake m.server_handshake m.client_application m.server_application,next)));
  plan_then p parse dh s es (A.application_commands r)
    (A.application_outputs d x y hello fin m.client_handshake m.server_handshake r) test

let schedule p parse dh s d x y shared test =
  let hello = d.A.hello x y in
  let fin = finished p d x y shared in
  let old = Schedule.make_nodes x y hello [] in
  let r = Schedule.make_nodes x y hello fin in
  let m = Material.no_psk p shared hello fin in
  let first = Schedule.handshake_witnesses r m in
  let second = Schedule.application_witnesses r m in
  let middle = Plan.finish p s first in
  Schedule.materialized p s x y shared hello fin r;
  Schedule.authorized parse x y hello fin r;
  Schedule.commands_match r m;
  shapes x y hello fin old r m;
  FStar.List.Tot.Properties.append_mem_forall first second;
  let each (e:Plan.entry) : Lemma
      (L.mem e first \/ L.mem e second ==> Plan.authorized parse e.operation) =
    if L.mem e first || L.mem e second then
      Plan.operation_member e (Schedule.witnesses r m) in
  FStar.Classical.forall_intro each;
  assert (m.server_handshake == (Material.no_psk p shared hello []).server_handshake)
    by (FStar.Tactics.norm [delta_only [`%Material.no_psk]; iota; zeta]; FStar.Tactics.smt ());
  assert (fin == d.finish_transcript hello m.server_handshake);
  application p parse dh middle d x y hello fin m test;
  outputs p parse dh middle (Plan.address old.client_handshake) (Plan.address old.server_handshake)
    {K.value=m.client_handshake; K.honest=true} {K.value=m.server_handshake; K.honest=true}
    (fun client server ->
      A.application d x y hello (d.finish_transcript hello (fst server).K.value)
        (fst client).K.value (fst server).K.value);
  plan_then p parse dh s first (A.handshake_commands old) (A.handshake_outputs d x y hello old) test
