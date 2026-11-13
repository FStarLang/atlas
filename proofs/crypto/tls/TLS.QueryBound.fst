module TLS.QueryBound

module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Shape = TLS.CoreShape
module S = TLS.StateInvariant
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module Q = SSProve.QueryBound
module Check = TLS.Check
module Mapping = TLS.Mapping
module Cost = TLS.MappingCost

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let implementation (p:C.primitives) (policy:B.policy)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (q:Core.request) (index:nat) (s:B.state)
  : Lemma
      (requires S.invariant index s)
      (ensures Hoare.wp (Core.implementation dh randomize_dh max_level q)
        (B.step p policy) (Q.post S.invariant (index+1)) s)
  = Shape.implementation p policy index dh randomize_dh max_level q s;
    FStar.Classical.forall_intro (fun (value:Core.response q) ->
      FStar.Classical.forall_intro (fun (next:B.state{Shape.post (index+1) q value next}) ->
        Shape.post_invariant (index+1) q value next));
    Hoare.consequence (Core.implementation dh randomize_dh max_level q) (B.step p policy)
      (Shape.post (index+1) q) (Q.post S.invariant (index+1)) s

let run (#a:Type0) (p:C.primitives) (policy:B.policy)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (program:O.code Core.request Core.response a) (budget index:nat) (s:B.state)
  : Lemma
      (requires Q.bounded program budget /\ S.invariant index s)
      (ensures D.supported
        (E.run (O.link program (Core.implementation dh randomize_dh max_level)) (B.step p policy) s)
        (Hoare.outcome (Q.post S.invariant (index+budget))))
  = Q.linked_invariant program budget index (Core.implementation dh randomize_dh max_level)
      (B.step p policy) S.invariant (fun lower upper state -> S.monotone lower upper state)
      (fun q index state -> implementation p policy dh randomize_dh max_level q index state) s;
    Hoare.sound (O.link program (Core.implementation dh randomize_dh max_level))
      (B.step p policy) (Q.post S.invariant (index+budget)) s

#push-options "--fuel 0 --ifuel 0"
let initialized (#a:Type0) (p:C.primitives) (policy:B.policy)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (program:O.code Core.request Core.response a) (budget:nat)
  : Lemma
      (requires Q.bounded program budget)
      (ensures D.supported
        (E.run (O.link program (Core.implementation dh randomize_dh max_level))
          (B.step p policy) B.initial)
        (Hoare.outcome (Q.post S.invariant budget)))
  = S.initial 0;
    run p policy dh randomize_dh max_level program budget 0 B.initial;
    let per_result (x:E.result (a & B.state){Hoare.outcome (Q.post S.invariant (0+budget)) x})
      : Lemma (Hoare.outcome (Q.post S.invariant budget) x)
      = match x with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro per_result;
    D.supported_mono
      (E.run (O.link program (Core.implementation dh randomize_dh max_level))
        (B.step p policy) B.initial)
      (Hoare.outcome (Q.post S.invariant (0+budget)))
      (Hoare.outcome (Q.post S.invariant budget))
#pop-options

let mapped (p:C.primitives) (policy:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_original_level max_canonical_level:nat)
  (a:O.code Core.request Core.response bool) (budget:nat) (on_win:bool)
  : Lemma
      (requires Q.bounded a budget)
      (ensures D.supported
        (E.run (O.link (Mapping.adversary parse max_original_level a on_win)
          (Core.implementation dh randomize_dh max_canonical_level)) (B.step p policy) B.initial)
        (Hoare.outcome (Q.post S.invariant (2*budget))))
  = Cost.mapped parse max_original_level a budget on_win;
    initialized p policy dh randomize_dh max_canonical_level
      (Mapping.adversary parse max_original_level a on_win) (2*budget)
