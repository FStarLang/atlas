module TLS.MappingExtract

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module S = TLS.StateInvariant
module P = TLS.Provenance
module EV = TLS.MappingEvaluation
module MD = TLS.MappingDerived
module MS = TLS.MappingSimulation
module D = SSProve.Distribution
module G = SSProve.Game
module E = SSProve.Stopped
module O = SSProve.Oracle
module R = SSProve.Relational
module Context = SSProve.Context
module F = SSProve.Function
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat) (n:name)
  (left right:H.handle) (h:H.handle{h == H.Extract n left right}) (s:B.state)
  : Lemma
      (requires EV.unguarded policy /\ H.level h <= limit)
      (ensures MS.core_step p policy dh limit (Core.Extract n left right) s == EV.result p policy s h)
  = match H.algorithm h with
    | None -> ()
    | Some a -> EV.extract_body p policy n a left right h s

let mapped (p:C.primitives) (policy:B.policy) (dh:Core.dh) (original_limit canonical_limit:nat) (n:name)
  (left right:H.handle) (left':H.handle{H.name_of left' == H.name_of left})
  (right':H.handle{H.name_of right' == H.name_of right})
  (h:H.handle{h == H.Extract n left right}) (m:Map.table) (s:B.state)
  (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real)
  : Lemma
      (requires H.level h <= original_limit /\ m left == Some left' /\ m right == Some right')
      (ensures D.expect (MS.mapped_step p policy dh original_limit canonical_limit (Core.Extract n left right) (m,s)) test ==
        D.expect (D.bind (MS.core_step p policy dh canonical_limit (Core.Extract n left' right') s)
          (MS.remember_result m h)) test)
  = let left_eq () : Lemma (m left == Some left') = () in
    let right_eq () : Lemma (m right == Some right') = () in
    let accepted () : Lemma
      ((not (H.valid (H.Extract n left right)) || H.level (H.Extract n left right) > original_limit) == false)
      = () in
    assert (Map.implementation original_limit (Core.Extract n left right) m ==
      O.Call #Core.request #Core.response #(E.result (H.handle & Map.table))
        (Core.Extract n left' right') (fun target -> Map.remember m (H.Extract n left right) target))
      by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta];
          FStar.Tactics.l_to_r [quote left_eq; quote right_eq; quote accepted];
          FStar.Tactics.trefl ());
    F.abstract_ext (fun target -> Map.remember m (H.Extract n left right) target)
      (fun target -> Map.remember m h target);
    assert (MS.mapped_step p policy dh original_limit canonical_limit (Core.Extract n left right) (m,s) ==
      D.map Context.merge (E.run (Map.implementation original_limit (Core.Extract n left right) m)
        (MS.core_step p policy dh canonical_limit) s))
      by (FStar.Tactics.trefl ());
    assert (O.Call (Core.Extract n left' right') (fun target -> Map.remember m h target) ==
      O.bind #Core.request #Core.response #H.handle #(E.result (H.handle & Map.table))
        (O.invoke (Core.Extract n left' right')) (fun target -> Map.remember m h target))
      by (FStar.Tactics.trefl ());
    MS.remember_bind (O.invoke #Core.request #Core.response (Core.Extract n left' right'))
      (MS.core_step p policy dh canonical_limit) m h s test;
    E.run_invoke (Core.Extract n left' right') (MS.core_step p policy dh canonical_limit) s

let success (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit:nat) (n:name)
  (left right:H.handle) (left':H.handle{H.name_of left' == H.name_of left})
  (right':H.handle{H.name_of right' == H.name_of right}) (h:H.handle{h == H.Extract n left right})
  (translated:H.handle{translated == H.Extract n left' right'}) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\
        P.invariant p canonical /\ H.level h <= original_limit /\ metadata_limit+1 <= canonical_limit /\
        m left == Some left' /\ m right == Some right')
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Extract n left right) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Extract n left right) (m,canonical))
        (MD.joint p h translated m original canonical) (Simulation.related MS.related))
  = J.bounded m metadata_limit canonical h;
    S.monotone metadata_limit (metadata_limit+1) original;
    S.monotone metadata_limit (metadata_limit+1) canonical;
    MD.call p (metadata_limit+1) h translated m original canonical;
    core p Core.real_policy dh original_limit n left right h original;
    core p Map.canonical_policy dh canonical_limit n left' right' translated canonical;
    let right_marginal (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real) : Lemma
      (D.expect (D.bind (EV.result p Map.canonical_policy canonical translated) (MS.remember_result m h)) test ==
       D.expect (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit
         (Core.Extract n left right) (m,canonical)) test)
      = mapped p Map.canonical_policy dh original_limit canonical_limit n left right left' right' h m canonical test in
    FStar.Classical.forall_intro right_marginal;
    R.equivalent_marginals (EV.result p Core.real_policy original h)
      (MS.core_step p Core.real_policy dh original_limit (Core.Extract n left right) original)
      (D.bind (EV.result p Map.canonical_policy canonical translated) (MS.remember_result m h))
      (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Extract n left right) (m,canonical))
      (MD.joint p h translated m original canonical) (Simulation.related MS.related)

let joint (p:C.primitives) (original_limit:nat) (n:name) (left right:H.handle)
  (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  let h = H.Extract n left right in
  if not (H.valid h) || H.level h > original_limit then D.Abort
  else match m left,m right with
  | Some left',Some right' ->
    let translated = H.Extract n left' right' in
    if H.valid translated then MD.joint p h translated m original canonical else D.Abort
  | _ -> D.Abort

let call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit:nat) (n:name)
  (left right:H.handle) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\
        P.invariant p canonical /\ metadata_limit+1 <= canonical_limit)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Extract n left right) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Extract n left right) (m,canonical))
        (joint p original_limit n left right m original canonical) (Simulation.related MS.related))
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > original_limit then (
      MS.core_fail p Core.real_policy dh original_limit (Core.Extract n left right) original;
      MS.mapped_fail p Map.canonical_policy dh original_limit canonical_limit (Core.Extract n left right) m canonical
    ) else (
      J.shape m h;
      match m left,m right with
      | Some left',Some right' ->
        success p dh original_limit canonical_limit metadata_limit n left right left' right' h
          (H.Extract n left' right') m original canonical
      | _ ->
        core p Core.real_policy dh original_limit n left right h original;
        assert (P.expected p original h == None);
        MS.mapped_fail p Map.canonical_policy dh original_limit canonical_limit (Core.Extract n left right) m canonical
    )
