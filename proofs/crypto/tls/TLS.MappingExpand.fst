module TLS.MappingExpand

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
  (parent:H.handle) (resuming:bool) (label args:bytes)
  (h:H.handle{h == H.Expand n label parent args}) (s:B.state)
  : Lemma
      (requires EV.unguarded policy /\ Core.label n resuming == Some label /\ H.level h <= limit)
      (ensures MS.core_step p policy dh limit (Core.Expand n parent resuming args) s == EV.result p policy s h)
  = match H.algorithm h with
    | None -> ()
    | Some a -> EV.expand_body p policy n a parent label args h s

let mapped (p:C.primitives) (policy:B.policy) (dh:Core.dh) (original_limit canonical_limit:nat) (n:name)
  (parent:H.handle) (parent':H.handle{H.name_of parent' == H.name_of parent}) (resuming:bool) (label args:bytes)
  (h:H.handle{h == H.Expand n label parent args}) (m:Map.table) (s:B.state)
  (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real)
  : Lemma
      (requires Core.label n resuming == Some label /\ H.level h <= original_limit /\ m parent == Some parent')
      (ensures D.expect (MS.mapped_step p policy dh original_limit canonical_limit (Core.Expand n parent resuming args) (m,s)) test ==
        D.expect (D.bind (MS.core_step p policy dh canonical_limit (Core.Expand n parent' resuming args) s)
          (MS.remember_result m h)) test)
  = let label_eq () : Lemma (Core.label n resuming == Some label) = () in
    let parent_eq () : Lemma (m parent == Some parent') = () in
    let accepted () : Lemma
      ((not (H.valid (H.Expand n label parent args)) || H.level (H.Expand n label parent args) > original_limit) == false)
      = () in
    assert (Map.implementation original_limit (Core.Expand n parent resuming args) m ==
      O.Call #Core.request #Core.response #(E.result (H.handle & Map.table))
        (Core.Expand n parent' resuming args) (fun target -> Map.remember m (H.Expand n label parent args) target))
      by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta];
          FStar.Tactics.l_to_r [quote label_eq; quote parent_eq; quote accepted];
          FStar.Tactics.trefl ());
    F.abstract_ext (fun target -> Map.remember m (H.Expand n label parent args) target)
      (fun target -> Map.remember m h target);
    assert (MS.mapped_step p policy dh original_limit canonical_limit (Core.Expand n parent resuming args) (m,s) ==
      D.map Context.merge (E.run (Map.implementation original_limit (Core.Expand n parent resuming args) m)
        (MS.core_step p policy dh canonical_limit) s))
      by (FStar.Tactics.trefl ());
    assert (O.Call (Core.Expand n parent' resuming args) (fun target -> Map.remember m h target) ==
      O.bind #Core.request #Core.response #H.handle #(E.result (H.handle & Map.table))
        (O.invoke (Core.Expand n parent' resuming args)) (fun target -> Map.remember m h target))
      by (FStar.Tactics.trefl ());
    MS.remember_bind (O.invoke #Core.request #Core.response (Core.Expand n parent' resuming args))
      (MS.core_step p policy dh canonical_limit) m h s test;
    E.run_invoke (Core.Expand n parent' resuming args) (MS.core_step p policy dh canonical_limit) s

let success (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit:nat) (n:name)
  (parent:H.handle) (parent':H.handle{H.name_of parent' == H.name_of parent}) (resuming:bool) (label args:bytes)
  (h:H.handle{h == H.Expand n label parent args})
  (translated:H.handle{translated == H.Expand n label parent' args}) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\
        P.invariant p canonical /\ Core.label n resuming == Some label /\
        H.level h <= original_limit /\ metadata_limit+1 <= canonical_limit /\ m parent == Some parent')
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Expand n parent resuming args) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Expand n parent resuming args) (m,canonical))
        (MD.joint p h translated m original canonical) (Simulation.related MS.related))
  = J.bounded m metadata_limit canonical h;
    S.monotone metadata_limit (metadata_limit+1) original;
    S.monotone metadata_limit (metadata_limit+1) canonical;
    MD.call p (metadata_limit+1) h translated m original canonical;
    core p Core.real_policy dh original_limit n parent resuming label args h original;
    core p Map.canonical_policy dh canonical_limit n parent' resuming label args translated canonical;
    let right_marginal (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real) : Lemma
      (D.expect (D.bind (EV.result p Map.canonical_policy canonical translated) (MS.remember_result m h)) test ==
       D.expect (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit
         (Core.Expand n parent resuming args) (m,canonical)) test)
      = mapped p Map.canonical_policy dh original_limit canonical_limit n parent parent' resuming label args h m canonical test in
    FStar.Classical.forall_intro right_marginal;
    R.equivalent_marginals (EV.result p Core.real_policy original h)
      (MS.core_step p Core.real_policy dh original_limit (Core.Expand n parent resuming args) original)
      (D.bind (EV.result p Map.canonical_policy canonical translated) (MS.remember_result m h))
      (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Expand n parent resuming args) (m,canonical))
      (MD.joint p h translated m original canonical) (Simulation.related MS.related)

let joint (p:C.primitives) (original_limit:nat) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  match Core.label n resuming with
  | None -> D.Abort
  | Some label ->
    let h = H.Expand n label parent args in
    if not (H.valid h) || H.level h > original_limit then D.Abort
    else match m parent with
    | None -> D.Abort
    | Some parent' ->
      let translated = H.Expand n label parent' args in
      if H.valid translated then MD.joint p h translated m original canonical else D.Abort

let call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit:nat) (n:name)
  (parent:H.handle) (resuming:bool) (args:bytes) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\
        P.invariant p canonical /\ metadata_limit+1 <= canonical_limit)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Expand n parent resuming args) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Expand n parent resuming args) (m,canonical))
        (joint p original_limit n parent resuming args m original canonical) (Simulation.related MS.related))
  = match Core.label n resuming with
    | None ->
      MS.core_fail p Core.real_policy dh original_limit (Core.Expand n parent resuming args) original;
      MS.mapped_fail p Map.canonical_policy dh original_limit canonical_limit (Core.Expand n parent resuming args) m canonical
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > original_limit then (
        MS.core_fail p Core.real_policy dh original_limit (Core.Expand n parent resuming args) original;
        MS.mapped_fail p Map.canonical_policy dh original_limit canonical_limit (Core.Expand n parent resuming args) m canonical
      ) else (
        J.shape m h;
        match m parent with
        | Some parent' ->
          success p dh original_limit canonical_limit metadata_limit n parent parent' resuming label args h
            (H.Expand n label parent' args) m original canonical
        | None ->
          core p Core.real_policy dh original_limit n parent resuming label args h original;
          assert (P.expected p original h == None);
          MS.mapped_fail p Map.canonical_policy dh original_limit canonical_limit (Core.Expand n parent resuming args) m canonical
      )
