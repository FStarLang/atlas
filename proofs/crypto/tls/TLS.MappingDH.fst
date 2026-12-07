module TLS.MappingDH

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module MC = TLS.MappingCommit
module MS = TLS.MappingSimulation
module U = TLS.MappingUpdate
module S = TLS.StateInvariant
module RC = TLS.RegistrationCollision
module P = TLS.Provenance
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Simulation = SSProve.StoppedSimulation
module Context = SSProve.Context
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec z_allows (#n:name) (level:nat) (honest:bool) (value:secret) (entries:list (Log.entry n))
  : Lemma (Log.collision_action Log.Z level honest value entries == Log.Allow)
  = match entries with
    | [] -> ()
    | _::rest -> z_allows level honest value rest

let z_logs (#n:name) (mapping:Log.mapping) (h:Log.named_handle n)
  (honest:bool) (value:secret) (log:Log.log n)
  : Lemma (Log.Logged? (Log.unq Log.Z mapping h honest value log))
  = z_allows (H.level h) honest value log.entries;
    match Log.find_mapping mapping (H.level h) honest value (L.mem value log.mapped) log.entries with
    | None | Some _ -> ()

let dh_root (h:Log.named_handle DH)
  : Lemma (not (P.derived h) /\ H.level h == 0 /\ H.algorithm h == None)
  = H.public_level h;
    H.dh_untagged h;
    match h with
    | H.Extract n _ _ | H.Expand n _ _ _ -> (match n with | DH -> () | _ -> ())
    | _ -> ()

let after_x (dh:Core.dh) (x y:nat) (exponent:option nat)
  : O.code B.request B.response H.handle =
  match exponent with
  | None -> O.Fail
  | Some e ->
    O.Call (B.ReadExponent y) (fun other ->
      O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x)) {K.algorithm=None; K.value=dh.shared e y}))

let core_result (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit x y:nat) (s:B.state)
  : Lemma
      (MS.core_step p policy dh limit (Core.Combine x y) s ==
       (if dh.group x <> dh.group y then D.Abort
        else match s.exponents x with
        | None -> D.Abort
        | Some e -> B.step p policy
            (B.Set DH None (H.dh_handle x y) (Some? (s.exponents y) && dh.trusted (dh.group x)) {K.algorithm=None; K.value=dh.shared e y}) s))
  = assert (MS.core_step p policy dh limit (Core.Combine x y) s ==
      E.run (if dh.group x <> dh.group y then O.Fail else O.Call (B.ReadExponent x) (after_x dh x y))
        (B.step p policy) s)
      by (FStar.Tactics.trefl ());
    if dh.group x = dh.group y then (
      E.call_normal (B.ReadExponent x) (after_x dh x y) (B.step p policy) s s (s.exponents x);
      match s.exponents x with
      | None -> ()
      | Some e ->
        E.call_normal #B.request #H.handle #B.state #B.response (B.ReadExponent y)
          (fun (other:option nat) -> O.invoke #B.request #B.response (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
            {K.algorithm=None; K.value=dh.shared e y}))
          (B.step p policy) s s (s.exponents y);
        E.run_invoke (B.Set DH None (H.dh_handle x y) (Some? (s.exponents y) && dh.trusted (dh.group x))
          {K.algorithm=None; K.value=dh.shared e y}) (B.step p policy) s
    )

let continuation (m:Map.table) (h:H.handle) (target:H.handle)
  : O.code Core.request Core.response (E.result (H.handle & Map.table)) =
  match m h with
  | None -> Map.remember m h target
  | Some _ -> O.Ret (E.Normal (h,m))

let mapped_call (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit x y:nat) (m:Map.table) (s:B.state)
  : Lemma
      (MS.mapped_step p policy dh original_limit canonical_limit (Core.Combine x y) (m,s) ==
       D.map Context.merge (E.run (O.Call (Core.Combine x y) (continuation m (H.dh_handle x y)))
         (MS.core_step p policy dh canonical_limit) s))
  = assert (MS.mapped_step p policy dh original_limit canonical_limit (Core.Combine x y) (m,s) ==
       D.map Context.merge (E.run (O.Call (Core.Combine x y) (continuation m (H.dh_handle x y)))
         (MS.core_step p policy dh canonical_limit) s))
      by (FStar.Tactics.norm [delta_only [`%MS.mapped_step; `%Context.interpret; `%Map.implementation;
            `%continuation; `%Core.response]; iota; zeta];
          FStar.Tactics.trefl ())

let mapped_normal (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit x y:nat) (m:Map.table) (s next:B.state) (target:Log.named_handle DH)
  : Lemma
      (requires MS.core_step p policy dh canonical_limit (Core.Combine x y) s == D.Return (E.Normal (target,next)))
      (ensures MS.mapped_step p policy dh original_limit canonical_limit (Core.Combine x y) (m,s) ==
        D.Return (E.Normal (H.dh_handle x y,
          ((if Some? (m (H.dh_handle x y)) then m else Map.put m (H.dh_handle x y) target),next))))
  = mapped_call p policy dh original_limit canonical_limit x y m s;
    E.call_normal (Core.Combine x y) (continuation m (H.dh_handle x y))
      (MS.core_step p policy dh canonical_limit) s next target;
    match m (H.dh_handle x y) with | None | Some _ -> ()

let mapped_abort (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit x y:nat) (m:Map.table) (s:B.state)
  : Lemma
      (requires MS.core_step p policy dh canonical_limit (Core.Combine x y) s == D.Abort)
      (ensures MS.mapped_step p policy dh original_limit canonical_limit (Core.Combine x y) (m,s) == D.Abort)
  = mapped_call p policy dh original_limit canonical_limit x y m s

let set_joint (h:Log.named_handle DH) (honest:bool) (value:secret) (m:Map.table)
  (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  match m h with
  | Some _ ->
    D.Return (E.Normal (h,B.replace original DH (original.stores DH)),
      E.Normal (h,(m,B.replace canonical DH (canonical.stores DH))))
  | None ->
    match Log.unq Log.Z Log.NoMap h honest value (original.stores DH).log,
          Log.unq Log.Z Log.Unlimited h honest value (canonical.stores DH).log with
    | Log.Logged left_target left_log,Log.Logged right_target right_log ->
      D.Return (
        E.Normal (left_target,B.replace original DH
          (K.install (original.stores DH) h left_target honest value left_log)),
        E.Normal (h,(Map.put m h right_target,B.replace canonical DH
          (K.install (canonical.stores DH) h right_target honest value right_log))))
    | _ -> D.Abort

let fresh_set (p:C.primitives) (policy:B.policy) (h:Log.named_handle DH)
  (honest:bool) (value:secret) (s:B.state)
  : Lemma
      (requires not (policy.ideal DH 0) /\ policy.pattern DH == Log.Z /\ Log.query h (s.stores DH).log == None)
      (ensures B.step p policy (B.Set DH None h honest {K.algorithm=None; K.value=value}) s ==
        D.map (B.lift_store s DH) (K.commit Log.Z (policy.mapping DH) h honest value (s.stores DH)))
  = dh_root h;
    B.set_step p policy DH None h honest {K.algorithm=None; K.value=value} s

let cached_set (p:C.primitives) (policy:B.policy) (h:Log.named_handle DH)
  (honest:bool) (value:secret) (s:B.state) (target:H.handle)
  : Lemma
      (requires Log.query h (s.stores DH).log == Some target)
      (ensures B.step p policy (B.Set DH None h honest {K.algorithm=None; K.value=value}) s ==
        D.Return (E.Normal (target,B.replace s DH (s.stores DH))))
  = dh_root h;
    K.repeat_set (policy.ideal DH (H.level h)) (policy.pattern DH) (policy.mapping DH) None
      h honest {K.algorithm=None; K.value=value} (s.stores DH) target;
    B.set_step p policy DH None h honest {K.algorithm=None; K.value=value} s

let success (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit x y e:nat)
  (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\
        dh.group x == dh.group y /\ original.exponents x == Some e)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Combine x y) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Combine x y) (m,canonical))
        (set_joint (H.dh_handle x y) (Some? (original.exponents y) && dh.trusted (dh.group x)) (dh.shared e y) m original canonical)
        (Simulation.related MS.related))
  = let h = H.dh_handle x y in
    let honest = Some? (original.exponents y) && dh.trusted (dh.group x) in
    let value = dh.shared e y in
    dh_root h;
    S.store metadata_limit original DH;
    S.store metadata_limit canonical DH;
    J.original_query m original canonical metadata_limit h;
    J.translate_root m h;
    J.root_freshness m original canonical h;
    core_result p Core.real_policy dh original_limit x y original;
    core_result p Map.canonical_policy dh canonical_limit x y canonical;
    match m h with
    | Some target ->
      assert (Log.query h (canonical.stores DH).log == Some target);
      cached_set p Core.real_policy h honest value original h;
      cached_set p Map.canonical_policy h honest value canonical target;
      mapped_normal p Map.canonical_policy dh original_limit canonical_limit x y m canonical
        (B.replace canonical DH (canonical.stores DH)) target;
      U.replace_self m original canonical DH
    | None ->
      fresh_set p Core.real_policy h honest value original;
      fresh_set p Map.canonical_policy h honest value canonical;
      z_logs Log.NoMap h honest value (original.stores DH).log;
      z_logs Log.Unlimited h honest value (canonical.stores DH).log;
      RC.no_mapping 0 honest value (L.mem value (original.stores DH).log.mapped) (original.stores DH).log.entries;
      z_allows 0 honest value (original.stores DH).log.entries;
      match Log.unq Log.Z Log.NoMap h honest value (original.stores DH).log,
            Log.unq Log.Z Log.Unlimited h honest value (canonical.stores DH).log with
      | Log.Logged left_target left_log,Log.Logged right_target right_log ->
        assert (left_target == h);
        MC.fresh m original canonical metadata_limit DH h h right_target Log.Z Log.Z Log.Unlimited
          {K.value=value; K.honest=honest} left_log right_log;
        mapped_normal p Map.canonical_policy dh original_limit canonical_limit x y m canonical
          (B.replace canonical DH (K.install (canonical.stores DH) h right_target honest value right_log)) right_target
      | _ -> ()

let joint (dh:Core.dh) (x y:nat) (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  if dh.group x <> dh.group y then D.Abort
  else match original.exponents x with
  | None -> D.Abort
  | Some e -> set_joint (H.dh_handle x y) (Some? (original.exponents y) && dh.trusted (dh.group x)) (dh.shared e y) m original canonical

let call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit x y:nat)
  (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\ S.invariant metadata_limit canonical)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Combine x y) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Combine x y) (m,canonical))
        (joint dh x y m original canonical) (Simulation.related MS.related))
  = core_result p Core.real_policy dh original_limit x y original;
    core_result p Map.canonical_policy dh canonical_limit x y canonical;
    if dh.group x <> dh.group y then
      mapped_abort p Map.canonical_policy dh original_limit canonical_limit x y m canonical
    else match original.exponents x with
    | None -> mapped_abort p Map.canonical_policy dh original_limit canonical_limit x y m canonical
    | Some e -> success p dh original_limit canonical_limit metadata_limit x y e m original canonical
