module TLS.MappingDerivedStore

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module CP = TLS.CoreProvenance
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
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let derived_shape (h:H.handle)
  : Lemma
      (requires P.derived h)
      (ensures (H.name_of h == PSK ==> H.level h > 0) /\
        not (Core.real_policy.ideal (H.name_of h) (H.level h)) /\
        not (Map.canonical_policy.ideal (H.name_of h) (H.level h)))
  = CP.derived_not_ideal Core.real_policy h;
    CP.derived_not_ideal Map.canonical_policy h

let rec allows (#n:name) (h:Log.named_handle n) (honest:bool) (value:secret) (entries:list (Log.entry n))
  : Lemma
      (requires P.derived h)
      (ensures Log.collision_action (Core.real_policy.pattern n) (H.level h) honest value entries == Log.Allow)
  = derived_shape h;
    match entries with
    | [] -> ()
    | _::rest -> allows h honest value rest

let logs (#n:name) (mapping:Log.mapping) (h:Log.named_handle n)
  (honest:bool) (value:secret) (log:Log.log n)
  : Lemma
      (requires P.derived h)
      (ensures Log.Logged? (Log.unq (Core.real_policy.pattern n) mapping h honest value log))
  = allows h honest value log.entries;
    match Log.find_mapping mapping (H.level h) honest value (L.mem value log.mapped) log.entries with
    | None | Some _ -> ()

let set (p:C.primitives) (policy:B.policy) (h:H.handle) (key:K.stored) (s:B.state)
  : D.dist (E.result (H.handle & B.state)) =
  B.step p policy (B.Set (H.name_of h) (Some (H.level h)) h key.honest
    {K.algorithm=H.algorithm h; K.value=key.value}) s

let fresh_set (p:C.primitives) (policy:B.policy) (h:H.handle) (key:K.stored) (s:B.state)
  : Lemma
      (requires not (policy.ideal (H.name_of h) (H.level h)) /\
        K.acceptable h {K.algorithm=H.algorithm h; K.value=key.value} /\
        Log.query h (s.stores (H.name_of h)).log == None)
      (ensures set p policy h key s ==
        D.map (B.lift_store s (H.name_of h))
          (K.commit (policy.pattern (H.name_of h)) (policy.mapping (H.name_of h))
            h key.honest key.value (s.stores (H.name_of h))))
  = B.set_step p policy (H.name_of h) (Some (H.level h)) h key.honest
      {K.algorithm=H.algorithm h; K.value=key.value} s

let cached_set (p:C.primitives) (policy:B.policy) (h:H.handle) (key:K.stored) (s:B.state) (target:H.handle)
  : Lemma
      (requires K.acceptable h {K.algorithm=H.algorithm h; K.value=key.value} /\
        Log.query h (s.stores (H.name_of h)).log == Some target)
      (ensures set p policy h key s == D.Return (E.Normal (target,B.replace s (H.name_of h) (s.stores (H.name_of h)))))
  = K.repeat_set (policy.ideal (H.name_of h) (H.level h)) (policy.pattern (H.name_of h))
      (policy.mapping (H.name_of h)) (Some (H.level h)) h key.honest
      {K.algorithm=H.algorithm h; K.value=key.value} (s.stores (H.name_of h)) target;
    B.set_step p policy (H.name_of h) (Some (H.level h)) h key.honest
      {K.algorithm=H.algorithm h; K.value=key.value} s

let joint (p:C.primitives) (source translated:H.handle) (key:K.stored)
  (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  D.bind (set p Core.real_policy source key original) (fun left ->
    D.map (fun right -> left,right)
      (D.bind (set p Map.canonical_policy translated key canonical) (MS.remember_result m source)))

let call (p:C.primitives) (limit:nat) (source translated:H.handle) (key:K.stored)
  (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant limit original /\ S.invariant limit canonical /\
        P.invariant p canonical /\ P.derived source /\ J.translate m source == Some translated /\
        P.expected p original source == Some key /\ H.level translated <= limit /\
        K.acceptable source {K.algorithm=H.algorithm source; K.value=key.value})
      (ensures G.joint_valid (set p Core.real_policy source key original)
        (D.bind (set p Map.canonical_policy translated key canonical) (MS.remember_result m source))
        (joint p source translated key m original canonical) (Simulation.related MS.related))
  = let n = H.name_of source in
    J.shape m source;
    derived_shape source;
    derived_shape translated;
    S.store limit original n;
    S.store limit canonical n;
    J.original_query m original canonical limit source;
    match m source with
    | Some target ->
      assert (Log.query translated (canonical.stores n).log == Some target);
      cached_set p Core.real_policy source key original source;
      cached_set p Map.canonical_policy translated key canonical target;
      U.replace_self m original canonical n;
      U.known m (B.replace original n (original.stores n)) (B.replace canonical n (canonical.stores n)) source target
    | None ->
      fresh_set p Core.real_policy source key original;
      RC.no_mapping (H.level source) key.honest key.value (L.mem key.value (original.stores n).log.mapped)
        (original.stores n).log.entries;
      allows source key.honest key.value (original.stores n).log.entries;
      logs Log.NoMap source key.honest key.value (original.stores n).log;
      match Log.unq (Core.real_policy.pattern n) Log.NoMap source key.honest key.value (original.stores n).log with
      | Log.Logged left_target left_log ->
        assert (left_target == source);
        (match Log.query translated (canonical.stores n).log with
        | Some target ->
          Log.query_name translated target (canonical.stores n).log;
          J.cached_value p m original canonical source translated target key;
          cached_set p Map.canonical_policy translated key canonical target;
          MC.cached m original canonical limit n source translated target (Core.real_policy.pattern n) key left_log;
          let left = B.replace original n (K.install (original.stores n) source source key.honest key.value left_log) in
          let per_store (other:name) : Lemma
            (left.stores other == left.stores other /\
             (B.replace canonical n (canonical.stores n)).stores other == canonical.stores other)
            = if other = n then () else B.replace_frame canonical n other (canonical.stores n) source in
          FStar.Classical.forall_intro per_store;
          U.frame (Map.put m source target) left canonical left (B.replace canonical n (canonical.stores n))
        | None ->
          fresh_set p Map.canonical_policy translated key canonical;
          logs (Map.canonical_policy.mapping n) translated key.honest key.value (canonical.stores n).log;
          match Log.unq (Core.real_policy.pattern n) (Map.canonical_policy.mapping n)
              translated key.honest key.value (canonical.stores n).log with
          | Log.Logged target right_log ->
            MC.fresh m original canonical limit n source translated target
              (Core.real_policy.pattern n) (Core.real_policy.pattern n) (Map.canonical_policy.mapping n) key left_log right_log
          | _ -> ())
      | _ -> ()
