module TLS.MappingRegistration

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
module S = TLS.StateInvariant
module Once = TLS.OnceMapping
module RC = TLS.RegistrationCollision
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Simulation = SSProve.StoppedSimulation
module R = SSProve.Relational
module O = SSProve.Oracle
module L = FStar.List.Tot
module Context = SSProve.Context
module U = TLS.MappingUpdate

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let commit_base (mapping:Log.mapping) (h:Log.named_handle PSK) (honest:bool) (value:secret) (s:B.state)
  : D.dist (E.result (H.handle & B.state)) =
  D.map (B.lift_store s PSK) (K.commit Log.A mapping h honest value (s.stores PSK))

let commit_left (h:Log.named_handle PSK) (honest:bool) (value:secret) (s:B.state)
  : D.dist (E.result (H.handle & B.state)) =
  commit_base Log.NoMap h honest value s

let commit_right (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table) (s:B.state)
  : D.dist (E.result (H.handle & (Map.table & B.state))) =
  D.bind (commit_base Log.Once h honest value s) (MS.remember_result m h)

let commit_joint (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table)
  (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  match Log.unq Log.A Log.NoMap h honest value (original.stores PSK).log,
        Log.unq Log.A Log.Once h honest value (canonical.stores PSK).log with
  | Log.Logged left_target left_log,Log.Logged right_target right_log ->
    D.Return (
      E.Normal (left_target,B.replace original PSK
        (K.install (original.stores PSK) h left_target honest value left_log)),
      E.Normal (h,(Map.put m h right_target,B.replace canonical PSK
        (K.install (canonical.stores PSK) h right_target honest value right_log))))
  | _ -> D.Abort

let no_win (mapping:Log.mapping) (s:Log.log PSK)
  (h:Log.named_handle PSK) (honest:bool) (value:secret)
  : Lemma
      (requires H.level h == 0)
      (ensures Log.unq Log.A mapping h honest value s <> Log.Won)
  = RC.action honest value s.entries;
    match Log.find_mapping mapping 0 honest value (L.mem value s.mapped) s.entries with
    | Some _ -> ()
    | None -> (match Log.collision_action Log.A 0 honest value s.entries with | Log.Allow | Log.Abort | Log.Win -> ())

let fresh_commit (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table)
  (original canonical:B.state) (limit:nat)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant limit original /\ S.invariant limit canonical /\
        Once.state_invariant canonical /\ H.level h == 0 /\ m h == None /\
        Log.query h (original.stores PSK).log == None /\ Log.query h (canonical.stores PSK).log == None /\
        K.acceptable h {K.algorithm=H.algorithm h; K.value=value})
      (ensures G.joint_valid (commit_left h honest value original) (commit_right h honest value m canonical)
        (commit_joint h honest value m original canonical) (Simulation.related MS.related))
  = S.store limit original PSK;
    S.store limit canonical PSK;
    RC.rejects_equally m original canonical limit h honest value;
    no_win Log.NoMap (original.stores PSK).log h honest value;
    no_win Log.Once (canonical.stores PSK).log h honest value;
    RC.no_mapping 0 honest value (L.mem value (original.stores PSK).log.mapped) (original.stores PSK).log.entries;
    J.psk_zero_root h;
    J.translate_root m h;
    match Log.unq Log.A Log.NoMap h honest value (original.stores PSK).log,
          Log.unq Log.A Log.Once h honest value (canonical.stores PSK).log with
    | Log.Logged left_target left_log,Log.Logged right_target right_log ->
      assert (left_target == h);
      MC.fresh m original canonical limit PSK h h right_target Log.A Log.A Log.Once
        {K.value=value; K.honest=honest} left_log right_log
    | _ -> ()

let sampled_base (mapping:Log.mapping) (h:Log.named_handle PSK) (honest:bool) (value:secret) (s:B.state)
  : D.dist (E.result (H.handle & B.state)) =
  if honest then D.bind (uniform (L.length value)) (fun fresh -> commit_base mapping h honest fresh s)
  else commit_base mapping h honest value s

let sampled_right (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table) (s:B.state)
  : D.dist (E.result (H.handle & (Map.table & B.state))) =
  if honest then D.bind (uniform (L.length value)) (fun fresh -> commit_right h honest fresh m s)
  else commit_right h honest value m s

let sampled_joint (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table)
  (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  if honest then D.bind (uniform (L.length value)) (fun fresh -> commit_joint h honest fresh m original canonical)
  else commit_joint h honest value m original canonical

let fresh_samples (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table)
  (original canonical:B.state) (limit:nat)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant limit original /\ S.invariant limit canonical /\
        Once.state_invariant canonical /\ H.level h == 0 /\ m h == None /\
        Log.query h (original.stores PSK).log == None /\ Log.query h (canonical.stores PSK).log == None /\
        K.acceptable h {K.algorithm=H.algorithm h; K.value=value})
      (ensures G.joint_valid (sampled_base Log.NoMap h honest value original) (sampled_right h honest value m canonical)
        (sampled_joint h honest value m original canonical) (Simulation.related MS.related))
  = assert (sampled_base Log.NoMap h honest value original ==
      (if honest then D.bind (uniform (L.length value)) (fun fresh -> commit_left h honest fresh original)
       else commit_left h honest value original))
      by (FStar.Tactics.trefl ());
    if honest then (
      uniform_length (L.length value);
      let per_key (fresh:secret{L.length fresh == L.length value}) : Lemma
        (G.joint_valid (commit_left h honest fresh original) (commit_right h honest fresh m canonical)
          (commit_joint h honest fresh m original canonical) (Simulation.related MS.related))
        = fresh_commit h honest fresh m original canonical limit in
      FStar.Classical.forall_intro per_key;
      D.supported_mono (uniform (L.length value)) (fun fresh -> L.length fresh == L.length value)
        (fun fresh -> G.joint_valid (commit_left h honest fresh original) (commit_right h honest fresh m canonical)
          (commit_joint h honest fresh m original canonical) (Simulation.related MS.related));
      R.supported_shared_bind (uniform (L.length value))
        (fun fresh -> commit_left h honest fresh original)
        (fun fresh -> commit_right h honest fresh m canonical)
        (fun fresh -> commit_joint h honest fresh m original canonical)
        (Simulation.related MS.related)
    ) else fresh_commit h honest value m original canonical limit

let fresh_core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (s:B.state)
  : Lemma
      (requires policy.ideal PSK 0 /\ policy.pattern PSK == Log.A /\
        K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value} /\
        Log.query (H.ApplicationPSK id a) (s.stores PSK).log == None)
      (ensures MS.core_step p policy dh limit (Core.Register id a honest value) s ==
        sampled_base (policy.mapping PSK) (H.ApplicationPSK id a) honest value s)
  = let h = H.ApplicationPSK id a in
    let key = {K.algorithm=Some a; K.value=value} in
    assert (MS.core_step p policy dh limit (Core.Register id a honest value) s ==
      E.run (O.invoke (B.Set PSK (Some 0) (H.ApplicationPSK id a) honest
        {K.algorithm=Some a; K.value=value})) (B.step p policy) s)
      by (FStar.Tactics.trefl ());
    assert (sampled_base (policy.mapping PSK) h honest value s ==
      (if honest then D.bind (uniform (L.length value)) (fun fresh ->
          D.map (B.lift_store s PSK) (K.commit Log.A (policy.mapping PSK) h honest fresh (s.stores PSK)))
       else D.map (B.lift_store s PSK) (K.commit Log.A (policy.mapping PSK) h honest value (s.stores PSK))))
      by (FStar.Tactics.trefl ());
    E.run_invoke (B.Set PSK (Some 0) h honest key) (B.step p policy) s;
    B.set_step p policy PSK (Some 0) h honest key s;
    if honest then (
      K.set_fresh true Log.A (policy.mapping PSK) (Some 0) h honest key (s.stores PSK);
      D.bind_assoc (uniform (L.length value))
        (fun fresh -> K.commit Log.A (policy.mapping PSK) h honest fresh (s.stores PSK))
        (fun x -> D.Return (B.lift_store s PSK x))
    )

let sampled_remember (h:Log.named_handle PSK) (honest:bool) (value:secret) (m:Map.table) (s:B.state)
  : Lemma
      (D.bind (sampled_base Log.Once h honest value s) (MS.remember_result m h) ==
       sampled_right h honest value m s)
  = assert (sampled_base Log.Once h honest value s ==
      (if honest then D.bind (uniform (L.length value)) (fun fresh -> commit_base Log.Once h honest fresh s)
       else commit_base Log.Once h honest value s))
      by (FStar.Tactics.trefl ());
    assert (sampled_right h honest value m s ==
      (if honest then D.bind (uniform (L.length value)) (fun fresh ->
          D.bind (commit_base Log.Once h honest fresh s) (MS.remember_result m h))
       else D.bind (commit_base Log.Once h honest value s) (MS.remember_result m h)))
      by (FStar.Tactics.trefl ());
    if honest then
      D.bind_assoc (uniform (L.length value))
        (fun fresh -> commit_base Log.Once h honest fresh s) (MS.remember_result m h)

let register_remember (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit id:nat) (a:hash_algorithm) (honest:bool) (value:secret)
  (m:Map.table) (s:B.state) (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (MS.mapped_step p policy dh original_limit canonical_limit (Core.Register id a honest value) (m,s)) test ==
       D.expect (D.bind (MS.core_step p policy dh canonical_limit (Core.Register id a honest value) s)
         (MS.remember_result m (H.ApplicationPSK id a))) test)
  = assert (MS.mapped_step p policy dh original_limit canonical_limit (Core.Register id a honest value) (m,s) ==
      D.map Context.merge (E.run
        (O.bind #Core.request #Core.response #H.handle #(E.result (H.handle & Map.table))
          (O.invoke #Core.request #Core.response (Core.Register id a honest value))
          (fun target -> Map.remember m (H.ApplicationPSK id a) target))
        (MS.core_step p policy dh canonical_limit) s))
      by (FStar.Tactics.norm [delta_only [`%MS.mapped_step; `%Context.interpret; `%Map.implementation;
            `%O.bind; `%O.invoke; `%Core.response]; iota; zeta];
          FStar.Tactics.trefl ());
    MS.remember_bind (O.invoke #Core.request #Core.response (Core.Register id a honest value))
      (MS.core_step p policy dh canonical_limit) m (H.ApplicationPSK id a) s test;
    E.run_invoke (Core.Register id a honest value) (MS.core_step p policy dh canonical_limit) s

let fresh_call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\
        S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\ Once.state_invariant canonical /\
        m (H.ApplicationPSK id a) == None /\ K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value})
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Register id a honest value) (m,canonical))
        (sampled_joint (H.ApplicationPSK id a) honest value m original canonical) (Simulation.related MS.related))
  = let h = H.ApplicationPSK id a in
    S.store metadata_limit original PSK;
    J.original_query m original canonical metadata_limit h;
    J.root_freshness m original canonical h;
    fresh_samples h honest value m original canonical metadata_limit;
    fresh_core p Core.real_policy dh original_limit id a honest value original;
    fresh_core p Map.canonical_policy dh canonical_limit id a honest value canonical;
    sampled_remember h honest value m canonical;
    let right_marginal (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real) : Lemma
      (D.expect (sampled_right h honest value m canonical) test ==
       D.expect (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit
         (Core.Register id a honest value) (m,canonical)) test)
      = register_remember p Map.canonical_policy dh original_limit canonical_limit id a honest value m canonical test in
    FStar.Classical.forall_intro right_marginal;
    R.equivalent_marginals
      (sampled_base Log.NoMap h honest value original)
      (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
      (sampled_right h honest value m canonical)
      (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Register id a honest value) (m,canonical))
      (sampled_joint h honest value m original canonical) (Simulation.related MS.related)

let core_register (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (s:B.state)
  : Lemma
      (MS.core_step p policy dh limit (Core.Register id a honest value) s ==
       B.step p policy (B.Set PSK (Some 0) (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=value}) s)
  = assert (MS.core_step p policy dh limit (Core.Register id a honest value) s ==
      E.run (O.invoke (B.Set PSK (Some 0) (H.ApplicationPSK id a) honest
        {K.algorithm=Some a; K.value=value})) (B.step p policy) s)
      by (FStar.Tactics.trefl ());
    E.run_invoke (B.Set PSK (Some 0) (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=value})
      (B.step p policy) s

let cached_core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (s:B.state) (target:H.handle)
  : Lemma
      (requires K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value} /\
        Log.query (H.ApplicationPSK id a) (s.stores PSK).log == Some target)
      (ensures MS.core_step p policy dh limit (Core.Register id a honest value) s ==
        D.Return (E.Normal (target,B.replace s PSK (s.stores PSK))))
  = core_register p policy dh limit id a honest value s;
    K.repeat_set (policy.ideal PSK 0) (policy.pattern PSK) (policy.mapping PSK) (Some 0)
      (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=value} (s.stores PSK) target;
    B.set_step p policy PSK (Some 0) (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=value} s

let known_joint (h:Log.named_handle PSK) (target:Log.named_handle PSK)
  (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  D.Return (E.Normal (h,B.replace original PSK (original.stores PSK)),
    E.Normal (h,(Map.put m h target,B.replace canonical PSK (canonical.stores PSK))))

let known_call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (m:Map.table) (original canonical:B.state)
  (target:Log.named_handle PSK)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant metadata_limit original /\
        m (H.ApplicationPSK id a) == Some target /\
        K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value})
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Register id a honest value) (m,canonical))
        (known_joint (H.ApplicationPSK id a) target m original canonical) (Simulation.related MS.related))
  = let h = H.ApplicationPSK id a in
    S.store metadata_limit original PSK;
    J.original_query m original canonical metadata_limit h;
    J.translate_root m h;
    assert (Log.query h (canonical.stores PSK).log == Some target);
    cached_core p Core.real_policy dh original_limit id a honest value original h;
    cached_core p Map.canonical_policy dh canonical_limit id a honest value canonical target;
    U.replace_self m original canonical PSK;
    U.known m (B.replace original PSK (original.stores PSK))
      (B.replace canonical PSK (canonical.stores PSK)) h target;
    let left = E.Normal (h,B.replace original PSK (original.stores PSK)) in
    let right = E.Normal (h,(Map.put m h target,B.replace canonical PSK (canonical.stores PSK))) in
    R.return_rule left right (Simulation.related MS.related);
    let right_marginal (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real) : Lemma
      (D.expect (D.Return right) test ==
       D.expect (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit
         (Core.Register id a honest value) (m,canonical)) test)
      = register_remember p Map.canonical_policy dh original_limit canonical_limit id a honest value m canonical test in
    FStar.Classical.forall_intro right_marginal;
    R.equivalent_marginals (D.Return left)
      (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
      (D.Return right)
      (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Register id a honest value) (m,canonical))
      (known_joint h target m original canonical) (Simulation.related MS.related)

let invalid_core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (s:B.state)
  : Lemma
      (requires not (K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value}))
      (ensures MS.core_step p policy dh limit (Core.Register id a honest value) s == D.Abort)
  = core_register p policy dh limit id a honest value s;
    B.set_step p policy PSK (Some 0) (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=value} s

let invalid_call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires not (K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value}))
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Register id a honest value) (m,canonical))
        D.Abort (Simulation.related MS.related))
  = invalid_core p Core.real_policy dh original_limit id a honest value original;
    invalid_core p Map.canonical_policy dh canonical_limit id a honest value canonical;
    let right_marginal (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real) : Lemma
      (D.expect D.Abort test ==
       D.expect (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit
         (Core.Register id a honest value) (m,canonical)) test)
      = register_remember p Map.canonical_policy dh original_limit canonical_limit id a honest value m canonical test in
    FStar.Classical.forall_intro right_marginal

let joint (id:nat) (a:hash_algorithm) (honest:bool) (value:secret)
  (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  let h = H.ApplicationPSK id a in
  if not (K.acceptable h {K.algorithm=Some a; K.value=value}) then D.Abort
  else match m h with
    | None -> sampled_joint h honest value m original canonical
    | Some target -> known_joint h target m original canonical

#push-options "--fuel 0 --ifuel 0"
let call (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit metadata_limit id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\
        S.invariant metadata_limit original /\ S.invariant metadata_limit canonical /\ Once.state_invariant canonical)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit (Core.Register id a honest value) (m,canonical))
        (joint id a honest value m original canonical) (Simulation.related MS.related))
  = assert_norm (H.valid (H.ApplicationPSK id a));
    assert_norm (H.name_of (H.ApplicationPSK id a) == PSK);
    if not (K.acceptable (H.ApplicationPSK id a) {K.algorithm=Some a; K.value=value}) then
      invalid_call p dh original_limit canonical_limit id a honest value m original canonical
    else match m (H.ApplicationPSK id a) with
    | None -> fresh_call p dh original_limit canonical_limit metadata_limit id a honest value m original canonical
    | Some target -> known_call p dh original_limit canonical_limit metadata_limit id a honest value m original canonical target
#pop-options
