module TLS.MappingSimulation

module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Simulation = SSProve.StoppedSimulation
module Context = SSProve.Context
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let core_step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  : E.handler Core.request Core.response B.state =
  fun q state -> E.run (Core.implementation dh false limit q) (B.step p policy) state

let mapped_step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (original_limit canonical_limit:nat)
  : E.handler Core.request Core.response (Map.table & B.state) =
  Context.interpret (Map.implementation original_limit) (core_step p policy dh canonical_limit)

let related (original:B.state) (mapped:Map.table & B.state) : prop =
  J.relation (fst mapped) original (snd mapped)

let core_fail (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires Core.implementation dh false limit q == O.Fail)
      (ensures core_step p policy dh limit q s == D.Abort)
  = ()

let mapped_fail (p:C.primitives) (policy:B.policy) (dh:Core.dh) (original_limit canonical_limit:nat)
  (q:Core.request) (m:Map.table) (s:B.state)
  : Lemma
      (requires Map.implementation original_limit q m == O.Fail)
      (ensures mapped_step p policy dh original_limit canonical_limit q (m,s) == D.Abort)
  = ()

let remember_result (m:Map.table) (h:H.handle) (x:E.result (H.handle & B.state))
  : D.dist (E.result (H.handle & (Map.table & B.state))) =
  match x with
  | E.Win -> D.Return E.Win
  | E.Normal (target,state) ->
    if H.name_of h = H.name_of target then D.Return (E.Normal (h,(Map.put m h target,state)))
    else D.Abort

let remember_bind (program:O.code Core.request Core.response H.handle)
  (handler:E.handler Core.request Core.response B.state) (m:Map.table) (h:H.handle) (state:B.state)
  (test:E.result (H.handle & (Map.table & B.state)) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (D.map Context.merge
          (E.run (O.bind program (fun target -> Map.remember m h target)) handler state)) test ==
       D.expect (D.bind (E.run program handler state) (remember_result m h)) test)
  = let score = fun x -> test (Context.merge x) in
    D.expect_map (E.run (O.bind program (fun target -> Map.remember m h target)) handler state)
      Context.merge test;
    E.run_bind program (fun target -> Map.remember m h target) handler state score;
    E.expect_bind (E.run program handler state)
      (fun vs -> E.run (Map.remember m h (fst vs)) handler (snd vs)) score;
    let per_result (x:E.result (H.handle & B.state)) : Lemma
      ((match x with
        | E.Win -> score E.Win
        | E.Normal vs -> D.expect (E.run (Map.remember m h (fst vs)) handler (snd vs)) score) ==
       D.expect (remember_result m h x) test)
      = match x with
        | E.Win -> ()
        | E.Normal (target,next) -> if H.name_of h = H.name_of target then () else () in
    FStar.Classical.forall_intro per_result;
    D.expect_ext (E.run program handler state)
      (fun x -> match x with
       | E.Win -> score E.Win
       | E.Normal vs -> D.expect (E.run (Map.remember m h (fst vs)) handler (snd vs)) score)
      (fun x -> D.expect (remember_result m h x) test);
    D.expect_bind (E.run program handler state) (remember_result m h) test

let get_joint (m:Map.table) (original canonical:B.state) (h:H.output_handle)
  : D.dist (E.result ((K.tagged & bool) & B.state) &
      E.result ((K.tagged & bool) & (Map.table & B.state))) =
  match (original.stores (H.name_of h)).keys h with
  | None -> D.Abort
  | Some key ->
    let response = ({K.algorithm=H.algorithm h; K.value=key.K.value},key.K.honest) in
    D.Return (E.Normal (response,original),E.Normal (response,(m,canonical)))

let get (p:C.primitives) (left_policy right_policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit:nat) (m:Map.table) (original canonical:B.state) (h:H.output_handle)
  : Lemma
      (requires J.relation m original canonical)
      (ensures G.joint_valid
        (core_step p left_policy dh original_limit (Core.GetOutput h) original)
        (mapped_step p right_policy dh original_limit canonical_limit (Core.GetOutput h) (m,canonical))
        (get_joint m original canonical h) (Simulation.related related))
  = E.run_invoke (B.Get (H.name_of h) h) (B.step p left_policy) original;
    match m h with
    | None ->
      assert ((original.stores (H.name_of h)).keys h == None)
    | Some target ->
      E.run_invoke (B.Get (H.name_of target) target) (B.step p right_policy) canonical;
      assert (H.algorithm h == H.algorithm target);
      assert ((original.stores (H.name_of h)).keys h ==
        (canonical.stores (H.name_of target)).keys target);
      match (original.stores (H.name_of h)).keys h with | None | Some _ -> ()

let generate_after (dh:Core.dh) (group exponent:nat) : O.code B.request B.response nat =
  let share = dh.public_share group exponent in
  if dh.origin share <> group then O.Fail
  else O.Call (B.WriteExponent share exponent) (fun _ -> O.Ret share)

let generate_result (dh:Core.dh) (group exponent:nat) (s:B.state)
  : D.dist (E.result (nat & B.state)) =
  let share = dh.public_share group exponent in
  if dh.origin share <> group then D.Abort
  else D.Return (E.Normal (share,J.write_exponent s share exponent))

let generate_after_run (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (group exponent:nat) (s:B.state)
  : Lemma
      (E.run (generate_after dh group exponent) (B.step p policy) s == generate_result dh group exponent s)
  = if dh.origin (dh.public_share group exponent) <> group then ()
    else (
      B.write_exponent_step p policy (dh.public_share group exponent) exponent s;
      assert (B.step p policy (B.WriteExponent (dh.public_share group exponent) exponent) s ==
        D.Return (E.Normal ((),J.write_exponent s (dh.public_share group exponent) exponent)))
        by (FStar.Tactics.trefl ());
      assert (E.run (generate_after dh group exponent) (B.step p policy) s ==
        E.bind (B.step p policy (B.WriteExponent (dh.public_share group exponent) exponent) s)
          (fun vs -> D.Return (E.Normal (dh.public_share group exponent,snd vs))))
        by (FStar.Tactics.norm [delta_only [`%generate_after]; iota; zeta];
            FStar.Tactics.smt ())
    )

let generate_expect (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (limit group:nat) (s:B.state) (test:E.result (nat & B.state) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (core_step p policy dh limit (Core.Generate group) s) test ==
       D.expect (D.bind (dh.sample_exponent group) (fun exponent -> generate_result dh group exponent s)) test)
  = assert (Core.generate dh group ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.sample_exponent group)) (generate_after dh group))
      by (FStar.Tactics.trefl ());
    assert (core_step p policy dh limit (Core.Generate group) s ==
      E.run (O.bind #B.request #B.response #nat #nat
        (O.sample (dh.sample_exponent group)) (generate_after dh group)) (B.step p policy) s)
      by (FStar.Tactics.trefl ());
    let handler = B.step p policy in
    let d = dh.sample_exponent group in
    E.run_bind (O.sample d) (generate_after dh group) handler s test;
    E.expect_bind (E.run (O.sample d) handler s)
      (fun vs -> E.run (generate_after dh group (fst vs)) handler (snd vs)) test;
    E.run_sample d handler s
      (fun x -> match x with | E.Win -> test E.Win
       | E.Normal vs -> D.expect (E.run (generate_after dh group (fst vs)) handler (snd vs)) test);
    D.expect_ext d
      (fun exponent -> D.expect (E.run (generate_after dh group (fst (exponent,s))) handler (snd (exponent,s))) test)
      (fun exponent -> D.expect (E.run (generate_after dh group exponent) handler s) test);
    FStar.Classical.forall_intro (fun exponent -> generate_after_run p policy dh group exponent s);
    D.expect_ext d
      (fun exponent -> D.expect (E.run (generate_after dh group exponent) handler s) test)
      (fun exponent -> D.expect (generate_result dh group exponent s) test);
    D.expect_bind d (fun exponent -> generate_result dh group exponent s) test

let mapped_generate_expect (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit group:nat) (m:Map.table) (s:B.state)
  (test:E.result (nat & (Map.table & B.state)) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (mapped_step p policy dh original_limit canonical_limit (Core.Generate group) (m,s)) test ==
       D.expect (D.bind (dh.sample_exponent group) (fun exponent -> generate_result dh group exponent s))
         (fun x -> match x with | E.Win -> test E.Win
          | E.Normal (share,next) -> test (E.Normal (share,(m,next)))))
  = let handler = core_step p policy dh canonical_limit in
    assert (mapped_step p policy dh original_limit canonical_limit (Core.Generate group) (m,s) ==
      D.map Context.merge (E.run (Map.implementation original_limit (Core.Generate group) m)
        (core_step p policy dh canonical_limit) s))
      by (FStar.Tactics.trefl ());
    assert (Map.implementation original_limit (Core.Generate group) m == Context.forward (Core.Generate group) m)
      by (FStar.Tactics.trefl ());
    D.expect_map (E.run (Map.implementation original_limit (Core.Generate group) m) handler s)
      Context.merge test;
    Context.forward_sound (Core.Generate group) m handler s test;
    generate_expect p policy dh canonical_limit group s
      (fun x -> match x with | E.Win -> test E.Win
       | E.Normal (share,next) -> test (E.Normal (share,(m,next))))

let generate_pair (dh:Core.dh) (group exponent:nat) (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (nat & B.state) & E.result (nat & (Map.table & B.state))) =
  let share = dh.public_share group exponent in
  if dh.origin share <> group then D.Abort
  else D.Return
    (E.Normal (share,J.write_exponent original share exponent),
     E.Normal (share,(m,J.write_exponent canonical share exponent)))

let generate_joint (dh:Core.dh) (group:nat) (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (nat & B.state) & E.result (nat & (Map.table & B.state))) =
  D.bind (dh.sample_exponent group) (fun exponent -> generate_pair dh group exponent m original canonical)

let generate (p:C.primitives) (left_policy right_policy:B.policy) (dh:Core.dh)
  (original_limit canonical_limit group:nat) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical)
      (ensures G.joint_valid
        (core_step p left_policy dh original_limit (Core.Generate group) original)
        (mapped_step p right_policy dh original_limit canonical_limit (Core.Generate group) (m,canonical))
        (generate_joint dh group m original canonical) (Simulation.related related))
  = let joint = generate_joint dh group m original canonical in
    let d = dh.sample_exponent group in
    let left_marginal (test:E.result (nat & B.state) -> Tot FStar.Real.real) : Lemma
      (D.expect (D.map fst joint) test ==
       D.expect (core_step p left_policy dh original_limit (Core.Generate group) original) test)
      = D.expect_map joint fst test;
        D.expect_bind d (fun exponent -> generate_pair dh group exponent m original canonical)
          (fun pair -> test (fst pair));
        generate_expect p left_policy dh original_limit group original test;
        D.expect_bind d (fun exponent -> generate_result dh group exponent original) test;
        D.expect_ext d
          (fun exponent -> D.expect (generate_pair dh group exponent m original canonical) (fun pair -> test (fst pair)))
          (fun exponent -> D.expect (generate_result dh group exponent original) test) in
    let right_marginal (test:E.result (nat & (Map.table & B.state)) -> Tot FStar.Real.real) : Lemma
      (D.expect (D.map snd joint) test ==
       D.expect (mapped_step p right_policy dh original_limit canonical_limit (Core.Generate group) (m,canonical)) test)
      = D.expect_map joint snd test;
        D.expect_bind d (fun exponent -> generate_pair dh group exponent m original canonical)
          (fun pair -> test (snd pair));
        let score = fun x -> match x with | E.Win -> test E.Win
          | E.Normal (share,next) -> test (E.Normal (share,(m,next))) in
        mapped_generate_expect p right_policy dh original_limit canonical_limit group m canonical test;
        D.expect_bind d (fun exponent -> generate_result dh group exponent canonical) score;
        D.expect_ext d
          (fun exponent -> D.expect (generate_pair dh group exponent m original canonical) (fun pair -> test (snd pair)))
          (fun exponent -> D.expect (generate_result dh group exponent canonical) score) in
    FStar.Classical.forall_intro left_marginal;
    FStar.Classical.forall_intro right_marginal;
    let per_exponent (exponent:nat) : Lemma
      (D.supported (generate_pair dh group exponent m original canonical)
        (fun pair -> Simulation.related related (fst pair) (snd pair)))
      = if dh.origin (dh.public_share group exponent) <> group then ()
        else J.write_exponent_relation m original canonical (dh.public_share group exponent) exponent in
    FStar.Classical.forall_intro per_exponent;
    D.supported_all d (fun exponent ->
      D.supported (generate_pair dh group exponent m original canonical)
        (fun pair -> Simulation.related related (fst pair) (snd pair)));
    D.supported_bind d (fun exponent -> generate_pair dh group exponent m original canonical)
      (fun pair -> Simulation.related related (fst pair) (snd pair))
