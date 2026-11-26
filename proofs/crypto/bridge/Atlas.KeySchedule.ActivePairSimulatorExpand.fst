module Atlas.KeySchedule.ActivePairSimulatorExpand

open TLS.Types
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module F = TLS.OutputFunctionality
module H = TLS.Handles
module K = TLS.Store
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module Sim = TLS.OutputSimulator
module Set = TLS.OutputSetSimulation
module Map = TLS.Mapping
module Check = TLS.Check

#set-options "--z3rlimit 10"

type traffic = n:name{n == CHT \/ n == SHT}
type traffic_output = n:name{n == CHT \/ n == SHT \/ n == CAT \/ n == SAT}
let traffic_parent (n:traffic_output) = if n = CAT || n = SAT then AS else HS
let updated (pr:C.primitives) (x:C.input) (s:B.state) : B.state =
  {s with crypto=C.record x (C.evaluate pr x) s.crypto}
let rejected (pr:C.primitives) (limit:nat) (x:C.input) (s:B.state) =
  (TLS.EndpointPolicies.endpoint limit).reject_collision (C.kind_of x) &&
  C.collision x (C.evaluate pr x) s.crypto

private let issue_return (req:F.simulator_request) (v:H.handle) (s:B.state) :
  O.code F.simulator_request F.simulator_response (E.result (H.handle & B.state)) =
  O.Call req (fun _ -> O.Ret (E.Normal (v,s)))

let issuance (pr:C.primitives) (a:hash_algorithm) (args label:bytes) (key:TLS.Secrets.secret)
  (original:H.output_handle) (honest:bool) =
  if honest then F.Sample original else F.Supply original
    (C.evaluate pr (C.ExpandInput a key label (C.Digest (pr.hash a args))))

let evaluated (pr:C.primitives) (limit:nat) (a:hash_algorithm) (args label:bytes)
  (key:TLS.Secrets.secret) (s:B.state) : option B.state =
  let x = C.HashInput a args in let middle = updated pr x s in
  let y = C.ExpandInput a key label (C.Digest (pr.hash a args)) in
  if rejected pr limit x s || rejected pr limit y middle then None else Some (updated pr y middle)

let result (pr:C.primitives) (limit:nat) (a:hash_algorithm) (args label:bytes)
  (key:TLS.Secrets.secret) (original:H.output_handle) (target:H.handle) (s:B.state) (honest:bool) =
  match evaluated pr limit a args label key s with
  | None -> O.Fail | Some last -> issue_return (issuance pr a args label key original honest) target last

type handler = q:B.request -> B.state -> O.code F.simulator_request F.simulator_response (E.result (B.response q & B.state))

private let write (n:traffic_output) (a:hash_algorithm) (target:H.handle) (honest:bool) (v:TLS.Secrets.secret) :
  O.code B.request B.response H.handle =
  O.invoke (B.Set n (Some (H.level target)) target honest {K.algorithm=Some a;value=v})

private let derive (n:traffic_output) (a:hash_algorithm) (target:H.handle) (label:bytes)
  (stored:K.tagged & bool) (digest:TLS.Secrets.secret) : O.code B.request B.response H.handle =
  O.Call (B.Eval (C.ExpandInput a (fst stored).value label (C.Digest digest))) (write n a target (snd stored))

private let digest (n:traffic_output) (a:hash_algorithm) (target:H.handle) (args label:bytes)
  (stored:K.tagged & bool) : O.code B.request B.response H.handle =
  O.Call (B.Eval (C.HashInput a args)) (derive n a target label stored)

private let shape (n:traffic_output) (a:hash_algorithm) (target parent:H.handle) (args label:bytes) :
  Lemma (Core.expand_body n a target parent label args == O.Call (B.Get (H.name_of parent) parent)
    (digest n a target args label)) =
  match n with | CHT ->
    assert (Core.expand_body CHT a target parent label args == O.Call (B.Get (H.name_of parent) parent)
      (digest CHT a target args label)) by (FStar.Tactics.trefl ())
  | SHT ->
    assert (Core.expand_body SHT a target parent label args == O.Call (B.Get (H.name_of parent) parent)
      (digest SHT a target args label)) by (FStar.Tactics.trefl ())
  | CAT ->
    assert (Core.expand_body CAT a target parent label args == O.Call (B.Get (H.name_of parent) parent)
      (digest CAT a target args label)) by (FStar.Tactics.trefl ())
  | SAT ->
    assert (Core.expand_body SAT a target parent label args == O.Call (B.Get (H.name_of parent) parent)
      (digest SAT a target args label)) by (FStar.Tactics.trefl ())

private let ret (v:H.handle) : O.code B.request B.response H.handle = O.Ret v
private let after_set (impl:handler) (z:E.result (H.handle & B.state)) :
  O.code F.simulator_request F.simulator_response (E.result (H.handle & B.state)) =
  match z with | E.Win -> O.Ret E.Win | E.Normal (w,t) -> X.reduce (ret w) impl t

private let issued (impl:handler) (req:F.simulator_request) (n:traffic_output) (a:hash_algorithm) (t:H.handle)
  (v:TLS.Secrets.secret) (s:B.state) (honest:bool) :
  Lemma (requires impl (B.Set n (Some (H.level t)) t honest {K.algorithm=Some a;value=v}) s == issue_return req t s)
    (ensures X.reduce (write n a t honest v) impl s == issue_return req t s) =
  assert (X.reduce (write n a t honest v) impl s == O.bind
    (impl (B.Set n (Some (H.level t)) t honest {K.algorithm=Some a;value=v}) s) (after_set impl))
    by (FStar.Tactics.trefl ());
  assert (O.bind (issue_return req t s) (after_set impl) == issue_return req t s) by (FStar.Tactics.trefl ())


private let normal_call (#b:Type0) (impl:handler) (q:B.request) (k:B.response q -> O.code B.request B.response b)
  (s st:B.state) (v:B.response q) :
  Lemma (requires impl q s == O.Ret (E.Normal (v,st)))
    (ensures X.reduce (O.Call q k) impl s == X.reduce (k v) impl st) =
  assert (X.reduce (O.Call q k) impl s == O.bind (impl q s) (fun z ->
    match z with | E.Win -> O.Ret E.Win | E.Normal (w,t) -> X.reduce (k w) impl t)) by (FStar.Tactics.trefl ())

private let failed (#b:Type0) (impl:handler) (q:B.request) (k:B.response q -> O.code B.request B.response b)
  (s:B.state) :
  Lemma (requires impl q s == O.Fail) (ensures X.reduce (O.Call q k) impl s == O.Fail) =
  assert (X.reduce (O.Call q k) impl s == O.bind (impl q s) (fun z ->
    match z with | E.Win -> O.Ret E.Win | E.Normal (w,t) -> X.reduce (k w) impl t)) by (FStar.Tactics.trefl ())

let body (pr:C.primitives) (limit:nat) (n:traffic_output) (a:hash_algorithm) (args label:bytes)
  (parent:H.handle{H.name_of parent == traffic_parent n}) (q:Core.request)
  (original:H.output_handle{H.name_of original == n /\ H.algorithm original == Some a})
  (target:H.handle{H.name_of target == n /\ H.algorithm target == Some a})
  (s:B.state) (key:TLS.Secrets.secret) (honest:bool) :
  Lemma (requires Sim.source q == Some original /\ (s.stores (traffic_parent n)).keys parent == Some {K.value=key; honest=honest})
    (ensures X.reduce (Core.expand_body n a target parent label args) (Sim.backend pr limit q) s ==
      result pr limit a args label key original target s honest) =
  let x = C.HashInput a args in let middle = updated pr x s in
  let y = C.ExpandInput a key label (C.Digest (pr.hash a args)) in
  let last = updated pr y middle in
  let v:K.tagged = {algorithm=Some a;value=C.evaluate pr y} in
  Set.program_normalized pr limit q n (Some (H.level target)) target honest v last;
  Set.issued_program pr limit n (Some (H.level target)) original target honest v last;
  let impl = Sim.backend pr limit q in
  let parent_q = B.Get (H.name_of parent) parent in
  assert (impl parent_q s == O.Ret (E.Normal (({K.algorithm=H.algorithm parent;value=key},honest),s)));
  assert (impl (B.Eval x) s == (if rejected pr limit x s then O.Fail else O.Ret (E.Normal (pr.hash a args,middle))));
  assert (impl (B.Eval y) middle == (if rejected pr limit y middle then O.Fail else O.Ret (E.Normal (C.evaluate pr y,last))));
  let at = Some (H.level target) in
  let req = issuance pr a args label key original honest in
  let issue = issue_return req target last in
  (if honest then
    assert (Sim.issue_output original target true v last == issue_return (F.Sample original) target last)
      by (FStar.Tactics.trefl ())
  else
    assert (Sim.issue_output original target false v last == issue_return (F.Supply original v.value) target last)
      by (FStar.Tactics.trefl ()));
  calc (==) {
    impl (B.Set n at target honest v) last;
    == {} Set.set_program pr limit n at target honest v last (Sim.source q);
    == {} Set.set_program pr limit n at target honest v last (Some original);
    == {} Sim.issue_output original target honest v last;
    == {} issue;
  };
  let store = write n a target honest in let expand = derive n a target label in
  let hash = digest n a target args label in
  let stored:K.tagged & bool = ({K.algorithm=H.algorithm parent;value=key},honest) in
  shape n a target parent args label;
  normal_call impl parent_q hash s s stored;
  assert (X.reduce (Core.expand_body n a target parent label args) impl s == X.reduce (hash stored) impl s);
  assert (hash stored == O.Call (B.Eval x) (expand stored));
  if rejected pr limit x s then failed impl (B.Eval x) (expand stored) s else (
    normal_call impl (B.Eval x) (expand stored) s middle (pr.hash a args);
    assert (expand stored (pr.hash a args) == O.Call (B.Eval y) store);
    if rejected pr limit y middle then failed impl (B.Eval y) store middle else (
      normal_call impl (B.Eval y) store middle last (C.evaluate pr y);
      issued impl req n a target (C.evaluate pr y) last honest;
      assert (result pr limit a args label key original target s honest == issue)))

let canonical (pr:C.primitives) (dh:Core.dh) (limit:nat) (n:traffic_output) (a:hash_algorithm)
  (args label:bytes) (parent:H.handle{H.name_of parent == traffic_parent n}) (q:Core.request)
  (original:H.output_handle{H.name_of original == n /\ H.algorithm original == Some a})
  (target:H.handle{target == H.Expand n label parent args /\ H.algorithm target == Some a})
  (s:B.state) (key:TLS.Secrets.secret) (honest:bool) :
  Lemma (requires Sim.source q == Some original /\ (s.stores (traffic_parent n)).keys parent == Some {K.value=key;honest=honest} /\
      Core.label n false == Some label /\ H.level target <= limit)
    (ensures Sim.canonical pr dh limit q (Core.Expand n parent false args) s ==
      result pr limit a args label key original target s honest) =
  body pr limit n a args label parent q original target s key honest;
  assert (Core.implementation dh true limit (Core.Expand n parent false args) ==
    Core.expand_body n a target parent label args)

let remapped (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (s:option B.state) (req:F.simulator_request) : O.code F.simulator_request F.simulator_response (E.result (H.handle & Sim.state)) =
  match s with | None -> O.Fail | Some last ->
    O.Call req (fun _ -> O.Ret (E.Normal ((src <: H.handle),(Map.put m src dst,last))))

private let map_tail (m:Map.table) (src:H.output_handle) (dst:H.handle) = Map.remember m src dst
private let pack (z:E.result (E.result (H.handle & Map.table) & B.state)) :
  O.code F.simulator_request F.simulator_response (E.result (H.handle & Sim.state)) = O.Ret (X.merge z)

private let emit (#b:Type0) (req:F.simulator_request) (p:O.code F.simulator_request F.simulator_response b) :
  O.code F.simulator_request F.simulator_response b = O.Call req (fun _ -> p)

private let bind_issue (#b:Type0) (req:F.simulator_request) (dst:H.handle) (s:B.state)
  (k:E.result (H.handle & B.state) -> O.code F.simulator_request F.simulator_response b) :
  Lemma (O.bind (issue_return req dst s) k == emit req (k (E.Normal (dst,s)))) =
  assert (O.bind (issue_return req dst s) k == emit req (k (E.Normal (dst,s))))
    by (FStar.Tactics.trefl ())

private let mapped_value (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table) (st:B.state) :
  E.result (E.result (H.handle & Map.table) & B.state) = E.Normal (E.Normal (src,Map.put m src dst),st)

private let pack_issue (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table) (st:B.state) (req:F.simulator_request) :
  Lemma (O.bind (emit req (O.Ret (mapped_value src dst m st))) pack == remapped src dst m (Some st) req) =
  assert (O.bind (emit req (O.Ret (mapped_value src dst m st))) pack == remapped src dst m (Some st) req)
    by (FStar.Tactics.trefl ())

private let map_step (impl:(q:Core.request -> B.state ->
    O.code F.simulator_request F.simulator_response (E.result (Core.response q & B.state))))
  (n:traffic_output) (parent:H.handle) (args:bytes) (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src})
  (m:Map.table) (s:B.state) (last:option B.state) (req:F.simulator_request) :
  Lemma (requires impl (Core.Expand n parent false args) s ==
      (match last with | None -> O.Fail | Some st -> issue_return req dst st))
    (ensures O.bind (X.reduce (O.Call (Core.Expand n parent false args) (map_tail m src)) impl s) pack ==
      remapped src dst m last req) =
  let next (z:E.result (H.handle & B.state)) : O.code F.simulator_request F.simulator_response
    (E.result (E.result (H.handle & Map.table) & B.state)) =
    match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> X.reduce (map_tail m src v) impl t in
  assert (X.reduce (O.Call (Core.Expand n parent false args) (map_tail m src)) impl s ==
    O.bind (impl (Core.Expand n parent false args) s) (fun z -> match z with
    | E.Win -> O.Ret E.Win | E.Normal (v,t) -> X.reduce (map_tail m src v) impl t)) by (FStar.Tactics.trefl ());
  match last with | None -> () | Some st ->
    Map.remember_returns_original m src dst;
    assert (X.reduce (map_tail m src dst) impl st == O.Ret (E.Normal (E.Normal ((src <: H.handle),Map.put m src dst),st)));
    bind_issue req dst st next;
    let z = mapped_value src dst m st in
    assert (next (E.Normal (dst,st)) == O.Ret z);
    assert (O.bind (issue_return req dst st) next == emit req (next (E.Normal (dst,st))));
    assert (X.reduce (O.Call (Core.Expand n parent false args) (map_tail m src)) impl s ==
      O.bind (impl (Core.Expand n parent false args) s) next);
    pack_issue src dst m st req

let mapped (pr:C.primitives) (dh:Core.dh) (l limit:nat) (n:traffic_output) (a:hash_algorithm)
  (args label:bytes) (parent canon:H.handle{H.name_of canon == traffic_parent n})
  (src:H.output_handle{src == H.Expand n label parent args /\ H.algorithm src == Some a})
  (dst:H.handle{dst == H.Expand n label canon args /\ H.algorithm dst == Some a})
  (m:Map.table) (s:B.state) (key:TLS.Secrets.secret) (honest:bool) :
  Lemma (requires Core.label n false == Some label /\ H.level src <= l /\ H.level dst <= limit /\
      m parent == Some canon /\ (s.stores (traffic_parent n)).keys canon == Some {K.value=key;honest=honest})
    (ensures Sim.mapped pr dh l limit (Core.Expand n parent false args) (m,s) ==
      remapped src dst m (evaluated pr limit a args label key s) (issuance pr a args label key src honest)) =
  let q = Core.Expand n parent false args in
  let req = Core.Expand n canon false args in
  assert (Sim.source q == Some src);
  canonical pr dh limit n a args label canon q src dst s key honest;
  let impl = Sim.canonical pr dh limit q in
  map_step impl n canon args src dst m s (evaluated pr limit a args label key s) (issuance pr a args label key src honest);
  TLS.MappingNormal.expand l m n parent false args label canon;
  assert (O.Call #Core.request #Core.response #(E.result (H.handle & Map.table))
    (Core.Expand n canon false args) (fun t -> Map.remember m (H.Expand n label parent args) t) ==
    O.Call (Core.Expand n canon false args) (map_tail m (H.Expand n label parent args))) by (FStar.Tactics.trefl ());
  assert (Map.implementation l q m == O.Call req (map_tail m src));
  assert (Sim.mapped pr dh l limit (Core.Expand n parent false args) (m,s) ==
    O.bind (X.reduce (Map.implementation l (Core.Expand n parent false args) m)
      (Sim.canonical pr dh limit (Core.Expand n parent false args)) s) pack) by (FStar.Tactics.trefl ())

private let forwarded (impl:(q:Core.request -> Sim.state ->
  O.code F.simulator_request F.simulator_response (E.result (Core.response q & Sim.state))))
  (n:traffic_output) (parent:H.handle) (args:bytes) (s:Sim.state) :
  Lemma (X.reduce (O.invoke (Core.Expand n parent false args)) impl s ==
    O.bind (impl (Core.Expand n parent false args) s) (fun z -> match z with
    | E.Win -> O.Ret E.Win | E.Normal (w,t) -> O.Ret (E.Normal (w,t)))) =
  assert (X.reduce (O.invoke (Core.Expand n parent false args)) impl s ==
    O.bind (impl (Core.Expand n parent false args) s) (fun z -> match z with
    | E.Win -> O.Ret E.Win | E.Normal (w,t) -> O.Ret (E.Normal (w,t)))) by (FStar.Tactics.trefl ())

let external_issue (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (s:option B.state) (req:F.request) : O.code F.request F.response (E.result (H.handle & Sim.state)) =
  match s with | None -> O.Fail | Some last ->
    O.Call req (fun _ -> O.Ret (E.Normal ((src <: H.handle),(Map.put m src dst,last))))

let external src dst m s = external_issue src dst m s (F.Fresh src)

let write_request (pr:C.primitives) (a:hash_algorithm) (args label:bytes) (key:TLS.Secrets.secret)
  (src:H.output_handle) (honest:bool) =
  if honest then F.Fresh src else F.Chosen src (C.evaluate pr (C.ExpandInput a key label (C.Digest (pr.hash a args))))

private let final_shape (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (s:option B.state) (pr:C.primitives) (a:hash_algorithm) (args label:bytes) (key:TLS.Secrets.secret) (honest:bool) :
  Lemma (O.link (O.bind (remapped src dst m s (issuance pr a args label key src honest)) (fun z -> match z with
    | E.Win -> O.Ret E.Win | E.Normal (w,t) -> O.Ret (E.Normal (w,t)))) F.simulator_interface ==
    external_issue src dst m s (write_request pr a args label key src honest)) =
  match s with | None -> () | Some st ->
    if honest then (
      assert (O.link (O.bind (remapped src dst m (Some st) (F.Sample src)) (fun z -> match z with
        | E.Win -> O.Ret E.Win | E.Normal (w,t) -> O.Ret (E.Normal (w,t)))) F.simulator_interface ==
        external src dst m (Some st)) by (FStar.Tactics.trefl ()))
    else (
      let v = C.evaluate pr (C.ExpandInput a key label (C.Digest (pr.hash a args))) in
      assert (O.link (O.bind (remapped src dst m (Some st) (F.Supply src v)) (fun z -> match z with
        | E.Win -> O.Ret E.Win | E.Normal (w,t) -> O.Ret (E.Normal (w,t)))) F.simulator_interface ==
        external_issue src dst m (Some st) (F.Chosen src v)) by (FStar.Tactics.trefl ()))

let checked_origin (pr:C.primitives) (dh:Core.dh) (parse:Check.transcript) (l limit:nat) (n:traffic_output) (a:hash_algorithm)
  (args label:bytes) (parent canon:H.handle{H.name_of canon == traffic_parent n})
  (src:H.output_handle{src == H.Expand n label parent args /\ H.algorithm src == Some a})
  (dst:H.handle{dst == H.Expand n label canon args /\ H.algorithm dst == Some a})
  (m:Map.table) (s:B.state) (key:TLS.Secrets.secret) (honest:bool) :
  Lemma (requires Core.label n false == Some label /\ H.level src <= l /\ H.level dst <= limit /\
      m parent == Some canon /\ (s.stores (traffic_parent n)).keys canon == Some {K.value=key;honest=honest} /\
      Check.check parse n parent false args == O.Ret ())
    (ensures F.implementation (Sim.simulate pr dh l limit parse) (Core.Expand n parent false args) (m,s) ==
      external_issue src dst m (evaluated pr limit a args label key s) (write_request pr a args label key src honest)) =
  let q = Core.Expand n parent false args in let impl = Sim.mapped pr dh l limit in
  mapped pr dh l limit n a args label parent canon src dst m s key honest;
  forwarded impl n parent args (m,s);
  assert (Check.front parse q == O.invoke q);
  final_shape src dst m (evaluated pr limit a args label key s) pr a args label key honest

let checked (pr:C.primitives) (dh:Core.dh) (parse:Check.transcript) (l limit:nat) (n:traffic_output) (a:hash_algorithm)
  (args label:bytes) (parent canon:H.handle{H.name_of canon == traffic_parent n})
  (src:H.output_handle{src == H.Expand n label parent args /\ H.algorithm src == Some a})
  (dst:H.handle{dst == H.Expand n label canon args /\ H.algorithm dst == Some a})
  (m:Map.table) (s:B.state) (key:TLS.Secrets.secret) :
  Lemma (requires Core.label n false == Some label /\ H.level src <= l /\ H.level dst <= limit /\
      m parent == Some canon /\ (s.stores (traffic_parent n)).keys canon == Some {K.value=key;honest=true} /\
      Check.check parse n parent false args == O.Ret ())
    (ensures F.implementation (Sim.simulate pr dh l limit parse) (Core.Expand n parent false args) (m,s) ==
      external src dst m (evaluated pr limit a args label key s)) =
  checked_origin pr dh parse l limit n a args label parent canon src dst m s key true

let evaluated_frame (pr:C.primitives) (limit:nat) (a:hash_algorithm) (args label:bytes)
  (key:TLS.Secrets.secret) (s st:B.state) :
  Lemma (requires evaluated pr limit a args label key s == Some st)
    (ensures st.stores == s.stores /\ st.exponents == s.exponents) = ()
