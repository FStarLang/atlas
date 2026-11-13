module TLS.OutputSetSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module Sep = TLS.MappingSeparation
module EP = TLS.EndpointPolicies
module Schedule = TLS.HybridSchedule
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Store = TLS.OutputStoreRenaming
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module G = SSProve.Game
module R = SSProve.Relational
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation
module Support = SSProve.Support

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lift (local:B.state) (remote:Ideal.state) (n:Dep.output_name) (target:H.handle)
  (x:E.result (H.handle & K.state n)) : E.result (H.handle & (B.state & Ideal.state)) =
  match x with
  | E.Win -> E.Win
  | E.Normal (_,next) -> E.Normal (target,(local,Ideal.put remote n next))

let returned (local:B.state) (target:H.handle) (x:E.result (unit & Ideal.state))
  : E.result (H.handle & (B.state & Ideal.state)) =
  match x with | E.Win -> E.Win | E.Normal (_,next) -> E.Normal (target,(local,next))

let normalized (p:C.primitives) (limit:nat) (n:Dep.output_name) (at_level:option nat)
  (h:Log.named_handle n) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires H.level h <= limit /\ (match at_level with | None -> True | Some l -> l == H.level h))
      (ensures B.step p (EP.endpoint limit) (B.Set n at_level h honest key) s ==
        D.map (B.lift_store s n) (K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (s.stores n)))
  = Schedule.completed_ideal limit n (H.level h);
    B.set_step p (EP.endpoint limit) n at_level h honest key s;
    K.set_level true Log.F Log.NoMap at_level (Some (H.level h)) h honest key (s.stores n)

let set_program (p:C.primitives) (limit:nat) (n:name) (at_level:option nat)
  (target:H.handle) (honest:bool) (key:K.tagged) (local:B.state) (source:option H.output_handle)
  : O.code Ideal.simulator_request Ideal.simulator_response (E.result (H.handle & B.state)) =
  if not (Dep.is_output n) then O.sample (B.step p (EP.endpoint limit) (B.Set n at_level target honest key) local)
  else if H.name_of target <> n || not (K.acceptable target key) ||
    (match at_level with | None -> false | Some level -> H.level target <> level)
  then O.Fail
  else match source with
  | None -> O.Fail
  | Some h ->
    if H.name_of h <> n || H.algorithm h <> key.K.algorithm then O.Fail
    else Simulator.issue_output h target honest key local

let program_normalized (p:C.primitives) (limit:nat) (original:Core.request) (n:name) (at_level:option nat)
  (target:H.handle) (honest:bool) (key:K.tagged) (local:B.state)
  : Lemma
      (Simulator.backend p limit original (B.Set n at_level target honest key) local ==
        set_program p limit n at_level target honest key local (Simulator.source original))
  = assert (Simulator.backend p limit original (B.Set n at_level target honest key) local ==
      set_program p limit n at_level target honest key local (Simulator.source original))
      by (FStar.Tactics.trefl ())

let issued_program (p:C.primitives) (limit:nat) (n:Dep.output_name) (at_level:option nat)
  (h h':Log.named_handle n) (honest:bool) (key:K.tagged) (local:B.state)
  : Lemma
      (requires K.acceptable h key /\ K.acceptable h' key /\
        (match at_level with | None -> True | Some l -> l == H.level h'))
      (ensures set_program p limit n at_level h' honest key local (Some h) ==
        Simulator.issue_output h h' honest key local)
  = ()

let correspondence (p:C.primitives) (limit:nat) (original:Core.request) (n:Dep.output_name)
  (h h':Log.named_handle n) (at_level:option nat) (honest:bool) (key:K.tagged)
  (local:B.state) (remote:Ideal.state)
  (test:E.result (H.handle & (B.state & Ideal.state)) -> Tot real)
  : Lemma
      (requires Simulator.source original == Some h /\ K.acceptable h key /\ K.acceptable h' key /\
        (match at_level with | None -> True | Some l -> l == H.level h'))
      (ensures D.expect (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step
          (B.Set n at_level h' honest key) (local,remote)) test ==
        D.expect (D.map (lift local remote n h')
          (K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (remote n))) test)
  = let program = Simulator.issue_output h h' honest key local in
    program_normalized p limit original n at_level h' honest key local;
    issued_program p limit n at_level h h' honest key local;
    assert (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step
        (B.Set n at_level h' honest key) (local,remote) ==
      D.map Context.merge (E.run (Simulator.backend p limit original (B.Set n at_level h' honest key) local)
        Ideal.simulator_step remote)) by (FStar.Tactics.trefl ());
    assert (E.run (Simulator.issue_output h h' honest key local)
        Ideal.simulator_step remote ==
      E.bind (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
        (fun pair -> E.run (O.Ret (E.Normal #(H.handle & B.state) (h',local))) Ideal.simulator_step (snd pair)))
      by (FStar.Tactics.trefl ());
    D.expect_map (E.run program Ideal.simulator_step remote) Context.merge test;
    E.expect_bind (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
      (fun pair -> E.run (O.Ret (E.Normal #(H.handle & B.state) (h',local))) Ideal.simulator_step (snd pair))
      (fun x -> test (Context.merge x));
    D.expect_ext (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
      (fun x -> match x with
       | E.Win -> test (Context.merge (E.Win #(E.result (H.handle & B.state) & Ideal.state)))
       | E.Normal pair -> D.expect
           (E.run (O.Ret (E.Normal #(H.handle & B.state) (h',local))) Ideal.simulator_step (snd pair))
           (fun x -> test (Context.merge x)))
      (fun x -> test (returned local h' x));
    assert (D.expect (E.run program Ideal.simulator_step remote) (fun x -> test (Context.merge x)) ==
      D.expect (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
        (fun x -> test (returned local h' x)));
    assert (D.expect (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step
        (B.Set n at_level h' honest key) (local,remote)) test ==
      D.expect (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
        (fun x -> test (returned local h' x)));
    Ideal.issuance_at n h honest key remote;
    Ideal.issuance_response h honest key;
    let d = K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (remote n) in
    // Both branches return unit, but inferred conditional response types give distinct SMT closures.
    let score : E.result (unit & Ideal.state) -> Tot real = fun x -> test (returned local h' x) in
    D.expect_ext (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
      (fun x -> test (returned local h' x)) score;
    D.expect_ext (D.map (Ideal.finish remote n) d) (fun x -> test (returned local h' x)) score;
    assert (D.expect (Ideal.simulator_step (if honest then Ideal.Sample h else Ideal.Supply h key.K.value) remote)
        (fun x -> test (returned local h' x)) ==
      D.expect (D.map (Ideal.finish remote n) d) (fun x -> test (returned local h' x)));
    D.expect_map d (Ideal.finish remote n) (fun x -> test (returned local h' x));
    D.expect_map d (lift local remote n h') test;
    let per_result (x:E.result (H.handle & K.state n)) : Lemma
      (test (returned local h' (Ideal.finish remote n x)) == test (lift local remote n h' x))
      = match x with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro per_result;
    D.expect_ext d (fun x -> test (returned local h' (Ideal.finish remote n x)))
      (fun x -> test (lift local remote n h' x))

let preserved (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state) (n:Dep.output_name)
  (h h':Log.named_handle n) (original canonical:E.result (H.handle & K.state n))
  : Lemma
      (requires State.backend m s (local,remote) /\ Store.result m h h' original canonical)
      (ensures Simulation.related (State.backend m) (B.lift_store s n canonical) (lift local remote n h' original))
  = match original,canonical with
    | E.Normal (_,next),E.Normal (_,next') ->
      State.replace s n next';
      let per_name (other:Dep.output_name) : Lemma
        (Store.related m ((Ideal.put remote n next) other) ((B.replace s n next').stores other))
        = if other <> n then B.replace_frame s n other next' H.ZeroSalt in
      FStar.Classical.forall_intro per_name
    | _ -> ()

let joint (n:Dep.output_name) (h h':Log.named_handle n) (honest:bool) (key:K.tagged)
  (s:B.state) (local:B.state) (remote:Ideal.state) =
  D.map (fun pair -> B.lift_store s n (fst pair),lift local remote n h' (snd pair))
    (D.map (fun pair -> snd pair,fst pair) (Store.set_joint h h' honest key (remote n) (s.stores n)))

let call (p:C.primitives) (limit:nat) (original:Core.request) (n:Dep.output_name)
  (h h':Log.named_handle n) (at_level:option nat) (honest:bool) (key:K.tagged)
  (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires State.backend m s (local,remote) /\ Sep.injective m n /\ m h == Some h' /\
        Simulator.source original == Some h /\ K.acceptable h key /\ K.acceptable h' key /\
        H.level h' <= limit /\ (match at_level with | None -> True | Some l -> l == H.level h'))
      (ensures G.joint_valid (B.step p (EP.endpoint limit) (B.Set n at_level h' honest key) s)
        (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step
          (B.Set n at_level h' honest key) (local,remote))
        (joint n h h' honest key s local remote) (Simulation.related (State.backend m)))
  = Store.set m h h' honest key (remote n) (s.stores n);
    let left = K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (remote n) in
    let right = K.set true Log.F Log.NoMap (Some (H.level h')) h' honest key (s.stores n) in
    let pair = Store.set_joint h h' honest key (remote n) (s.stores n) in
    R.swap_rule left right pair (Store.result m h h');
    let per_pair (x:E.result (H.handle & K.state n)) (y:E.result (H.handle & K.state n){Store.result m h h' y x})
      : Lemma (Simulation.related (State.backend m) (B.lift_store s n x) (lift local remote n h' y))
      = preserved m s local remote n h h' y x in
    FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (per_pair x));
    R.map_rule right left (D.map (fun pair -> snd pair,fst pair) pair)
      (fun x y -> Store.result m h h' y x) (B.lift_store s n) (lift local remote n h')
      (Simulation.related (State.backend m));
    normalized p limit n at_level h' honest key s;
    FStar.Classical.forall_intro (fun test -> correspondence p limit original n h h' at_level honest key local remote test);
    R.equivalent_marginals (D.map (B.lift_store s n) right)
      (B.step p (EP.endpoint limit) (B.Set n at_level h' honest key) s)
      (D.map (lift local remote n h') left)
      (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step (B.Set n at_level h' honest key) (local,remote))
      (joint n h h' honest key s local remote) (Simulation.related (State.backend m))

let support (p:C.primitives) (limit:nat) (n:Dep.output_name)
  (h h':Log.named_handle n) (at_level:option nat) (honest:bool) (key:K.tagged)
  (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  (post:E.result (H.handle & B.state) -> prop)
  : Lemma
      (requires State.backend m s (local,remote) /\ Sep.injective m n /\ m h == Some h' /\
        K.acceptable h key /\ K.acceptable h' key /\ H.level h' <= limit /\
        (match at_level with | None -> True | Some l -> l == H.level h') /\
        D.supported (B.step p (EP.endpoint limit) (B.Set n at_level h' honest key) s) post)
      (ensures D.supported (joint n h h' honest key s local remote) (fun pair -> post (fst pair)))
  = normalized p limit n at_level h' honest key s;
    Support.map_iff (K.set true Log.F Log.NoMap (Some (H.level h')) h' honest key (s.stores n))
      (B.lift_store s n) post;
    Store.set_support m h h' honest key (remote n) (s.stores n) (fun x -> post (B.lift_store s n x));
    let pairs = Store.set_joint h h' honest key (remote n) (s.stores n) in
    D.supported_mono pairs (fun pair -> post (B.lift_store s n (snd pair)))
      (fun pair -> post (B.lift_store s n (fst (snd pair,fst pair))));
    D.supported_map pairs (fun pair -> snd pair,fst pair) (fun pair -> post (B.lift_store s n (fst pair)));
    D.supported_mono (D.map (fun pair -> snd pair,fst pair) pairs)
      (fun pair -> post (B.lift_store s n (fst pair)))
      (fun pair -> post (fst (B.lift_store s n (fst pair),lift local remote n h' (snd pair))));
    D.supported_map (D.map (fun pair -> snd pair,fst pair) pairs)
      (fun pair -> B.lift_store s n (fst pair),lift local remote n h' (snd pair))
      (fun pair -> post (fst pair))
