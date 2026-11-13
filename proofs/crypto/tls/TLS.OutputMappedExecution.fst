module TLS.OutputMappedExecution

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Front = TLS.MappingFront
module Checked = TLS.MappingCheckedState
module Evidence = TLS.MappingEvidence
module History = TLS.MappingEndpointHistory
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Preparation = TLS.OutputMapPreparation
module Access = TLS.OutputMappingAccess
module Reduction = TLS.OutputCoreSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module G = SSProve.Game
module R = SSProve.Relational
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation
module Coupled = SSProve.CoupledExecution
module Support = SSProve.Support

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (prepared:Map.table) (canonical:Map.table & B.state) (simulated:Simulator.state & Ideal.state) : prop =
  fst canonical == fst (fst simulated) /\
  State.backend prepared (snd canonical) (snd (fst simulated),snd simulated)

let inner_joint (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request)
  (m:Map.table) (s:B.state) (simulated:B.state & Ideal.state) =
  Coupled.run (Map.implementation original_limit q m) (Reduction.joint p dh limit q) s simulated

let merge_joint (#a:Type0)
  (pairs:D.dist (E.result (E.result (a & Map.table) & B.state) &
    E.result (E.result (a & Map.table) & (B.state & Ideal.state)))) =
  D.map (fun pair -> Context.merge (fst pair),Context.regroup (snd pair)) pairs

let joint (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request)
  (m:Map.table) (s:B.state) (simulated:B.state & Ideal.state) =
  merge_joint (inner_joint p dh original_limit limit q m s simulated)

let right_run (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request)
  (m:Map.table) (local:B.state) (remote:Ideal.state) =
  E.run (Map.implementation original_limit q m)
    (Context.interpret (Simulator.canonical p dh limit q) Ideal.simulator_step) (local,remote)

let step (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request)
  (state:(Map.table & B.state) & Ideal.state)
  : D.dist (E.result (Core.response q & ((Map.table & B.state) & Ideal.state))) =
  Context.interpret (Simulator.mapped p dh original_limit limit) Ideal.simulator_step q state

let interpretation (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (local:B.state) (remote:Ideal.state)
  (test:E.result (Core.response q & (Simulator.state & Ideal.state)) -> Tot real)
  : Lemma
      (D.expect (step p dh original_limit limit q ((m,local),remote)) test ==
        D.expect (right_run p dh original_limit limit q m local remote)
          (fun x -> test (Context.regroup x)))
  = assert (Simulator.mapped p dh original_limit limit q (m,local) ==
      O.bind (Context.reduce (Map.implementation original_limit q m) (Simulator.canonical p dh limit q) local)
        (fun result -> O.Ret (Context.merge result)));
    assert (Context.interpret (Simulator.mapped p dh original_limit limit) Ideal.simulator_step
        q ((m,local),remote) ==
      D.map Context.merge (E.run (Simulator.mapped p dh original_limit limit q (m,local))
        Ideal.simulator_step remote)) by (FStar.Tactics.trefl ());
    D.expect_map (E.run (Simulator.mapped p dh original_limit limit q (m,local)) Ideal.simulator_step remote)
      Context.merge test;
    Context.flatten_sound (Map.implementation original_limit q m) (Simulator.canonical p dh limit q)
      Ideal.simulator_step local remote test;
    D.expect_ext (E.run (Simulator.mapped p dh original_limit limit q (m,local)) Ideal.simulator_step remote)
      (fun (x:E.result (E.result (Core.response q & Simulator.state) & Ideal.state)) -> test (Context.merge x))
      (fun (x:E.result (E.result (Core.response q & (Map.table & B.state)) & Ideal.state)) -> test (Context.merge x))

let regrouped (#a:Type0) (prepared:Map.table)
  (x:E.result (E.result (a & Map.table) & B.state))
  (y:E.result (E.result (a & Map.table) & (B.state & Ideal.state)))
  : Lemma
      (requires Simulation.related (State.backend prepared) x y)
      (ensures Simulation.related (pending prepared) (Context.merge x) (Context.regroup y))
  = match x,y with
    | E.Win,E.Win | E.Normal (E.Win,_),E.Normal (E.Win,_)
    | E.Normal (E.Normal _,_),E.Normal (E.Normal _,_) -> ()
    | _ -> ()

let right_marginal (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (local:B.state) (remote:Ideal.state)
  : Lemma
      (D.equivalent (D.map Context.regroup (right_run p dh original_limit limit q m local remote))
        (step p dh original_limit limit q ((m,local),remote)))
  = let per_test (test:E.result (Core.response q & ((Map.table & B.state) & Ideal.state)) -> Tot real) : Lemma
      (D.expect (D.map Context.regroup (right_run p dh original_limit limit q m local remote)) test ==
        D.expect (step p dh original_limit limit q ((m,local),remote)) test)
      = interpretation p dh original_limit limit q m local remote test;
        D.expect_map (right_run p dh original_limit limit q m local remote) Context.regroup test in
    assert (D.equivalent (D.map Context.regroup (right_run p dh original_limit limit q m local remote))
      (step p dh original_limit limit q ((m,local),remote))) by (
      FStar.Tactics.norm [delta_only [`%D.equivalent]];
      let _ = FStar.Tactics.forall_intro () in
      FStar.Tactics.apply_lemma (quote per_test))

let merge_valid (#a:Type0) (prepared:Map.table)
  (left:D.dist (E.result (E.result (a & Map.table) & B.state)))
  (right:D.dist (E.result (E.result (a & Map.table) & (B.state & Ideal.state))))
  (pairs:D.dist (E.result (E.result (a & Map.table) & B.state) &
    E.result (E.result (a & Map.table) & (B.state & Ideal.state))))
  : Lemma
      (requires G.joint_valid left right pairs (Simulation.related (State.backend prepared)))
      (ensures G.joint_valid (D.map Context.merge left) (D.map Context.regroup right)
        (merge_joint pairs) (Simulation.related (pending prepared)))
  = let per_pair (x:E.result (E.result (a & Map.table) & B.state))
      (y:E.result (E.result (a & Map.table) & (B.state & Ideal.state)){
        Simulation.related (State.backend prepared) x y}) : Lemma
      (Simulation.related (pending prepared) (Context.merge x) (Context.regroup y))
      = regrouped prepared x y in
    FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (per_pair x));
    R.map_rule left right pairs (Simulation.related (State.backend prepared))
      Context.merge Context.regroup (Simulation.related (pending prepared))

let finish (#a:Type0) (prepared:Map.table)
  (left:D.dist (E.result (E.result (a & Map.table) & B.state)))
  (right:D.dist (E.result (E.result (a & Map.table) & (B.state & Ideal.state))))
  (actual_left:D.dist (E.result (a & (Map.table & B.state))))
  (actual_right:D.dist (E.result (a & ((Map.table & B.state) & Ideal.state))))
  (pairs:D.dist (E.result (E.result (a & Map.table) & B.state) &
    E.result (E.result (a & Map.table) & (B.state & Ideal.state))))
  : Lemma
      (requires G.joint_valid left right pairs (Simulation.related (State.backend prepared)) /\
        D.equivalent (D.map Context.merge left) actual_left /\ D.equivalent (D.map Context.regroup right) actual_right)
      (ensures G.joint_valid actual_left actual_right (merge_joint pairs) (Simulation.related (pending prepared)))
  = merge_valid prepared left right pairs;
    R.equivalent_marginals (D.map Context.merge left) actual_left (D.map Context.regroup right) actual_right
      (merge_joint pairs) (Simulation.related (pending prepared))

#push-options "--fuel 1 --ifuel 1"
let call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires Checked.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\
        State.backend m s (local,remote))
      (ensures G.joint_valid (Front.handler p dh original_limit limit q (m,s))
        (step p dh original_limit limit q ((m,local),remote))
        (joint p dh original_limit limit q m s (local,remote))
        (Simulation.related (pending (Preparation.prepared m q))))
  = Preparation.initialized parse limit q m s (local,remote);
    Access.implementation original_limit q m;
    let left = E.run (Map.implementation original_limit q m) (History.core_step p dh limit) s in
    let right = right_run p dh original_limit limit q m local remote in
    Coupled.valid (Map.implementation original_limit q m) (Access.allowed (Preparation.prepared m q) q)
      (History.core_step p dh limit) (Context.interpret (Simulator.canonical p dh limit q) Ideal.simulator_step)
      (State.backend (Preparation.prepared m q)) (Reduction.joint p dh limit q)
      (fun request before after -> Reduction.call p dh limit q request (Preparation.prepared m q) before after) s (local,remote);
    assert (joint p dh original_limit limit q m s (local,remote) ==
      merge_joint (inner_joint p dh original_limit limit q m s (local,remote))) by (FStar.Tactics.trefl ());
    right_marginal p dh original_limit limit q m local remote;
    finish (Preparation.prepared m q) left right (Front.handler p dh original_limit limit q (m,s))
      (step p dh original_limit limit q ((m,local),remote))
      (inner_joint p dh original_limit limit q m s (local,remote))
#pop-options

let merge_support (#a:Type0)
  (pairs:D.dist (E.result (E.result (a & Map.table) & B.state) &
    E.result (E.result (a & Map.table) & (B.state & Ideal.state))))
  (post:E.result (a & (Map.table & B.state)) -> prop)
  : Lemma
      (requires D.supported pairs (fun pair -> post (Context.merge (fst pair))))
      (ensures D.supported (merge_joint pairs) (fun pair -> post (fst pair)))
  = D.supported_mono pairs (fun pair -> post (Context.merge (fst pair)))
      (fun pair -> post (fst (Context.merge (fst pair),Context.regroup (snd pair))));
    D.supported_map pairs (fun pair -> Context.merge (fst pair),Context.regroup (snd pair))
      (fun pair -> post (fst pair))

let support (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  (post:E.result (Core.response q & (Map.table & B.state)) -> prop)
  : Lemma
      (requires Checked.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\
        State.backend m s (local,remote) /\ D.supported (Front.handler p dh original_limit limit q (m,s)) post)
      (ensures D.supported (joint p dh original_limit limit q m s (local,remote)) (fun pair -> post (fst pair)))
  = Preparation.initialized parse limit q m s (local,remote);
    Access.implementation original_limit q m;
    Support.map_iff (E.run (Map.implementation original_limit q m) (History.core_step p dh limit) s) Context.merge post;
    Coupled.support (Map.implementation original_limit q m) (Access.allowed (Preparation.prepared m q) q)
      (History.core_step p dh limit) (Context.interpret (Simulator.canonical p dh limit q) Ideal.simulator_step)
      (State.backend (Preparation.prepared m q)) (Reduction.joint p dh limit q)
      (fun request before after -> Reduction.call p dh limit q request (Preparation.prepared m q) before after)
      (fun request before after predicate -> Reduction.support p dh limit q request (Preparation.prepared m q) before after predicate)
      s (local,remote) (fun result -> post (Context.merge result));
    merge_support (inner_joint p dh original_limit limit q m s (local,remote)) post
