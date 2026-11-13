module TLS.OutputCoreSimulation

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module EP = TLS.EndpointPolicies
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Backend = TLS.OutputBackendSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module R = SSProve.Relational
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation
module Coupled = SSProve.CoupledExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let joint (p:C.primitives) (dh:Core.dh) (limit:nat) (original q:Core.request)
  (s:B.state) (simulated:B.state & Ideal.state) =
  Coupled.run (Core.implementation dh true limit q) (Backend.joint p limit original) s simulated

let interpretation (p:C.primitives) (dh:Core.dh) (limit:nat) (original q:Core.request)
  (local:B.state) (remote:Ideal.state)
  (test:E.result (Core.response q & (B.state & Ideal.state)) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (Simulator.canonical p dh limit original) Ideal.simulator_step q (local,remote)) test ==
        D.expect (E.run (Core.implementation dh true limit q)
          (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step) (local,remote)) test)
  = D.expect_map (E.run (Simulator.canonical p dh limit original q local) Ideal.simulator_step remote)
      Context.merge test;
    Context.sound (Core.implementation dh true limit q) (Simulator.backend p limit original)
      Ideal.simulator_step local remote test

let call (p:C.primitives) (dh:Core.dh) (limit:nat) (original:Core.request)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (s:B.state) (simulated:B.state & Ideal.state)
  : Lemma
      (requires Backend.separated m /\ Backend.aligned m original q /\ State.backend m s simulated)
      (ensures G.joint_valid (E.run (Core.implementation dh true limit q) (B.step p (EP.endpoint limit)) s)
        (Context.interpret (Simulator.canonical p dh limit original) Ideal.simulator_step q simulated)
        (joint p dh limit original q s simulated) (Simulation.related (State.backend m)))
  = Backend.access dh limit original m q;
    Coupled.valid (Core.implementation dh true limit q) (Backend.allowed limit original m)
      (B.step p (EP.endpoint limit)) (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step)
      (State.backend m) (Backend.joint p limit original)
      (fun request before after -> Backend.call p limit original m request before after) s simulated;
    FStar.Classical.forall_intro (fun test -> interpretation p dh limit original q (fst simulated) (snd simulated) test);
    R.equivalent_marginals
      (E.run (Core.implementation dh true limit q) (B.step p (EP.endpoint limit)) s)
      (E.run (Core.implementation dh true limit q) (B.step p (EP.endpoint limit)) s)
      (E.run (Core.implementation dh true limit q)
        (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step) simulated)
      (Context.interpret (Simulator.canonical p dh limit original) Ideal.simulator_step q simulated)
      (joint p dh limit original q s simulated) (Simulation.related (State.backend m))

let support (p:C.primitives) (dh:Core.dh) (limit:nat) (original:Core.request)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (s:B.state) (simulated:B.state & Ideal.state)
  (post:E.result (Core.response q & B.state) -> prop)
  : Lemma
      (requires Backend.separated m /\ Backend.aligned m original q /\ State.backend m s simulated /\
        D.supported (E.run (Core.implementation dh true limit q) (B.step p (EP.endpoint limit)) s) post)
      (ensures D.supported (joint p dh limit original q s simulated) (fun pair -> post (fst pair)))
  = Backend.access dh limit original m q;
    Coupled.support (Core.implementation dh true limit q) (Backend.allowed limit original m)
      (B.step p (EP.endpoint limit)) (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step)
      (State.backend m) (Backend.joint p limit original)
      (fun request before after -> Backend.call p limit original m request before after)
      (fun request before after post -> Backend.support p limit original m request before after post)
      s simulated post
