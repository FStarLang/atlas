module TLS.OutputEquivalence

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Endpoint = TLS.EndpointState
module EP = TLS.EndpointPolicies
module History = TLS.MappingHistory
module MappedHistory = TLS.MappingEndpointHistory
module Coverage = TLS.MappingCoverage
module Evidence = TLS.MappingEvidence
module MappingFront = TLS.MappingFront
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Mapped = TLS.OutputMappedSimulation
module Front = TLS.OutputFrontSimulation
module Semantics = TLS.OutputIdealSemantics
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module G = SSProve.Game
module Context = SSProve.Context
module Access = SSProve.Access
module Simulation = SSProve.StoppedSimulation
module Coupled = SSProve.CoupledExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let initial (parse:Check.transcript) (limit:nat)
  : Lemma (Mapped.relation parse limit (Map.initial,B.initial) (Simulator.initial,Ideal.initial))
  = State.initial ();
    Endpoint.initial limit;
    History.initial ();
    Coverage.initial ();
    Evidence.initial parse

let run (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (D.expect (E.run adversary (Front.left_step p dh original_limit limit parse) (Map.initial,B.initial))
          (fun x -> test (E.resolve on_win x)) ==
        D.expect (E.run adversary (Front.right_step p dh original_limit limit parse) (Simulator.initial,Ideal.initial))
          (fun x -> test (E.resolve on_win x)))
  = initial parse limit;
    Access.unrestricted adversary;
    Coupled.valid adversary (fun _ -> true) (Front.left_step p dh original_limit limit parse)
      (Front.right_step p dh original_limit limit parse) (Mapped.relation parse limit)
      (Front.joint p dh original_limit limit parse)
      (fun q left right -> Front.call p dh original_limit limit parse q left right)
      (Map.initial,B.initial) (Simulator.initial,Ideal.initial);
    D.supported_mono
      (Coupled.run adversary (Front.joint p dh original_limit limit parse) (Map.initial,B.initial) (Simulator.initial,Ideal.initial))
      (fun pair -> Simulation.related (Mapped.relation parse limit) (fst pair) (snd pair))
      (fun pair -> test (E.resolve on_win (fst pair)) == test (E.resolve on_win (snd pair)));
    G.coupling_rule
      (E.run adversary (Front.left_step p dh original_limit limit parse) (Map.initial,B.initial))
      (E.run adversary (Front.right_step p dh original_limit limit parse) (Simulator.initial,Ideal.initial))
      (Coupled.run adversary (Front.joint p dh original_limit limit parse) (Map.initial,B.initial) (Simulator.initial,Ideal.initial))
      (fun x -> test (E.resolve on_win x)) (fun x -> test (E.resolve on_win x))

let canonical_observation (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (D.expect (Map.observe p parse dh (EP.endpoint limit) true original_limit limit adversary on_win) test ==
        D.expect (E.run adversary (Front.left_step p dh original_limit limit parse) (Map.initial,B.initial))
          (fun x -> test (E.resolve on_win x)))
  = assert (Map.observe p parse dh (EP.endpoint limit) true original_limit limit adversary on_win ==
      E.observe
        (O.bind (Context.reduce (O.link adversary (Check.front parse)) (Map.implementation original_limit) Map.initial)
          (fun outcome -> O.Ret (E.resolve on_win outcome)))
        (MappedHistory.core_step p dh limit) (D.Return B.initial) on_win) by (FStar.Tactics.trefl ());
    Context.resolve_observe
      (Context.reduce (O.link adversary (Check.front parse)) (Map.implementation original_limit) Map.initial)
      (MappedHistory.core_step p dh limit) B.initial on_win test;
    Context.sound (O.link adversary (Check.front parse)) (Map.implementation original_limit)
      (MappedHistory.core_step p dh limit) Map.initial B.initial (fun x -> test (E.resolve on_win x));
    E.run_link adversary (Check.front parse) (MappingFront.handler p dh original_limit limit)
      (Map.initial,B.initial) (fun x -> test (E.resolve on_win x));
    assert (Front.left_step p dh original_limit limit parse ==
      (fun q s -> E.run (Check.front parse q) (MappingFront.handler p dh original_limit limit) s)) by (FStar.Tactics.trefl ())

let ideal_observation (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (D.expect (Simulator.observe p dh original_limit limit parse adversary on_win) test ==
        D.expect (E.run adversary (Front.right_step p dh original_limit limit parse) (Simulator.initial,Ideal.initial))
          (fun x -> test (E.resolve on_win x)))
  = assert (Simulator.observe p dh original_limit limit parse adversary on_win ==
      E.observe
        (O.bind
          (Context.reduce #Core.request #Ideal.request #bool #(Map.table & B.state) #Core.response #Ideal.response adversary
            (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse)) Simulator.initial)
          (fun result -> O.Ret (E.resolve on_win result)))
        Ideal.step (D.Return Ideal.initial) on_win) by (FStar.Tactics.trefl ());
    Context.resolve_observe #Ideal.request #(Map.table & B.state) #Ideal.state #Ideal.response
      (Context.reduce #Core.request #Ideal.request #bool #(Map.table & B.state) #Core.response #Ideal.response adversary
        (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse)) Simulator.initial)
      Ideal.step Ideal.initial on_win test;
    Context.sound #Core.request #Ideal.request #bool #(Map.table & B.state) #Ideal.state #Core.response #Ideal.response
      adversary (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse))
      Ideal.step Simulator.initial Ideal.initial (fun x -> test (E.resolve on_win x));
    assert (Semantics.step p dh original_limit limit parse ==
      Context.interpret #Core.request #Ideal.request #(Map.table & B.state) #Ideal.state #Core.response #Ideal.response
        (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse)) Ideal.step)
      by (FStar.Tactics.trefl ());
    Semantics.run p dh original_limit limit parse adversary (Simulator.initial,Ideal.initial)
      (fun x -> test (E.resolve on_win x))

let probability (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (Map.observe p parse dh (EP.endpoint limit) true original_limit limit adversary on_win) (fun b -> b) ==
        D.probability (Simulator.observe p dh original_limit limit parse adversary on_win) (fun b -> b))
  = canonical_observation p dh original_limit limit parse adversary on_win (D.indicator (fun b -> b));
    ideal_observation p dh original_limit limit parse adversary on_win (D.indicator (fun b -> b));
    run p dh original_limit limit parse adversary on_win (D.indicator (fun b -> b))

let endpoint (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (ER.final (RH.context p parse dh original_limit limit adversary on_win false)) (fun b -> b) ==
        D.probability (Simulator.observe p dh original_limit limit parse adversary on_win) (fun b -> b))
  = ER.no_wins (RH.context p parse dh original_limit limit adversary on_win false) on_win;
    Map.core_probability p parse dh (EP.endpoint limit) true original_limit limit adversary on_win;
    probability p dh original_limit limit parse adversary on_win
