module TLS.MappingIntroduction

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Cost = TLS.MappingCost
module MS = TLS.MappingSimulation
module MI = TLS.MappingInvariant
module Calls = TLS.MappingCalls
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module Q = SSProve.QueryBound
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation
module Indexed = SSProve.IndexedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

#push-options "--fuel 0 --ifuel 0"
let run (#a:Type0) (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit:nat)
  (program:O.code Core.request Core.response a) (budget:nat) (test:a -> Tot real) (on_win:real)
  : Lemma
      (requires Q.bounded program budget /\ budget <= canonical_limit)
      (ensures
        D.expect (E.run program (MS.core_step p Core.real_policy dh original_limit) B.initial)
          (Simulation.score test on_win) ==
        D.expect (E.run program (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit) (Map.initial,B.initial))
          (Simulation.score test on_win))
  = MI.initial p;
    let per_step (request:Core.request) (index:nat{index < budget}) (original:B.state)
      (mapped:(Map.table & B.state){MI.invariant p index original mapped}) : Lemma
      (G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit request original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit request mapped)
        (Calls.joint p dh original_limit request (fst mapped) original (snd mapped))
        (Simulation.related (MI.invariant p (index+1))))
      = let m,canonical = mapped in
        Calls.step p dh original_limit canonical_limit index request m original canonical in
    Indexed.run_equivalence program budget 0
      (MS.core_step p Core.real_policy dh original_limit)
      (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit)
      (MI.invariant p)
      (fun _ request original mapped -> Calls.joint p dh original_limit request (fst mapped) original (snd mapped))
      per_step
      B.initial (Map.initial,B.initial) test on_win
#pop-options

let resolved (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit:nat)
  (program:O.code Core.request Core.response bool) (budget:nat) (test:bool -> Tot real) (on_win:bool)
  : Lemma
      (requires Q.bounded program budget /\ budget <= canonical_limit)
      (ensures
        D.expect (E.run program (MS.core_step p Core.real_policy dh original_limit) B.initial)
          (fun x -> test (E.resolve on_win x)) ==
        D.expect (E.run program (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit) (Map.initial,B.initial))
          (fun x -> test (E.resolve on_win x)))
  = run p dh original_limit canonical_limit program budget test (test on_win);
    D.expect_ext (E.run program (MS.core_step p Core.real_policy dh original_limit) B.initial)
      (Simulation.score test (test on_win)) (fun x -> test (E.resolve on_win x));
    D.expect_ext (E.run program (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit) (Map.initial,B.initial))
      (Simulation.score test (test on_win)) (fun x -> test (E.resolve on_win x))

let probability (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (original_limit canonical_limit:nat) (adversary:O.code Core.request Core.response bool)
  (budget:nat) (on_win:bool)
  : Lemma
      (requires Q.bounded adversary budget /\ 2*budget <= canonical_limit)
      (ensures
        D.probability (Check.observe p parse dh Core.real_policy false original_limit adversary on_win) (fun b -> b) ==
        D.probability (Map.observe p parse dh Map.canonical_policy false original_limit canonical_limit adversary on_win) (fun b -> b))
  = let program = O.link adversary (Check.front parse) in
    let test = D.indicator (fun b -> b) in
    assert (MS.core_step p Core.real_policy dh original_limit ==
      (fun request state -> E.run (Core.implementation dh false original_limit request) (B.step p Core.real_policy) state))
      by (FStar.Tactics.trefl ());
    assert (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit ==
      Context.interpret (Map.implementation original_limit) (MS.core_step p Map.canonical_policy dh canonical_limit))
      by (FStar.Tactics.trefl ());
    assert (Map.observe p parse dh Map.canonical_policy false original_limit canonical_limit adversary on_win ==
      E.observe
        (O.bind (Context.reduce (O.link adversary (Check.front parse)) (Map.implementation original_limit) Map.initial)
          (fun outcome -> O.Ret (E.resolve on_win outcome)))
        (MS.core_step p Map.canonical_policy dh canonical_limit) (D.Return B.initial) on_win)
      by (FStar.Tactics.trefl ());
    Cost.checked parse adversary budget;
    resolved p dh original_limit canonical_limit program (2*budget) test on_win;
    Check.front_probability p Core.real_policy parse dh false original_limit adversary on_win;
    E.observe_return (O.link program (Core.implementation dh false original_limit))
      (B.step p Core.real_policy) B.initial on_win;
    D.expect_map (E.run (O.link program (Core.implementation dh false original_limit)) (B.step p Core.real_policy) B.initial)
      (E.resolve on_win) test;
    E.run_link program (Core.implementation dh false original_limit) (B.step p Core.real_policy) B.initial
      (fun x -> test (E.resolve on_win x));
    Context.sound program (Map.implementation original_limit) (MS.core_step p Map.canonical_policy dh canonical_limit)
      Map.initial B.initial (fun x -> test (E.resolve on_win x));
    Context.resolve_observe (Context.reduce program (Map.implementation original_limit) Map.initial)
      (MS.core_step p Map.canonical_policy dh canonical_limit) B.initial on_win test
