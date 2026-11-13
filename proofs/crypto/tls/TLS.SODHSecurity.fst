module TLS.SODHSecurity

open FStar.Real
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module R = TLS.SODHReduction
module J = TLS.SODHState
module S = TLS.SODHSimulation
module Soundness = TLS.SODHSoundness
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pruned_probability (p:C.primitives) (background:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (bit:bool) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (E.observe (R.adversary p background parse dh max_level a on_win)
          (S.remote_step p dh max_level bit) (D.Return B.initial) on_win) (fun b -> b) ==
       D.probability (E.observe (O.link a (Check.implementation parse dh bit max_level))
          (Pruning.step p (R.hybrid_policy background)) (D.Return B.initial) on_win) (fun b -> b))
  = let score = fun (x:E.result (bool & B.state)) -> D.indicator (fun b -> b) (E.resolve on_win x) in
    J.initial_join ();
    Soundness.run_sound p background dh max_level bit (O.link a (Check.front parse)) B.initial B.initial score;
    Context.resolve_observe
      (Context.reduce (O.link a (Check.front parse)) (R.implementation p background dh max_level) B.initial)
      (S.remote_step p dh max_level bit) B.initial on_win (D.indicator (fun b -> b));
    E.observe_return (O.link a (Check.implementation parse dh bit max_level))
      (Pruning.step p (R.hybrid_policy background)) B.initial on_win;
    D.expect_map (E.run (O.link a (Check.implementation parse dh bit max_level))
      (Pruning.step p (R.hybrid_policy background)) B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    Check.front_sound parse dh bit max_level a (Pruning.step p (R.hybrid_policy background)) B.initial score;
    D.expect_ext (E.run
      (Context.reduce (O.link a (Check.front parse)) (R.implementation p background dh max_level) B.initial)
      (S.remote_step p dh max_level bit) B.initial)
      (fun x -> score (Projection.result J.join (Context.merge x)))
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win (Context.merge x)))

let probability_correspondence (p:C.primitives) (background:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (bit:bool) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.sodh_observe p dh max_level bit
          (R.adversary p background parse dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Check.observe p parse dh (R.hybrid_policy background) bit max_level a on_win) (fun b -> b))
  = assert (S.remote_step p dh max_level bit ==
      (fun q state -> E.run (PG.sodh_implementation dh max_level bit q) (Pruning.step p PG.sodh_policy) state))
      by (FStar.Tactics.trefl ());
    Pruning.probability_sound p PG.sodh_policy
      (O.link (R.adversary p background parse dh max_level a on_win) (PG.sodh_implementation dh max_level bit)) on_win;
    E.observe_link (R.adversary p background parse dh max_level a on_win)
      (PG.sodh_implementation dh max_level bit) (Pruning.step p PG.sodh_policy)
      B.initial on_win (D.indicator (fun b -> b));
    pruned_probability p background parse dh max_level bit a on_win;
    Pruning.probability_sound p (R.hybrid_policy background)
      (O.link a (Check.implementation parse dh bit max_level)) on_win

let tls_sodh_hop (p:C.primitives) (background:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool) (epsilon:real)
  : Lemma
      (requires G.indistinguishable
        (PG.sodh_observe p dh max_level false (R.adversary p background parse dh max_level a on_win) on_win)
        (PG.sodh_observe p dh max_level true (R.adversary p background parse dh max_level a on_win) on_win)
        (fun b -> b) epsilon)
      (ensures G.indistinguishable
        (Check.observe p parse dh (R.hybrid_policy background) false max_level a on_win)
        (Check.observe p parse dh (R.hybrid_policy background) true max_level a on_win)
        (fun b -> b) epsilon)
  = probability_correspondence p background parse dh max_level false a on_win;
    probability_correspondence p background parse dh max_level true a on_win
