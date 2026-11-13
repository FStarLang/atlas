module TLS.ExtractSecurity

open FStar.Real
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module R = TLS.ExtractReduction
module J = TLS.ExtractState
module S = TLS.ExtractSimulation
module Soundness = TLS.ExtractSoundness
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pruned_probability (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (E.observe (R.adversary p background target level parse dh max_level a on_win)
          (S.remote_step p target level bit) (D.Return B.initial) on_win) (fun b -> b) ==
       D.probability (E.observe (O.link a (Check.implementation parse dh true max_level))
          (Pruning.step p (R.hybrid_policy background target level bit))
          (D.Return B.initial) on_win) (fun b -> b))
  = let score = fun (x:E.result (bool & B.state)) -> D.indicator (fun b -> b) (E.resolve on_win x) in
    J.initial_join target level;
    Soundness.run_sound p background target level bit dh max_level
      (O.link a (Check.front parse)) B.initial B.initial score;
    Context.resolve_observe
      (Context.reduce (O.link a (Check.front parse)) (R.implementation p background target level dh max_level) B.initial)
      (S.remote_step p target level bit) B.initial on_win (D.indicator (fun b -> b));
    E.observe_return (O.link a (Check.implementation parse dh true max_level))
      (Pruning.step p (R.hybrid_policy background target level bit)) B.initial on_win;
    D.expect_map (E.run (O.link a (Check.implementation parse dh true max_level))
      (Pruning.step p (R.hybrid_policy background target level bit)) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    Check.front_sound parse dh true max_level a
      (Pruning.step p (R.hybrid_policy background target level bit)) B.initial score;
    D.expect_ext (E.run
      (Context.reduce (O.link a (Check.front parse)) (R.implementation p background target level dh max_level) B.initial)
      (S.remote_step p target level bit) B.initial)
      (fun x -> score (Projection.result (J.join target level) (Context.merge x)))
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win (Context.merge x)))

let probability_correspondence (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.xt_observe p target level bit
          (R.adversary p background target level parse dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Check.observe p parse dh (R.hybrid_policy background target level bit)
          true max_level a on_win) (fun b -> b))
  = assert (S.remote_step p target level bit ==
      (fun q state -> E.run (PG.xt_implementation target level q)
        (Pruning.step p (PG.xt_policy target level bit)) state)) by (FStar.Tactics.trefl ());
    Pruning.probability_sound p (PG.xt_policy target level bit)
      (O.link (R.adversary p background target level parse dh max_level a on_win)
        (PG.xt_implementation target level)) on_win;
    E.observe_link (R.adversary p background target level parse dh max_level a on_win)
      (PG.xt_implementation target level) (Pruning.step p (PG.xt_policy target level bit))
      B.initial on_win (D.indicator (fun b -> b));
    pruned_probability p background target level bit parse dh max_level a on_win;
    Pruning.probability_sound p (R.hybrid_policy background target level bit)
      (O.link a (Check.implementation parse dh true max_level)) on_win

let tls_extract_hop (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool) (epsilon:real)
  : Lemma
      (requires G.indistinguishable
        (PG.xt_observe p target level false (R.adversary p background target level parse dh max_level a on_win) on_win)
        (PG.xt_observe p target level true (R.adversary p background target level parse dh max_level a on_win) on_win)
        (fun b -> b) epsilon)
      (ensures G.indistinguishable
        (Check.observe p parse dh (R.hybrid_policy background target level false) true max_level a on_win)
        (Check.observe p parse dh (R.hybrid_policy background target level true) true max_level a on_win)
        (fun b -> b) epsilon)
  = probability_correspondence p background target level false parse dh max_level a on_win;
    probability_correspondence p background target level true parse dh max_level a on_win
