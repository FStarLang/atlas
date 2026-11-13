module TLS.ExpandSecurity

open FStar.Real
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module R = TLS.ExpandReduction
module J = TLS.ExpandState
module S = TLS.ExpandSimulation
module Soundness = TLS.ExpandSoundness
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Access = SSProve.Access
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let front_sound = Check.front_sound

let pruned_probability (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (E.observe
          (R.adversary p background representative level parse dh randomize_dh max_level a on_win)
          (S.remote_step p representative level bit) (D.Return B.initial) on_win) (fun b -> b) ==
       D.probability (E.observe (O.link a (Check.implementation parse dh randomize_dh max_level))
          (Pruning.step p (R.hybrid_policy background representative level bit))
          (D.Return B.initial) on_win) (fun b -> b))
  = let score = fun (x:E.result (bool & B.state)) -> D.indicator (fun b -> b) (E.resolve on_win x) in
    J.initial_join representative level;
    Soundness.run_sound p background representative level bit dh randomize_dh max_level
      (O.link a (Check.front parse)) B.initial B.initial score;
    Context.resolve_observe
      (Context.reduce (O.link a (Check.front parse))
        (R.implementation p background representative level dh randomize_dh max_level) B.initial)
      (S.remote_step p representative level bit) B.initial on_win (D.indicator (fun b -> b));
    E.observe_return (O.link a (Check.implementation parse dh randomize_dh max_level))
      (Pruning.step p (R.hybrid_policy background representative level bit)) B.initial on_win;
    D.expect_map (E.run (O.link a (Check.implementation parse dh randomize_dh max_level))
      (Pruning.step p (R.hybrid_policy background representative level bit)) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    front_sound parse dh randomize_dh max_level a
      (Pruning.step p (R.hybrid_policy background representative level bit)) B.initial score;
    D.expect_ext (E.run
      (Context.reduce (O.link a (Check.front parse))
        (R.implementation p background representative level dh randomize_dh max_level) B.initial)
      (S.remote_step p representative level bit) B.initial)
      (fun x -> score (Projection.result (J.join representative level) (Context.merge x)))
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win (Context.merge x)))

let probability_correspondence (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.xp_observe p representative level bit
          (R.adversary p background representative level parse dh randomize_dh max_level a on_win) on_win)
          (fun b -> b) ==
       D.probability (Check.observe p parse dh (R.hybrid_policy background representative level bit)
          randomize_dh max_level a on_win) (fun b -> b))
  = assert (S.remote_step p representative level bit ==
      (fun q state -> E.run (PG.xp_implementation representative level q)
        (Pruning.step p (PG.xp_policy representative level bit)) state))
      by (FStar.Tactics.trefl ());
    Pruning.probability_sound p (PG.xp_policy representative level bit)
      (O.link (R.adversary p background representative level parse dh randomize_dh max_level a on_win)
        (PG.xp_implementation representative level)) on_win;
    E.observe_link
      (R.adversary p background representative level parse dh randomize_dh max_level a on_win)
      (PG.xp_implementation representative level)
      (Pruning.step p (PG.xp_policy representative level bit)) B.initial on_win (D.indicator (fun b -> b));
    pruned_probability p background representative level bit parse dh randomize_dh max_level a on_win;
    Pruning.probability_sound p (R.hybrid_policy background representative level bit)
      (O.link a (Check.implementation parse dh randomize_dh max_level)) on_win

let tls_expand_hop (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool) (epsilon:real)
  : Lemma
      (requires G.indistinguishable
        (PG.xp_observe p representative level false
          (R.adversary p background representative level parse dh randomize_dh max_level a on_win) on_win)
        (PG.xp_observe p representative level true
          (R.adversary p background representative level parse dh randomize_dh max_level a on_win) on_win)
        (fun b -> b) epsilon)
      (ensures G.indistinguishable
        (Check.observe p parse dh (R.hybrid_policy background representative level false)
          randomize_dh max_level a on_win)
        (Check.observe p parse dh (R.hybrid_policy background representative level true)
          randomize_dh max_level a on_win)
        (fun b -> b) epsilon)
  = probability_correspondence p background representative level false parse dh randomize_dh max_level a on_win;
    probability_correspondence p background representative level true parse dh randomize_dh max_level a on_win
