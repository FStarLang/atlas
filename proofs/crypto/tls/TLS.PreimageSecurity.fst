module TLS.PreimageSecurity

open FStar.Real
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module R = TLS.PreimageReduction
module J = TLS.PreimageState
module S = TLS.PreimageSimulation
module Soundness = TLS.PreimageSoundness
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pruned_probability (p:C.primitives) (background:B.policy) (family:PG.pi_family) (strong:bool)
  (parse:Check.transcript) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (E.observe (R.adversary p background family parse dh randomize_dh max_level a on_win)
          (S.remote_step p family max_level strong) (D.Return B.initial) on_win) (fun b -> b) ==
       D.probability (E.observe (O.link a (Check.implementation parse dh randomize_dh max_level))
          (Pruning.step p (R.hybrid_policy background family max_level strong))
          (D.Return B.initial) on_win) (fun b -> b))
  = let score = fun (x:E.result (bool & B.state)) -> D.indicator (fun b -> b) (E.resolve on_win x) in
    J.initial_join family max_level;
    Soundness.run_sound p background family strong dh randomize_dh max_level
      (O.link a (Check.front parse)) B.initial B.initial score;
    Context.resolve_observe
      (Context.reduce (O.link a (Check.front parse))
        (R.implementation p background family dh randomize_dh max_level) B.initial)
      (S.remote_step p family max_level strong) B.initial on_win (D.indicator (fun b -> b));
    E.observe_return (O.link a (Check.implementation parse dh randomize_dh max_level))
      (Pruning.step p (R.hybrid_policy background family max_level strong)) B.initial on_win;
    D.expect_map (E.run (O.link a (Check.implementation parse dh randomize_dh max_level))
      (Pruning.step p (R.hybrid_policy background family max_level strong)) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    Check.front_sound parse dh randomize_dh max_level a
      (Pruning.step p (R.hybrid_policy background family max_level strong)) B.initial score;
    D.expect_ext (E.run
      (Context.reduce (O.link a (Check.front parse))
        (R.implementation p background family dh randomize_dh max_level) B.initial)
      (S.remote_step p family max_level strong) B.initial)
      (fun x -> score (Projection.result (J.join family max_level) (Context.merge x)))
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win (Context.merge x)))

let probability_correspondence (p:C.primitives) (background:B.policy) (family:PG.pi_family) (strong:bool)
  (parse:Check.transcript) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.pi_observe p family max_level strong
          (R.adversary p background family parse dh randomize_dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Check.observe p parse dh (R.hybrid_policy background family max_level strong)
          randomize_dh max_level a on_win) (fun b -> b))
  = assert (S.remote_step p family max_level strong ==
      (fun q state -> E.run (PG.pi_implementation family max_level q)
        (Pruning.step p (PG.pi_policy family strong)) state)) by (FStar.Tactics.trefl ());
    Pruning.probability_sound p (PG.pi_policy family strong)
      (O.link (R.adversary p background family parse dh randomize_dh max_level a on_win)
        (PG.pi_implementation family max_level)) on_win;
    E.observe_link (R.adversary p background family parse dh randomize_dh max_level a on_win)
      (PG.pi_implementation family max_level) (Pruning.step p (PG.pi_policy family strong))
      B.initial on_win (D.indicator (fun b -> b));
    pruned_probability p background family strong parse dh randomize_dh max_level a on_win;
    Pruning.probability_sound p (R.hybrid_policy background family max_level strong)
      (O.link a (Check.implementation parse dh randomize_dh max_level)) on_win

let tls_preimage_hop (p:C.primitives) (background:B.policy) (family:PG.pi_family)
  (parse:Check.transcript) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool) (epsilon:real)
  : Lemma
      (requires G.indistinguishable
        (PG.pi_observe p family max_level false
          (R.adversary p background family parse dh randomize_dh max_level a on_win) on_win)
        (PG.pi_observe p family max_level true
          (R.adversary p background family parse dh randomize_dh max_level a on_win) on_win)
        (fun b -> b) epsilon)
      (ensures G.indistinguishable
        (Check.observe p parse dh (R.hybrid_policy background family max_level false) randomize_dh max_level a on_win)
        (Check.observe p parse dh (R.hybrid_policy background family max_level true) randomize_dh max_level a on_win)
        (fun b -> b) epsilon)
  = probability_correspondence p background family false parse dh randomize_dh max_level a on_win;
    probability_correspondence p background family true parse dh randomize_dh max_level a on_win
