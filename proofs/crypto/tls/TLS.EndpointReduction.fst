module TLS.EndpointReduction

open FStar.Real
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module IR = TLS.PreimageReduction
module CS = TLS.CoreSecurity
module EP = TLS.EndpointPolicies
module NW = TLS.NoWins
module Log = TLS.Log
module R = TLS.RPatternIntroduction
module CR = TLS.CollisionReduction
module Schedule = TLS.HybridSchedule
module Policies = TLS.HybridPolicies
module Policy = TLS.Policy
module Games = TLS.HybridGames
module O = SSProve.Oracle
module D = SSProve.Distribution
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let resolve (c:Games.context) (bit:bool) : Games.context = {c with on_win=bit}

let game (c:Games.context) (policy:B.policy) : D.dist bool =
  Core.observe c.primitives c.dh policy true c.max_level c.adversary c.on_win

let final (c:Games.context) : D.dist bool = game c (EP.endpoint c.max_level)

let preimage_game (c:Games.context) (family:PG.pi_family) (strong:bool) : D.dist bool =
  PG.pi_observe c.primitives family c.max_level strong
    (CS.preimage_adversary c.primitives (EP.no_wins c.max_level) family c.dh true
      c.max_level c.adversary c.on_win) c.on_win

let correspondence (c:Games.context) (family:PG.pi_family) (strong:bool)
  : Lemma
      (D.probability (preimage_game c family strong) (fun b -> b) ==
       D.probability (game c (EP.target c.max_level family strong)) (fun b -> b))
  = CS.preimage_probability c.primitives (EP.no_wins c.max_level) family strong c.dh true
      c.max_level c.adversary c.on_win;
    EP.equivalent c.max_level family strong;
    Policy.core_probability_equal c.primitives (IR.hybrid_policy (EP.no_wins c.max_level) family c.max_level strong)
      (EP.target c.max_level family strong) c.dh true c.max_level c.adversary c.on_win

let preimage_assumptions (c:Games.context) (early outputs:real) : prop =
  G.indistinguishable (preimage_game c PG.EarlySalt false) (preimage_game c PG.EarlySalt true) (fun b -> b) early /\
  G.indistinguishable (preimage_game c PG.Outputs false) (preimage_game c PG.Outputs true) (fun b -> b) outputs

let preimages (c:Games.context) (early outputs:real)
  : Lemma
      (requires preimage_assumptions c early outputs)
      (ensures G.indistinguishable (game c (EP.family_r c.max_level)) (final c) (fun b -> b) (early +. outputs))
  = correspondence c PG.EarlySalt false;
    correspondence c PG.EarlySalt true;
    correspondence c PG.Outputs false;
    correspondence c PG.Outputs true;
    G.triangle (D.probability (game c (EP.family_r c.max_level)) (fun b -> b))
      (D.probability (game c (EP.no_wins c.max_level)) (fun b -> b))
      (D.probability (final c) (fun b -> b)) early outputs

let no_wins (c:Games.context) (bit:bool)
  : Lemma (D.probability (final (resolve c bit)) (fun b -> b) == D.probability (final c) (fun b -> b))
  = assert (forall n. (EP.endpoint c.max_level).pattern n <> Log.R);
    NW.core_probability c.primitives (EP.endpoint c.max_level) c.dh true c.max_level c.adversary bit c.on_win

let collision_game (c:Games.context) (guarded:bool) : D.dist bool =
  CR.primitive_observe c.primitives (if guarded then Schedule.hash_guard else Schedule.no_guard)
    (CR.adversary c.primitives (Schedule.policy false (8*(c.max_level+1)))
      (O.link c.adversary (Core.implementation c.dh true c.max_level)) c.on_win) c.on_win

let collision (c:Games.context) (epsilon:real)
  : Lemma
      (requires G.indistinguishable (collision_game c false) (collision_game c true) (fun b -> b) epsilon)
      (ensures G.indistinguishable (Games.game c false (8*(c.max_level+1))) (game c (EP.base c.max_level))
        (fun b -> b) epsilon)
  = let index = 8*(c.max_level+1) in
    CR.collision_hop c.primitives (Schedule.policy false index) Schedule.no_guard Schedule.hash_guard
      (O.link c.adversary (Core.implementation c.dh true c.max_level)) c.on_win epsilon;
    Policies.guarded_policy index false;
    Policies.guarded_policy index true;
    Policy.core_probability_equal c.primitives (CR.with_reject (Schedule.policy false index) Schedule.no_guard)
      (Schedule.policy false index) c.dh true c.max_level c.adversary c.on_win;
    Policy.core_probability_equal c.primitives (CR.with_reject (Schedule.policy false index) Schedule.hash_guard)
      (Schedule.policy true index) c.dh true c.max_level c.adversary c.on_win

let assumptions (c:Games.context) (hash early outputs:real) : prop =
  G.indistinguishable (collision_game c false) (collision_game c true) (fun b -> b) hash /\
  preimage_assumptions (resolve c false) early outputs /\
  preimage_assumptions (resolve c true) early outputs

let bound (c:Games.context) (hash early outputs:real)
  : Lemma
      (requires assumptions c hash early outputs)
      (ensures G.indistinguishable (Games.game c false (8*(c.max_level+1))) (final c)
        (fun b -> b) (hash +. (early +. outputs)))
  = collision c hash;
    EP.stopping c.max_level;
    R.selected_core_probability c.primitives (EP.base c.max_level) (PG.pi_child PG.EarlySalt)
      c.dh true c.max_level c.adversary c.on_win;
    preimages (resolve c false) early outputs;
    preimages (resolve c true) early outputs;
    no_wins c false;
    no_wins c true;
    R.advantage (D.probability (game c (EP.base c.max_level)) (fun b -> b))
      (D.probability (final c) (fun b -> b))
      (D.probability (game (resolve c false) (EP.family_r c.max_level)) (fun b -> b))
      (D.probability (game (resolve c true) (EP.family_r c.max_level)) (fun b -> b)) (early +. outputs);
    G.triangle (D.probability (Games.game c false (8*(c.max_level+1))) (fun b -> b))
      (D.probability (game c (EP.base c.max_level)) (fun b -> b))
      (D.probability (final c) (fun b -> b)) hash (early +. outputs)
