module TLS.RealHybrid

open FStar.Real
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module DR = TLS.DPatternReduction
module R = TLS.RPatternIntroduction
module CR = TLS.CollisionReduction
module Schedule = TLS.HybridSchedule
module Policies = TLS.HybridPolicies
module Policy = TLS.Policy
module Games = TLS.HybridGames
module KI = TLS.KeyIndependence
module O = SSProve.Oracle
module D = SSProve.Distribution
module G = SSProve.Game
module Q = SSProve.QueryBound

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let context (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win resolved:bool) : Games.context =
  {Games.primitives=p; Games.dh=dh; Games.max_level=canonical_limit;
   Games.adversary=Map.adversary parse original_limit adversary on_win; Games.on_win=resolved}

let initial (c:Games.context) : D.dist bool =
  Core.observe c.primitives c.dh (Schedule.policy true 0) false c.max_level c.adversary c.on_win

let final (c:Games.context) : D.dist bool = Games.game c false (8*(c.max_level+1))

let entry_collision (c:Games.context) (guarded:bool) : D.dist bool =
  CR.primitive_observe c.primitives (if guarded then Schedule.hash_guard else Schedule.no_guard)
    (CR.adversary c.primitives (Schedule.policy false 0)
      (O.link c.adversary (Core.implementation c.dh false c.max_level)) c.on_win) c.on_win

let entry_hop (c:Games.context) (epsilon:real)
  : Lemma
      (requires G.indistinguishable (entry_collision c false) (entry_collision c true) (fun b -> b) epsilon)
      (ensures G.indistinguishable (initial c) (Games.before_sodh c) (fun b -> b) epsilon)
  = CR.collision_hop c.primitives (Schedule.policy false 0) Schedule.no_guard Schedule.hash_guard
      (O.link c.adversary (Core.implementation c.dh false c.max_level)) c.on_win epsilon;
    Policies.guarded_policy 0 false;
    Policies.guarded_policy 0 true;
    Policy.core_probability_equal c.primitives (CR.with_reject (Schedule.policy false 0) Schedule.no_guard)
      (Schedule.policy false 0) c.dh false c.max_level c.adversary c.on_win;
    Policy.core_probability_equal c.primitives (CR.with_reject (Schedule.policy false 0) Schedule.hash_guard)
      (Schedule.policy true 0) c.dh false c.max_level c.adversary c.on_win

let chain_cost (limit:nat) (entry sodh xtr xpd hash:real) : real =
  entry +. sodh +. of_int (limit+1) *. (3.0R *. xtr +. 5.0R *. xpd +. 10.0R *. hash)

let assumptions (c:Games.context) (entry sodh xtr xpd hash:real) : prop =
  G.indistinguishable (entry_collision c false) (entry_collision c true) (fun b -> b) entry /\
  G.indistinguishable (Games.sodh_game c false) (Games.sodh_game c true) (fun b -> b) sodh /\
  KI.assumptions c (KI.uniform_primitive_bound xtr xpd) (fun _ -> hash)

let chain (c:Games.context) (entry sodh xtr xpd hash:real)
  : Lemma
      (requires assumptions c entry sodh xtr xpd hash)
      (ensures G.indistinguishable (initial c) (final c) (fun b -> b) (chain_cost c.max_level entry sodh xtr xpd hash))
  = entry_hop c entry;
    KI.uniform_security c sodh xtr xpd hash;
    G.triangle (D.probability (initial c) (fun b -> b)) (D.probability (Games.before_sodh c) (fun b -> b))
      (D.probability (final c) (fun b -> b)) entry
      (sodh +. of_int (c.max_level+1) *. (3.0R *. xtr +. 5.0R *. xpd +. 10.0R *. hash))

let r_policy () : Lemma (Policy.equivalent (R.policy (DR.policy 6)) (Schedule.policy true 0)) = ()

let r_sandwich (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (initial (context p parse dh original_limit canonical_limit adversary on_win false)) (fun b -> b) <=.
         D.probability (DR.game p parse dh original_limit canonical_limit adversary on_win 6) (fun b -> b) /\
       D.probability (DR.game p parse dh original_limit canonical_limit adversary on_win 6) (fun b -> b) <=.
         D.probability (initial (context p parse dh original_limit canonical_limit adversary on_win true)) (fun b -> b))
  = R.mapped_probability p (DR.policy 6) parse dh original_limit canonical_limit adversary on_win;
    r_policy ();
    Policy.core_probability_equal p (R.policy (DR.policy 6)) (Schedule.policy true 0) dh false canonical_limit
      (Map.adversary parse original_limit adversary on_win) false;
    Policy.core_probability_equal p (R.policy (DR.policy 6)) (Schedule.policy true 0) dh false canonical_limit
      (Map.adversary parse original_limit adversary on_win) true

let assemble (original middle lower upper end_lower end_upper preprocess continuation:real)
  : Lemma
      (requires G.gap_le original middle preprocess /\ lower <=. middle /\ middle <=. upper /\
        G.gap_le lower end_lower continuation /\ G.gap_le upper end_upper continuation)
      (ensures end_lower <=. original +. (preprocess +. continuation) /\
        original <=. end_upper +. (preprocess +. continuation))
  = ()

#push-options "--fuel 0 --ifuel 0"
let real_sandwich (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (original_limit canonical_limit budget:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  (preprocess:DR.stage -> Tot real) (entry sodh xtr xpd hash:real)
  : Lemma
      (requires Q.bounded adversary budget /\ 2*budget <= canonical_limit /\
        DR.assumptions p parse dh original_limit canonical_limit adversary on_win preprocess /\
        assumptions (context p parse dh original_limit canonical_limit adversary on_win false) entry sodh xtr xpd hash /\
        assumptions (context p parse dh original_limit canonical_limit adversary on_win true) entry sodh xtr xpd hash)
      (ensures
        D.probability (final (context p parse dh original_limit canonical_limit adversary on_win false)) (fun b -> b) <=.
          D.probability (Check.observe p parse dh Core.real_policy false original_limit adversary on_win) (fun b -> b) +.
            (DR.cost preprocess +. chain_cost canonical_limit entry sodh xtr xpd hash) /\
        D.probability (Check.observe p parse dh Core.real_policy false original_limit adversary on_win) (fun b -> b) <=.
          D.probability (final (context p parse dh original_limit canonical_limit adversary on_win true)) (fun b -> b) +.
            (DR.cost preprocess +. chain_cost canonical_limit entry sodh xtr xpd hash))
  = DR.checked_real_bound p parse dh original_limit canonical_limit budget adversary on_win preprocess;
    r_sandwich p parse dh original_limit canonical_limit adversary on_win;
    let lower = context p parse dh original_limit canonical_limit adversary on_win false in
    let upper = context p parse dh original_limit canonical_limit adversary on_win true in
    chain lower entry sodh xtr xpd hash;
    chain upper entry sodh xtr xpd hash;
    assemble
      (D.probability (Check.observe p parse dh Core.real_policy false original_limit adversary on_win) (fun b -> b))
      (D.probability (DR.game p parse dh original_limit canonical_limit adversary on_win 6) (fun b -> b))
      (D.probability (initial lower) (fun b -> b)) (D.probability (initial upper) (fun b -> b))
      (D.probability (final lower) (fun b -> b)) (D.probability (final upper) (fun b -> b))
      (DR.cost preprocess) (chain_cost canonical_limit entry sodh xtr xpd hash)
#pop-options
