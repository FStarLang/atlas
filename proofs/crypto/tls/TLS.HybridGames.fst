module TLS.HybridGames

open FStar.Real
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Mapping = TLS.Mapping
module PG = TLS.PrimitiveGames
module SR = TLS.SODHReduction
module Security = TLS.CoreSecurity
module CR = TLS.CollisionReduction
module Schedule = TLS.HybridSchedule
module Policies = TLS.HybridPolicies
module Policy = TLS.Policy
module O = SSProve.Oracle
module D = SSProve.Distribution
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type context = {
  primitives:C.primitives;
  dh:Core.dh;
  max_level:nat;
  adversary:O.code Core.request Core.response bool;
  on_win:bool
}

let checked (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool) : context =
  {primitives=p; dh=dh; max_level=max_level; adversary=O.link a (Check.front parse); on_win=on_win}

let mapped (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (max_original_level max_canonical_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool) : context =
  {primitives=p; dh=dh; max_level=max_canonical_level;
   adversary=Mapping.adversary parse max_original_level a on_win; on_win=on_win}

let game (c:context) (guarded:bool) (index:nat) : D.dist bool =
  Core.observe c.primitives c.dh (Schedule.policy guarded index)
    true c.max_level c.adversary c.on_win

let probability (c:context) (guarded:bool) (index:nat) : real =
  D.probability (game c guarded index) (fun b -> b)

let primitive_game (c:context) (level:nat) (phase:Schedule.phase) (bit:bool) : D.dist bool =
  let background = Schedule.policy false (8*level+phase) in
  match Schedule.operation_of phase with
  | Schedule.ExtractStep target ->
    PG.xt_observe c.primitives target level bit
      (Security.extract_adversary c.primitives background target level c.dh c.max_level c.adversary c.on_win) c.on_win
  | Schedule.ExpandStep representative ->
    PG.xp_observe c.primitives representative level bit
      (Security.expand_adversary c.primitives background representative level c.dh true c.max_level c.adversary c.on_win) c.on_win

let collision_game (c:context) (index:nat) (guarded:bool) : D.dist bool =
  CR.primitive_observe c.primitives (if guarded then Schedule.hash_guard else Schedule.no_guard)
    (CR.adversary c.primitives (Schedule.policy false index)
      (O.link c.adversary (Core.implementation c.dh true c.max_level)) c.on_win) c.on_win

let before_sodh (c:context) : D.dist bool =
  Core.observe c.primitives c.dh (Schedule.policy false 0) false c.max_level c.adversary c.on_win

let sodh_game (c:context) (bit:bool) : D.dist bool =
  PG.sodh_observe c.primitives c.dh c.max_level bit
    (Security.sodh_adversary c.primitives (Schedule.policy false 0) c.dh c.max_level c.adversary c.on_win) c.on_win

let primitive_hop (c:context) (level:nat) (phase:Schedule.phase) (epsilon:real)
  : Lemma
      (requires G.indistinguishable (primitive_game c level phase false) (primitive_game c level phase true) (fun b -> b) epsilon)
      (ensures G.gap_le (probability c (Policies.guarded phase) (8*level+phase))
        (probability c (Policies.guarded phase) (8*level+phase+1)) epsilon)
  = Policies.equivalent_hybrid level phase false;
    Policies.equivalent_hybrid level phase true;
    Policy.core_probability_equal c.primitives (Policies.reduced_policy level phase false)
      (Schedule.policy (Policies.guarded phase) (8*level+phase))
      c.dh true c.max_level c.adversary c.on_win;
    Policy.core_probability_equal c.primitives (Policies.reduced_policy level phase true)
      (Schedule.policy (Policies.guarded phase) (8*level+phase+1))
      c.dh true c.max_level c.adversary c.on_win;
    match Schedule.operation_of phase with
    | Schedule.ExtractStep target ->
      Security.extract_probability c.primitives (Schedule.policy false (8*level+phase)) target level false
        c.dh c.max_level c.adversary c.on_win;
      Security.extract_probability c.primitives (Schedule.policy false (8*level+phase)) target level true
        c.dh c.max_level c.adversary c.on_win
    | Schedule.ExpandStep representative ->
      Security.expand_probability c.primitives (Schedule.policy false (8*level+phase)) representative level false
        c.dh true c.max_level c.adversary c.on_win;
      Security.expand_probability c.primitives (Schedule.policy false (8*level+phase)) representative level true
        c.dh true c.max_level c.adversary c.on_win

let collision_hop (c:context) (index:nat) (epsilon:real)
  : Lemma
      (requires G.indistinguishable (collision_game c index false) (collision_game c index true) (fun b -> b) epsilon)
      (ensures G.gap_le (probability c false index) (probability c true index) epsilon)
  = CR.collision_hop c.primitives (Schedule.policy false index) Schedule.no_guard Schedule.hash_guard
      (O.link c.adversary (Core.implementation c.dh true c.max_level)) c.on_win epsilon;
    Policies.guarded_policy index false;
    Policies.guarded_policy index true;
    Policy.core_probability_equal c.primitives (CR.with_reject (Schedule.policy false index) Schedule.no_guard)
      (Schedule.policy false index) c.dh true c.max_level c.adversary c.on_win;
    Policy.core_probability_equal c.primitives (CR.with_reject (Schedule.policy false index) Schedule.hash_guard)
      (Schedule.policy true index) c.dh true c.max_level c.adversary c.on_win

let expanding (phase:nat) : bool = phase = 1 || phase = 2 || phase = 4 || phase = 6 || phase = 7

let expanding_correct (phase:Schedule.phase) : Lemma (expanding phase == Policies.guarded phase)
  = if phase = 0 then ()
    else if phase = 1 then ()
    else if phase = 2 then ()
    else if phase = 3 then ()
    else if phase = 4 then ()
    else if phase = 5 then ()
    else if phase = 6 then ()
    else ()

let phase_cost (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real)
  (level phase:nat) : real =
  primitive_bound level phase +.
    (if expanding phase then collision_bound (8*level+phase) +. collision_bound (8*level+phase+1) else 0.0R)

let phase_assumptions (c:context) (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real)
  (level:nat) (phase:Schedule.phase) : prop =
  G.indistinguishable (primitive_game c level phase false) (primitive_game c level phase true)
    (fun b -> b) (primitive_bound level phase) /\
  (expanding phase ==>
    G.indistinguishable (collision_game c (8*level+phase) false) (collision_game c (8*level+phase) true)
      (fun b -> b) (collision_bound (8*level+phase)) /\
    G.indistinguishable (collision_game c (8*level+phase+1) false) (collision_game c (8*level+phase+1) true)
      (fun b -> b) (collision_bound (8*level+phase+1)))

let phase_hop (c:context) (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real)
  (level:nat) (phase:Schedule.phase)
  : Lemma
      (requires phase_assumptions c primitive_bound collision_bound level phase)
      (ensures G.gap_le (probability c false (8*level+phase)) (probability c false (8*level+phase+1))
        (phase_cost primitive_bound collision_bound level phase))
  = expanding_correct phase;
    primitive_hop c level phase (primitive_bound level phase);
    if expanding phase then (
      collision_hop c (8*level+phase) (collision_bound (8*level+phase));
      collision_hop c (8*level+phase+1) (collision_bound (8*level+phase+1));
      G.triangle (probability c false (8*level+phase)) (probability c true (8*level+phase))
        (probability c true (8*level+phase+1)) (collision_bound (8*level+phase)) (primitive_bound level phase);
      G.triangle (probability c false (8*level+phase)) (probability c true (8*level+phase+1))
        (probability c false (8*level+phase+1))
        (collision_bound (8*level+phase) +. primitive_bound level phase) (collision_bound (8*level+phase+1))
    )

let sodh_hop (c:context) (epsilon:real)
  : Lemma
      (requires G.indistinguishable (sodh_game c false) (sodh_game c true) (fun b -> b) epsilon)
      (ensures G.gap_le (D.probability (before_sodh c) (fun b -> b)) (probability c false 0) epsilon)
  = Policies.sodh_initial ();
    Security.sodh_probability c.primitives (Schedule.policy false 0) c.dh c.max_level false c.adversary c.on_win;
    Security.sodh_probability c.primitives (Schedule.policy false 0) c.dh c.max_level true c.adversary c.on_win;
    Policy.core_probability_equal c.primitives (SR.hybrid_policy (Schedule.policy false 0)) (Schedule.policy false 0)
      c.dh false c.max_level c.adversary c.on_win;
    Policy.core_probability_equal c.primitives (SR.hybrid_policy (Schedule.policy false 0)) (Schedule.policy false 0)
      c.dh true c.max_level c.adversary c.on_win
