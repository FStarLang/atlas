module TLS.KeyIndependence

open FStar.Real
module Schedule = TLS.HybridSchedule
module Games = TLS.HybridGames
module D = SSProve.Distribution
module G = SSProve.Game
module Hybrid = SSProve.Hybrid
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Mapping = TLS.Mapping
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let level_cost (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real) (level:nat) : real =
  Hybrid.sum_range 0 8 (Games.phase_cost primitive_bound collision_bound level)

let total_cost (max_level:nat) (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real) : real =
  Hybrid.sum_range 0 (max_level+1) (level_cost primitive_bound collision_bound)

let assumptions (c:Games.context) (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real) : prop =
  forall (level:nat). level <= c.max_level ==>
    (forall (phase:Schedule.phase). Games.phase_assumptions c primitive_bound collision_bound level phase)

#push-options "--fuel 0 --ifuel 0"
let level_hop (c:Games.context) (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real) (level:nat)
  : Lemma
      (requires forall (phase:Schedule.phase). Games.phase_assumptions c primitive_bound collision_bound level phase)
      (ensures G.gap_le (Games.probability c false (8*level)) (Games.probability c false (8*(level+1)))
        (level_cost primitive_bound collision_bound level))
  = assert (level_cost primitive_bound collision_bound level ==
      Hybrid.sum_range 0 8 (Games.phase_cost primitive_bound collision_bound level)) by (FStar.Tactics.trefl ());
    let per_phase (phase:nat) : Lemma
      (phase < 8 ==> G.gap_le (Games.probability c false (8*level+phase))
        (Games.probability c false (8*level+phase+1)) (Games.phase_cost primitive_bound collision_bound level phase))
      = if phase < 8 then Games.phase_hop c primitive_bound collision_bound level phase in
    FStar.Classical.forall_intro per_phase;
    Hybrid.telescoping 0 8 (fun phase -> Games.probability c false (8*level+phase))
      (Games.phase_cost primitive_bound collision_bound level)
#pop-options

let key_independence (c:Games.context) (primitive_bound:nat -> nat -> Tot real) (collision_bound:nat -> Tot real)
  : Lemma
      (requires assumptions c primitive_bound collision_bound)
      (ensures G.indistinguishable (Games.game c false 0) (Games.game c false (8*(c.max_level+1)))
        (fun b -> b) (total_cost c.max_level primitive_bound collision_bound))
  = let per_level (level:nat) : Lemma
      (level <= c.max_level ==> G.gap_le (Games.probability c false (8*level)) (Games.probability c false (8*(level+1)))
        (level_cost primitive_bound collision_bound level))
      = if level <= c.max_level then level_hop c primitive_bound collision_bound level in
    FStar.Classical.forall_intro per_level;
    Hybrid.telescoping 0 (c.max_level+1) (fun level -> Games.probability c false (8*level))
      (level_cost primitive_bound collision_bound)

let canonical_key_independence (c:Games.context) (primitive_bound:nat -> nat -> Tot real)
  (collision_bound:nat -> Tot real) (sodh_bound:real)
  : Lemma
      (requires assumptions c primitive_bound collision_bound /\
        G.indistinguishable (Games.sodh_game c false) (Games.sodh_game c true) (fun b -> b) sodh_bound)
      (ensures G.indistinguishable (Games.before_sodh c) (Games.game c false (8*(c.max_level+1)))
        (fun b -> b) (sodh_bound +. total_cost c.max_level primitive_bound collision_bound))
  = Games.sodh_hop c sodh_bound;
    key_independence c primitive_bound collision_bound;
    G.triangle (D.probability (Games.before_sodh c) (fun b -> b)) (Games.probability c false 0)
      (Games.probability c false (8*(c.max_level+1))) sodh_bound (total_cost c.max_level primitive_bound collision_bound)

let uniform_primitive_bound (xtr_bound xpd_bound:real) (_level phase:nat) : real =
  if Games.expanding phase then xpd_bound else xtr_bound

let uniform_level_cost (level:nat) (xtr_bound xpd_bound collision_bound:real)
  : Lemma
      (level_cost (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound) level ==
       3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)
  = assert (level_cost (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound) level ==
       3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)
      by (FStar.Tactics.norm
        [delta_only [`%level_cost; `%Hybrid.sum_range; `%Games.phase_cost; `%uniform_primitive_bound; `%Games.expanding];
         iota; zeta; primops];
        FStar.Tactics.smt ())

let uniform_security (c:Games.context) (sodh_bound xtr_bound xpd_bound collision_bound:real)
  : Lemma
      (requires assumptions c (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound) /\
        G.indistinguishable (Games.sodh_game c false) (Games.sodh_game c true) (fun b -> b) sodh_bound)
      (ensures G.indistinguishable (Games.before_sodh c) (Games.game c false (8*(c.max_level+1))) (fun b -> b)
        (sodh_bound +. of_int (c.max_level+1) *. (3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)))
  = canonical_key_independence c (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound) sodh_bound;
    FStar.Classical.forall_intro (fun level -> uniform_level_cost level xtr_bound xpd_bound collision_bound);
    Hybrid.sum_range_mono 0 (c.max_level+1)
      (level_cost (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound))
      (fun _ -> 3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound);
    Hybrid.sum_range_mono 0 (c.max_level+1)
      (fun _ -> 3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)
      (level_cost (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound));
    Hybrid.sum_constant 0 (c.max_level+1) (3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)

let checked_uniform_security (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  (sodh_bound xtr_bound xpd_bound collision_bound:real)
  : Lemma
      (requires
        assumptions (Games.checked p parse dh max_level a on_win)
          (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound) /\
        G.indistinguishable
          (Games.sodh_game (Games.checked p parse dh max_level a on_win) false)
          (Games.sodh_game (Games.checked p parse dh max_level a on_win) true) (fun b -> b) sodh_bound)
      (ensures G.indistinguishable
        (Check.observe p parse dh (Schedule.policy false 0) false max_level a on_win)
        (Check.observe p parse dh (Schedule.policy false (8*(max_level+1))) true max_level a on_win) (fun b -> b)
        (sodh_bound +. of_int (max_level+1) *. (3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)))
  = uniform_security (Games.checked p parse dh max_level a on_win) sodh_bound xtr_bound xpd_bound collision_bound;
    Check.front_probability p (Schedule.policy false 0) parse dh false max_level a on_win;
    Check.front_probability p (Schedule.policy false (8*(max_level+1))) parse dh true max_level a on_win

let mapped_uniform_security (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (max_original_level max_canonical_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  (sodh_bound xtr_bound xpd_bound collision_bound:real)
  : Lemma
      (requires
        assumptions (Games.mapped p parse dh max_original_level max_canonical_level a on_win)
          (uniform_primitive_bound xtr_bound xpd_bound) (fun _ -> collision_bound) /\
        G.indistinguishable
          (Games.sodh_game (Games.mapped p parse dh max_original_level max_canonical_level a on_win) false)
          (Games.sodh_game (Games.mapped p parse dh max_original_level max_canonical_level a on_win) true)
          (fun b -> b) sodh_bound)
      (ensures G.indistinguishable
        (Mapping.observe p parse dh (Schedule.policy false 0) false max_original_level max_canonical_level a on_win)
        (Mapping.observe p parse dh (Schedule.policy false (8*(max_canonical_level+1)))
          true max_original_level max_canonical_level a on_win) (fun b -> b)
        (sodh_bound +. of_int (max_canonical_level+1) *.
          (3.0R *. xtr_bound +. 5.0R *. xpd_bound +. 10.0R *. collision_bound)))
  = uniform_security (Games.mapped p parse dh max_original_level max_canonical_level a on_win)
      sodh_bound xtr_bound xpd_bound collision_bound;
    Mapping.core_probability p parse dh (Schedule.policy false 0)
      false max_original_level max_canonical_level a on_win;
    Mapping.core_probability p parse dh (Schedule.policy false (8*(max_canonical_level+1)))
      true max_original_level max_canonical_level a on_win
