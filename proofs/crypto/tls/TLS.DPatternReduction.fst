module TLS.DPatternReduction

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Intro = TLS.MappingIntroduction
module State = TLS.DPatternState
module Perfect = TLS.DPatternIntroduction
module GD = TLS.GuardedDerivation
module CR = TLS.CollisionReduction
module Policy = TLS.Policy
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module Q = SSProve.QueryBound

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type node = n:nat{n < 7}
type stage = n:nat{n < 5}

let source (i:stage) : node = if i < 3 then i else i+1
let target (i:stage) : node = source i+1
let background (i:node) : B.policy = if i < 4 then Map.canonical_policy else State.right_policy
let guard (i:node) (kind:C.kind) : bool =
  if i = 0 then false
  else if i = 1 || i = 6 then kind = C.Hash
  else if i = 2 || i = 5 then kind <> C.Expand
  else true

let policy (i:node) : B.policy = CR.with_reject (background i) (guard i)
let cost (bound:stage -> Tot real) : real = bound 0 +. bound 1 +. bound 2 +. bound 3 +. bound 4

let game (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (i:node) : D.dist bool =
  Map.observe p parse dh (policy i) false original_limit canonical_limit adversary on_win

let primitive_game (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (i:stage) (bit:bool) : D.dist bool =
  CR.primitive_observe p (guard (if bit then target i else source i))
    (CR.adversary p (background (source i))
      (O.link (Map.adversary parse original_limit adversary on_win) (Core.implementation dh false canonical_limit)) on_win) on_win

let assumptions (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (bound:stage -> Tot real) : prop =
  forall i. G.indistinguishable
    (primitive_game p parse dh original_limit canonical_limit adversary on_win i false)
    (primitive_game p parse dh original_limit canonical_limit adversary on_win i true) (fun b -> b) (bound i)

let mapped_equal (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (left right:B.policy)
  (original_limit canonical_limit:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (requires Policy.equivalent left right)
      (ensures D.probability (Map.observe p parse dh left false original_limit canonical_limit adversary on_win) (fun b -> b) ==
        D.probability (Map.observe p parse dh right false original_limit canonical_limit adversary on_win) (fun b -> b))
  = Map.core_probability p parse dh left false original_limit canonical_limit adversary on_win;
    Map.core_probability p parse dh right false original_limit canonical_limit adversary on_win;
    Policy.core_probability_equal p left right dh false canonical_limit
      (Map.adversary parse original_limit adversary on_win) on_win

let correspondence (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (i:stage) (bit:bool)
  : Lemma
      (D.probability (primitive_game p parse dh original_limit canonical_limit adversary on_win i bit) (fun b -> b) ==
       D.probability (game p parse dh original_limit canonical_limit adversary on_win (if bit then target i else source i))
         (fun b -> b))
  = let selected = if bit then target i else source i in
    let program = O.link (Map.adversary parse original_limit adversary on_win) (Core.implementation dh false canonical_limit) in
    CR.probability_correspondence p (background (source i)) (guard selected) program on_win;
    Map.core_probability p parse dh (CR.with_reject (background (source i)) (guard selected))
      false original_limit canonical_limit adversary on_win;
    assert (Policy.equivalent (CR.with_reject (background (source i)) (guard selected)) (policy selected));
    mapped_equal p parse dh (CR.with_reject (background (source i)) (guard selected)) (policy selected)
      original_limit canonical_limit adversary on_win

let hop (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (bound:stage -> Tot real) (i:stage)
  : Lemma
      (requires assumptions p parse dh original_limit canonical_limit adversary on_win bound)
      (ensures G.indistinguishable
        (game p parse dh original_limit canonical_limit adversary on_win (source i))
        (game p parse dh original_limit canonical_limit adversary on_win (target i)) (fun b -> b) (bound i))
  = correspondence p parse dh original_limit canonical_limit adversary on_win i false;
    correspondence p parse dh original_limit canonical_limit adversary on_win i true

let perfect (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (game p parse dh original_limit canonical_limit adversary on_win 3) (fun b -> b) ==
       D.probability (game p parse dh original_limit canonical_limit adversary on_win 4) (fun b -> b))
  = assert (Policy.equivalent (policy 3) State.left_policy);
    assert (Policy.equivalent (policy 4) State.right_policy);
    mapped_equal p parse dh (policy 3) State.left_policy original_limit canonical_limit adversary on_win;
    mapped_equal p parse dh (policy 4) State.right_policy original_limit canonical_limit adversary on_win;
    Perfect.probability p parse dh original_limit canonical_limit adversary on_win

#push-options "--fuel 0 --ifuel 0"
let bound (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (original_limit canonical_limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) (bounds:stage -> Tot real)
  : Lemma
      (requires assumptions p parse dh original_limit canonical_limit adversary on_win bounds)
      (ensures G.indistinguishable
        (Map.observe p parse dh Map.canonical_policy false original_limit canonical_limit adversary on_win)
        (game p parse dh original_limit canonical_limit adversary on_win 6) (fun b -> b) (cost bounds))
  = assert (Policy.equivalent (policy 0) Map.canonical_policy);
    mapped_equal p parse dh (policy 0) Map.canonical_policy original_limit canonical_limit adversary on_win;
    hop p parse dh original_limit canonical_limit adversary on_win bounds 0;
    hop p parse dh original_limit canonical_limit adversary on_win bounds 1;
    hop p parse dh original_limit canonical_limit adversary on_win bounds 2;
    perfect p parse dh original_limit canonical_limit adversary on_win;
    hop p parse dh original_limit canonical_limit adversary on_win bounds 3;
    hop p parse dh original_limit canonical_limit adversary on_win bounds 4;
    let probability = fun i -> D.probability (game p parse dh original_limit canonical_limit adversary on_win i) (fun b -> b) in
    G.triangle (probability 0) (probability 1) (probability 2) (bounds 0) (bounds 1);
    G.triangle (probability 0) (probability 2) (probability 3) (bounds 0 +. bounds 1) (bounds 2);
    G.triangle (probability 0) (probability 4) (probability 5) (bounds 0 +. bounds 1 +. bounds 2) (bounds 3);
    G.triangle (probability 0) (probability 5) (probability 6) (bounds 0 +. bounds 1 +. bounds 2 +. bounds 3) (bounds 4)
#pop-options

let checked_real_bound (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (original_limit canonical_limit budget:nat) (adversary:O.code Core.request Core.response bool)
  (on_win:bool) (bounds:stage -> Tot real)
  : Lemma
      (requires Q.bounded adversary budget /\ 2*budget <= canonical_limit /\
        assumptions p parse dh original_limit canonical_limit adversary on_win bounds)
      (ensures G.indistinguishable
        (Check.observe p parse dh Core.real_policy false original_limit adversary on_win)
        (game p parse dh original_limit canonical_limit adversary on_win 6) (fun b -> b) (cost bounds))
  = Intro.probability p parse dh original_limit canonical_limit adversary budget on_win;
    bound p parse dh original_limit canonical_limit adversary on_win bounds
