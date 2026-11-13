module TLS.DPatternIntroduction

module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module State = TLS.DPatternState
module Calls = TLS.DPatternCalls
module MS = TLS.MappingSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module IE = SSProve.InvariantEquivalence

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let run (#a:Type0) (p:C.primitives) (dh:Core.dh) (limit:nat)
  (adversary:O.code Core.request Core.response a) (s:B.state)
  (test:E.result (a & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires State.invariant p limit s)
      (ensures D.expect (E.run adversary (MS.core_step p State.left_policy dh limit) s) test ==
        D.expect (E.run adversary (MS.core_step p State.right_policy dh limit) s) test)
  = IE.run adversary (MS.core_step p State.left_policy dh limit) (MS.core_step p State.right_policy dh limit)
      (State.invariant p limit) (fun q state -> State.core p dh limit q state)
      (fun q state test -> Calls.core p dh limit q state test) s test

let observation (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (policy:B.policy)
  (original_limit canonical_limit:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (Map.observe p parse dh policy false original_limit canonical_limit adversary on_win ==
       E.observe (Map.adversary parse original_limit adversary on_win)
         (MS.core_step p policy dh canonical_limit) (D.Return B.initial) on_win)
  = assert (Map.observe p parse dh policy false original_limit canonical_limit adversary on_win ==
       E.observe (Map.adversary parse original_limit adversary on_win)
         (MS.core_step p policy dh canonical_limit) (D.Return B.initial) on_win)
      by (FStar.Tactics.norm [delta_only [`%Map.observe; `%MS.core_step]; iota; zeta];
          FStar.Tactics.trefl ())

let probability (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (original_limit canonical_limit:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (Map.observe p parse dh State.left_policy false original_limit canonical_limit adversary on_win)
         (fun b -> b) ==
       D.probability (Map.observe p parse dh State.right_policy false original_limit canonical_limit adversary on_win)
         (fun b -> b))
  = State.initial p canonical_limit;
    let program = Map.adversary parse original_limit adversary on_win in
    let left = MS.core_step p State.left_policy dh canonical_limit in
    let right = MS.core_step p State.right_policy dh canonical_limit in
    observation p parse dh State.left_policy original_limit canonical_limit adversary on_win;
    observation p parse dh State.right_policy original_limit canonical_limit adversary on_win;
    E.observe_return program left B.initial on_win;
    E.observe_return program right B.initial on_win;
    D.expect_map (E.run program left B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run program right B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    run p dh canonical_limit program B.initial (fun x -> D.indicator (fun b -> b) (E.resolve on_win x))
