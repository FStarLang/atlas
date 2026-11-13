module TLS.Policy

open FStar.Real
module H = TLS.Handles
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let equivalent (left right:B.policy) : prop =
  (forall n level. left.ideal n level == right.ideal n level) /\
  (forall n. left.pattern n == right.pattern n /\ left.mapping n == right.mapping n) /\
  (forall kind. left.reject_collision kind == right.reject_collision kind)

let call_equal (p:C.primitives) (left right:B.policy) (q:B.request) (state:B.state)
  : Lemma
      (requires equivalent left right)
      (ensures B.step p left q state == B.step p right q state)
  = match q with
    | B.Get _ _ | B.Set _ _ _ _ _ | B.QueryLog _ _ | B.Unique _ _ _ _ |
      B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let run_equal (#a:Type0) (p:C.primitives) (left right:B.policy)
  (program:O.code B.request B.response a) (state:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires equivalent left right)
      (ensures D.expect (E.run program (B.step p left) state) test ==
        D.expect (E.run program (B.step p right) state) test)
  = Access.unrestricted program;
    Access.run_congruence program (fun _ -> true) (B.step p left) (B.step p right)
      (fun q state _ -> call_equal p left right q state) state test

let backend_probability_equal (p:C.primitives) (left right:B.policy)
  (program:O.code B.request B.response bool) (on_win:bool)
  : Lemma
      (requires equivalent left right)
      (ensures D.probability (E.observe program (B.step p left) (D.Return B.initial) on_win) (fun b -> b) ==
        D.probability (E.observe program (B.step p right) (D.Return B.initial) on_win) (fun b -> b))
  = E.observe_return program (B.step p left) B.initial on_win;
    E.observe_return program (B.step p right) B.initial on_win;
    D.expect_map (E.run program (B.step p left) B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run program (B.step p right) B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    run_equal p left right program B.initial (fun x -> D.indicator (fun b -> b) (E.resolve on_win x))

let probability_equal (p:C.primitives) (left right:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (requires equivalent left right)
      (ensures D.probability (Check.observe p parse dh left randomize_dh max_level a on_win) (fun b -> b) ==
        D.probability (Check.observe p parse dh right randomize_dh max_level a on_win) (fun b -> b))
  = backend_probability_equal p left right (O.link a (Check.implementation parse dh randomize_dh max_level)) on_win

let core_probability_equal (p:C.primitives) (left right:B.policy)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (requires equivalent left right)
      (ensures D.probability (Core.observe p dh left randomize_dh max_level a on_win) (fun b -> b) ==
        D.probability (Core.observe p dh right randomize_dh max_level a on_win) (fun b -> b))
  = backend_probability_equal p left right (O.link a (Core.implementation dh randomize_dh max_level)) on_win
