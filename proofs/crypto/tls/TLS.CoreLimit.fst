module TLS.CoreLimit

open FStar.Real
open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Shape = TLS.CoreShape
module S = TLS.StateInvariant
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module Q = SSProve.QueryBound
module Check = TLS.Check
module Mapping = TLS.Mapping
module Cost = TLS.MappingCost

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let missing_extract_input (p:C.primitives) (policy:B.policy) (limit:nat)
  (randomize:bool) (n:name) (a:hash_algorithm) (h left right:H.handle) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ (H.level left > limit \/ H.level right > limit))
      (ensures E.run (Core.extract_body_with_randomization randomize n a h left right)
        (B.step p policy) s == D.Abort)
  = if H.level left > limit then S.get_above_bound p policy limit (H.name_of left) left s
    else (
      S.get_above_bound p policy limit (H.name_of right) right s;
      match (s.stores (H.name_of left)).keys left with | None | Some _ -> ()
    )

let missing_expand_input (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (h parent:H.handle) (label args:bytes) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ H.level parent > limit)
      (ensures E.run (Core.expand_body n a h parent label args) (B.step p policy) s == D.Abort)
  = S.get_above_bound p policy limit (H.name_of parent) parent s

let extract_above_bound (p:C.primitives) (policy:B.policy) (limit:nat)
  (randomize_dh:bool) (max_level:nat) (n:name) (left right:H.handle) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ H.level (H.Extract n left right) > limit)
      (ensures E.run (Core.extract randomize_dh max_level n left right) (B.step p policy) s == D.Abort)
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > max_level then ()
    else match H.algorithm h with
      | None -> ()
      | Some a -> missing_extract_input p policy limit (randomize_dh && n = HS) n a h left right s

let expand_above_bound (p:C.primitives) (policy:B.policy) (limit max_level:nat)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ H.level parent > limit)
      (ensures E.run (Core.expand max_level n parent resuming args) (B.step p policy) s == D.Abort)
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else match H.algorithm h with
        | None -> ()
        | Some a -> missing_expand_input p policy limit n a h parent label args s

let call_equal (p:C.primitives) (policy:B.policy) (limit:nat)
  (dh:Core.dh) (randomize_dh:bool) (left_limit right_limit:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ limit+1 <= left_limit /\ limit+1 <= right_limit)
      (ensures E.run (Core.implementation dh randomize_dh left_limit q) (B.step p policy) s ==
        E.run (Core.implementation dh randomize_dh right_limit q) (B.step p policy) s)
  = match q with
    | Core.Register _ _ _ _ | Core.Generate _ | Core.Combine _ _ | Core.GetOutput _ -> ()
    | Core.Extract n left right ->
      if H.level (H.Extract n left right) > limit then (
        extract_above_bound p policy limit randomize_dh left_limit n left right s;
        extract_above_bound p policy limit randomize_dh right_limit n left right s
      ) else (
        assert (Core.extract randomize_dh left_limit n left right ==
          Core.extract randomize_dh right_limit n left right)
      )
    | Core.Expand n parent resuming args ->
      if H.level parent > limit then (
        expand_above_bound p policy limit left_limit n parent resuming args s;
        expand_above_bound p policy limit right_limit n parent resuming args s
      ) else (
        match Core.label n resuming with
        | None -> ()
        | Some label ->
          assert (H.level (H.Expand n label parent args) <= limit+1);
          assert (Core.expand left_limit n parent resuming args ==
            Core.expand right_limit n parent resuming args)
      )

let step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  : E.handler Core.request Core.response B.state =
  fun q state -> E.run (Core.implementation dh randomize_dh max_level q) (B.step p policy) state

let rec run_equal (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize_dh:bool)
  (left_limit right_limit:nat) (program:O.code Core.request Core.response a) (budget index:nat)
  (s:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires Q.bounded program budget /\ S.invariant index s /\
        index+budget <= left_limit /\ index+budget <= right_limit)
      (ensures D.expect (E.run program (step p policy dh randomize_dh left_limit) s) test ==
        D.expect (E.run program (step p policy dh randomize_dh right_limit) s) test)
      (decreases program)
  = match program with
    | O.Ret _ | O.Fail -> ()
    | O.Flip left right | O.Choose _ left right ->
      run_equal p policy dh randomize_dh left_limit right_limit left budget index s test;
      run_equal p policy dh randomize_dh left_limit right_limit right budget index s test
    | O.Call request cont ->
      assert (budget > 0);
      call_equal p policy index dh randomize_dh left_limit right_limit request s;
      Shape.step p policy index dh randomize_dh left_limit request s;
      assert (E.run (O.Call request cont) (step p policy dh randomize_dh left_limit) s ==
        E.bind (step p policy dh randomize_dh left_limit request s)
          (fun vs -> E.run (cont (fst vs)) (step p policy dh randomize_dh left_limit) (snd vs)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call request cont) (step p policy dh randomize_dh right_limit) s ==
        E.bind (step p policy dh randomize_dh right_limit request s)
          (fun vs -> E.run (cont (fst vs)) (step p policy dh randomize_dh right_limit) (snd vs)))
        by (FStar.Tactics.trefl ());
      E.expect_bind (step p policy dh randomize_dh left_limit request s)
        (fun vs -> E.run (cont (fst vs)) (step p policy dh randomize_dh left_limit) (snd vs)) test;
      E.expect_bind (step p policy dh randomize_dh right_limit request s)
        (fun vs -> E.run (cont (fst vs)) (step p policy dh randomize_dh right_limit) (snd vs)) test;
      let per_result (result:E.result (Core.response request & B.state){
          Hoare.outcome (Shape.post (index+1) request) result}) : Lemma
        ((match result with | E.Win -> test E.Win
          | E.Normal vs ->
            D.expect (E.run (cont (fst vs)) (step p policy dh randomize_dh left_limit) (snd vs)) test) ==
         (match result with | E.Win -> test E.Win
          | E.Normal vs ->
            D.expect (E.run (cont (fst vs)) (step p policy dh randomize_dh right_limit) (snd vs)) test))
        = match result with
          | E.Win -> ()
          | E.Normal (value,next) ->
            Shape.post_invariant (index+1) request value next;
            run_equal p policy dh randomize_dh left_limit right_limit
              (cont value) (budget-1) (index+1) next test in
      FStar.Classical.forall_intro per_result;
      D.supported_mono (step p policy dh randomize_dh left_limit request s)
        (Hoare.outcome (Shape.post (index+1) request))
        (fun result ->
          (match result with | E.Win -> test E.Win
           | E.Normal vs ->
             D.expect (E.run (cont (fst vs)) (step p policy dh randomize_dh left_limit) (snd vs)) test) ==
          (match result with | E.Win -> test E.Win
           | E.Normal vs ->
             D.expect (E.run (cont (fst vs)) (step p policy dh randomize_dh right_limit) (snd vs)) test));
      D.expect_supported_ext (step p policy dh randomize_dh left_limit request s)
        (fun result -> match result with | E.Win -> test E.Win
          | E.Normal vs ->
            D.expect (E.run (cont (fst vs)) (step p policy dh randomize_dh left_limit) (snd vs)) test)
        (fun result -> match result with | E.Win -> test E.Win
          | E.Normal vs ->
            D.expect (E.run (cont (fst vs)) (step p policy dh randomize_dh right_limit) (snd vs)) test)

let probability (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize_dh:bool)
  (left_limit right_limit:nat) (a:O.code Core.request Core.response bool) (budget:nat) (on_win:bool)
  : Lemma
      (requires Q.bounded a budget /\ budget <= left_limit /\ budget <= right_limit)
      (ensures
        D.probability (Core.observe p dh policy randomize_dh left_limit a on_win) (fun b -> b) ==
        D.probability (Core.observe p dh policy randomize_dh right_limit a on_win) (fun b -> b))
  = S.initial 0;
    assert (step p policy dh randomize_dh left_limit ==
      (fun q state -> E.run (Core.implementation dh randomize_dh left_limit q) (B.step p policy) state))
      by (FStar.Tactics.trefl ());
    assert (step p policy dh randomize_dh right_limit ==
      (fun q state -> E.run (Core.implementation dh randomize_dh right_limit q) (B.step p policy) state))
      by (FStar.Tactics.trefl ());
    E.observe_return (O.link a (Core.implementation dh randomize_dh left_limit)) (B.step p policy) B.initial on_win;
    E.observe_return (O.link a (Core.implementation dh randomize_dh right_limit)) (B.step p policy) B.initial on_win;
    D.expect_map (E.run (O.link a (Core.implementation dh randomize_dh left_limit)) (B.step p policy) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run (O.link a (Core.implementation dh randomize_dh right_limit)) (B.step p policy) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    E.run_link a (Core.implementation dh randomize_dh left_limit) (B.step p policy) B.initial
      (fun result -> D.indicator (fun b -> b) (E.resolve on_win result));
    E.run_link a (Core.implementation dh randomize_dh right_limit) (B.step p policy) B.initial
      (fun result -> D.indicator (fun b -> b) (E.resolve on_win result));
    run_equal p policy dh randomize_dh left_limit right_limit a budget 0 B.initial
      (fun result -> D.indicator (fun b -> b) (E.resolve on_win result))

let mapped_probability (p:C.primitives) (policy:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_original_level left_limit right_limit:nat)
  (a:O.code Core.request Core.response bool) (budget:nat) (on_win:bool)
  : Lemma
      (requires Q.bounded a budget /\ 2*budget <= left_limit /\ 2*budget <= right_limit)
      (ensures
        D.probability (Mapping.observe p parse dh policy randomize_dh max_original_level left_limit a on_win)
          (fun b -> b) ==
        D.probability (Mapping.observe p parse dh policy randomize_dh max_original_level right_limit a on_win)
          (fun b -> b))
  = Cost.mapped parse max_original_level a budget on_win;
    probability p policy dh randomize_dh left_limit right_limit
      (Mapping.adversary parse max_original_level a on_win) (2*budget) on_win;
    Mapping.core_probability p parse dh policy randomize_dh max_original_level left_limit a on_win;
    Mapping.core_probability p parse dh policy randomize_dh max_original_level right_limit a on_win
