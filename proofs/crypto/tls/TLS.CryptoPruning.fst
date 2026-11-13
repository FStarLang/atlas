module TLS.CryptoPruning

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module K = TLS.Store
module H = TLS.Handles
module Log = TLS.Log
module CR = TLS.CollisionReduction
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let project (policy:B.policy) (state:B.state) : B.state =
  {state with crypto=C.prune policy.reject_collision state.crypto}

let step (p:C.primitives) (policy:B.policy) (q:B.request) (state:B.state)
  : D.dist (E.result (B.response q & B.state)) =
  match q as q' returns D.dist (E.result (B.response q' & B.state)) with
  | B.Eval x ->
    if policy.reject_collision (C.kind_of x) then B.step p policy q state
    else D.Return (E.Normal (C.evaluate p x,state))
  | _ -> B.step p policy q state

let history_frame (p:C.primitives) (policy:B.policy)
  (q:B.request{not (B.Eval? q)}) (state:B.state)
  : Lemma
      (D.supported (B.step p policy q state)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.crypto == state.crypto))
  = let proof =
    match (q <: B.request) as q' returns
      (state:B.state -> Lemma
        (requires not (B.Eval? q'))
        (ensures D.supported (B.step p policy q' state)
          (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.crypto == state.crypto))) with
    | B.Get n h -> fun state ->
      D.supported_all (K.get h (state.stores n))
        (fun value -> D.supported (D.Return (E.Normal (value,state)))
          (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.B.crypto == state.crypto));
      D.supported_bind (K.get h (state.stores n)) (fun value -> D.Return (E.Normal (value,state)))
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.B.crypto == state.crypto)
    | B.Set n level h honest key -> fun state ->
      assert (B.step p policy (B.Set n level h honest key) state ==
        D.map (B.lift_store state n)
          (K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
            level h honest key (state.stores n)))
        by (FStar.Tactics.trefl ());
      let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
        level h honest key (state.stores n) in
      let per_store (outcome:E.result (H.handle & K.state n)) : Lemma
        (match B.lift_store state n outcome with
         | E.Win -> True | E.Normal (_,next) -> next.B.crypto == state.crypto)
        = match outcome with | E.Win | E.Normal _ -> () in
      FStar.Classical.forall_intro per_store;
      D.supported_all d
        (fun outcome -> match B.lift_store state n outcome with
         | E.Win -> True | E.Normal (_,next) -> next.B.crypto == state.crypto);
      D.supported_map d (B.lift_store state n)
        (fun result -> match result with | E.Win -> True | E.Normal (_,next) -> next.B.crypto == state.crypto)
    | B.Unique n h honest key -> fun state ->
      (match Log.unq (policy.pattern n) (policy.mapping n) h honest key (state.stores n).log with
       | Log.Rejected | Log.Won | Log.Logged _ _ -> ())
    | B.QueryLog _ _ | B.ReadExponent _ | B.WriteExponent _ _ -> fun _ -> ()
    | B.Eval _ -> fun _ -> ()
    in proof state

let call_law (p:C.primitives) (policy:B.policy) (q:B.request) (state:B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (D.expect (B.step p policy q state) (fun x -> test (Projection.result (project policy) x)) ==
       D.expect (step p policy q (project policy state)) test)
  = match q with
    | B.Eval x ->
      C.prune_record policy.reject_collision x (C.evaluate p x) state.crypto;
      if policy.reject_collision (C.kind_of x)
      then C.prune_collision policy.reject_collision x (C.evaluate p x) state.crypto
    | _ ->
      history_frame p policy q state;
      CR.frame p policy q state (C.prune policy.reject_collision state.crypto) test;
      let per_result (outcome:E.result (B.response q & B.state){
          match outcome with | E.Win -> True | E.Normal (_,next) -> next.crypto == state.crypto})
        : Lemma
            (test (Projection.result (project policy) outcome) ==
             test (Projection.result
               (fun (next:B.state) -> {next with crypto=C.prune policy.reject_collision state.crypto}) outcome))
        = match outcome with | E.Win | E.Normal _ -> () in
      FStar.Classical.forall_intro per_result;
      D.supported_mono (B.step p policy q state)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.crypto == state.crypto)
        (fun outcome -> test (Projection.result (project policy) outcome) ==
          test (Projection.result
            (fun (next:B.state) -> {next with crypto=C.prune policy.reject_collision state.crypto}) outcome));
      D.expect_supported_ext (B.step p policy q state)
        (fun outcome -> test (Projection.result (project policy) outcome))
        (fun outcome -> test (Projection.result
          (fun (next:B.state) -> {next with crypto=C.prune policy.reject_collision state.crypto}) outcome))

let run_sound (#a:Type0) (p:C.primitives) (policy:B.policy)
  (program:O.code B.request B.response a) (state:B.state)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run program (B.step p policy) state)
         (fun outcome -> test (Projection.result (project policy) outcome)) ==
       D.expect (E.run program (step p policy) (project policy state)) test)
  = Projection.run program (step p policy) (B.step p policy)
      (project policy) (call_law p policy) state test

let observe_sound (p:C.primitives) (policy:B.policy)
  (program:O.code B.request B.response bool) (state:B.state)
  (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (D.expect (E.observe program (B.step p policy) (D.Return state) on_win) test ==
       D.expect (E.observe program (step p policy) (D.Return (project policy state)) on_win) test)
  = E.observe_return program (B.step p policy) state on_win;
    E.observe_return program (step p policy) (project policy state) on_win;
    run_sound p policy program state (fun x -> test (E.resolve on_win x));
    D.expect_ext (E.run program (B.step p policy) state)
      (fun x -> test (E.resolve on_win (Projection.result (project policy) x)))
      (fun x -> test (E.resolve on_win x));
    D.expect_map (E.run program (B.step p policy) state) (E.resolve on_win) test;
    D.expect_map (E.run program (step p policy) (project policy state)) (E.resolve on_win) test

let initial_project (policy:B.policy) : Lemma (project policy B.initial == B.initial) = ()

let probability_sound (p:C.primitives) (policy:B.policy)
  (program:O.code B.request B.response bool) (on_win:bool)
  : Lemma
      (D.probability (E.observe program (B.step p policy) (D.Return B.initial) on_win) (fun b -> b) ==
       D.probability (E.observe program (step p policy) (D.Return B.initial) on_win) (fun b -> b))
  = initial_project policy;
    observe_sound p policy program B.initial on_win (D.indicator (fun b -> b))
