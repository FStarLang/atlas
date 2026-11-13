module TLS.ExtractSoundness

open FStar.Real
open TLS.Types
module H = TLS.Handles
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module PA = TLS.ExtractAccess
module R = TLS.ExtractReduction
module J = TLS.ExtractState
module S = TLS.ExtractSimulation
module BS = TLS.ExtractBackendSimulation
module RS = TLS.ExtractRemoteSimulation
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let global_step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (max_level:nat)
  : E.handler Core.request Core.response B.state =
  fun q state -> E.run (Core.implementation dh true max_level q) (Pruning.step p policy) state

let selected_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (dh:Core.dh) (max_level:nat)
  (left right:H.handle) (local remote:B.state) (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires H.level (H.Extract target left right) = level)
      (ensures
        D.expect (Context.interpret (R.implementation p background target level dh max_level)
          (S.remote_step p target level bit) (Core.Extract target left right) (local,remote))
          (fun x -> test (Projection.result (J.join target level) x)) ==
        D.expect (global_step p (R.hybrid_policy background target level bit)
          dh max_level (Core.Extract target left right) (J.join target level (local,remote))) test)
  = if level > max_level then ()
    else (
      let handler = S.remote_step p target level bit in
      let score = fun x -> test (Projection.result (J.join target level) x) in
      D.expect_map (E.run
        (R.implementation p background target level dh max_level (Core.Extract target left right) local)
        handler remote) Context.merge score;
      Context.forward_sound (PG.Extract left right) local handler remote score;
      PA.selected_implementation target level max_level left right;
      RS.extract_sound p background target level bit left right local remote test;
      D.expect_ext (E.run (Core.extract (target = HS) level target left right)
        (Pruning.step p (PG.xt_policy target level bit)) remote)
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
        (fun x -> test (Projection.result (RS.project target level local) x))
    )

let nonselected_implementation (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (dh:Core.dh) (max_level:nat) (q:Core.request) (local:B.state)
  : Lemma
      (requires not (PA.selected target level q))
      (ensures R.implementation p background target level dh max_level q local ==
        Context.reduce (Core.implementation dh true max_level q) (R.backend p background target level) local)
  = match q with
    | Core.Expand _ _ _ _ | Core.Register _ _ _ _ | Core.Generate _ |
      Core.Combine _ _ | Core.Extract _ _ _ | Core.GetOutput _ -> ()

let nonselected_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (dh:Core.dh) (max_level:nat)
  (q:Core.request) (state:B.state & B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (requires not (PA.selected target level q))
      (ensures D.expect (Context.interpret (R.implementation p background target level dh max_level)
          (S.remote_step p target level bit) q state)
          (fun x -> test (Projection.result (J.join target level) x)) ==
       D.expect (global_step p (R.hybrid_policy background target level bit)
          dh max_level q (J.join target level state)) test)
  = nonselected_implementation p background target level dh max_level q (fst state);
    PA.implementation_access target level dh max_level q;
    D.expect_map (E.run (R.implementation p background target level dh max_level q (fst state))
      (S.remote_step p target level bit) (snd state)) Context.merge
      (fun x -> test (Projection.result (J.join target level) x));
    BS.run_sound p background target level bit (Core.implementation dh true max_level q)
      (fst state) (snd state) test

let call_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (dh:Core.dh) (max_level:nat)
  (q:Core.request) (state:B.state & B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.implementation p background target level dh max_level)
          (S.remote_step p target level bit) q state)
          (fun x -> test (Projection.result (J.join target level) x)) ==
       D.expect (global_step p (R.hybrid_policy background target level bit)
          dh max_level q (J.join target level state)) test)
  = let proof =
    match (q <: Core.request) as q' returns
      (test:(E.result (Core.response q' & B.state) -> Tot real) -> Lemma
        (D.expect (Context.interpret (R.implementation p background target level dh max_level)
            (S.remote_step p target level bit) q' state)
            (fun x -> test (Projection.result (J.join target level) x)) ==
         D.expect (global_step p (R.hybrid_policy background target level bit)
            dh max_level q' (J.join target level state)) test)) with
    | Core.Extract n left right -> fun test ->
      if n = target && H.level (H.Extract n left right) = level then
        selected_law p background target level bit dh max_level left right (fst state) (snd state) test
      else nonselected_law p background target level bit dh max_level (Core.Extract n left right) state test
    | other -> fun test -> nonselected_law p background target level bit dh max_level other state test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (dh:Core.dh) (max_level:nat)
  (program:O.code Core.request Core.response a) (local remote:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Context.reduce program (R.implementation p background target level dh max_level) local)
          (S.remote_step p target level bit) remote)
          (fun x -> test (Projection.result (J.join target level) (Context.merge x))) ==
       D.expect (E.run (O.link program (Core.implementation dh true max_level))
          (Pruning.step p (R.hybrid_policy background target level bit))
          (J.join target level (local,remote))) test)
  = Context.sound program (R.implementation p background target level dh max_level)
      (S.remote_step p target level bit) local remote (fun x -> test (Projection.result (J.join target level) x));
    assert (global_step p (R.hybrid_policy background target level bit) dh max_level ==
      (fun q state -> E.run (Core.implementation dh true max_level q)
        (Pruning.step p (R.hybrid_policy background target level bit)) state)) by (FStar.Tactics.trefl ());
    Projection.run program (global_step p (R.hybrid_policy background target level bit) dh max_level)
      (Context.interpret (R.implementation p background target level dh max_level) (S.remote_step p target level bit))
      (J.join target level) (call_law p background target level bit dh max_level) (local,remote) test;
    E.run_link program (Core.implementation dh true max_level)
      (Pruning.step p (R.hybrid_policy background target level bit)) (J.join target level (local,remote)) test
