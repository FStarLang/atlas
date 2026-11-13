module TLS.SODHSoundness

open FStar.Real
open TLS.Types
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module PA = TLS.SODHAccess
module R = TLS.SODHReduction
module J = TLS.SODHState
module S = TLS.SODHSimulation
module Shared = TLS.SplitRemote
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let global_step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  : E.handler Core.request Core.response B.state =
  fun q state -> E.run (Core.implementation dh bit max_level q) (Pruning.step p policy) state

let forward_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (q:PG.sodh_request) (local remote:B.state) (test:E.result (PG.sodh_response q & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Context.forward q local) (S.remote_step p dh max_level bit) remote)
          (fun x -> test (Projection.result J.join (Context.merge x))) ==
       D.expect (E.run (PG.sodh_implementation dh max_level bit q)
          (Pruning.step p (R.hybrid_policy background)) (J.join (local,remote))) test)
  = PA.primitive_access dh max_level bit q;
    S.remote_agrees background;
    Context.forward_sound q local (S.remote_step p dh max_level bit) remote
      (fun x -> test (Projection.result J.join x));
    Shared.run_sound p J.layout PG.sodh_policy (R.hybrid_policy background)
      (PG.sodh_implementation dh max_level bit q) local remote test;
    D.expect_ext (E.run (PG.sodh_implementation dh max_level bit q) (Pruning.step p PG.sodh_policy) remote)
      (fun x -> match x with | E.Win -> test (Projection.result J.join E.Win)
       | E.Normal (value,next) -> test (Projection.result J.join (E.Normal (value,(local,next)))))
      (fun x -> test (Projection.result (Shared.project J.layout local) x))

let selected_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (q:Core.request) (local remote:B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (requires PA.selected q)
      (ensures
        D.expect (Context.interpret (R.implementation p background dh max_level)
          (S.remote_step p dh max_level bit) q (local,remote))
          (fun x -> test (Projection.result J.join x)) ==
        D.expect (global_step p (R.hybrid_policy background) dh max_level bit q (J.join (local,remote))) test)
  = D.expect_map (E.run (R.implementation p background dh max_level q local)
      (S.remote_step p dh max_level bit) remote) Context.merge (fun x -> test (Projection.result J.join x));
    let proof =
      match (q <: Core.request) as q' returns
        (test:(E.result (Core.response q' & B.state) -> Tot real) -> Lemma
          (requires PA.selected q')
          (ensures
            D.expect (E.run (R.implementation p background dh max_level q' local)
              (S.remote_step p dh max_level bit) remote)
              (fun x -> test (Projection.result J.join (Context.merge x))) ==
            D.expect (global_step p (R.hybrid_policy background) dh max_level bit q' (J.join (local,remote))) test)) with
      | Core.Generate group -> fun test -> forward_law p background dh max_level bit (PG.GenerateDH group) local remote test
      | Core.Combine x y -> fun test -> forward_law p background dh max_level bit (PG.CombineDH x y) local remote test
      | Core.Extract _ left right -> fun test ->
        forward_law p background dh max_level bit (PG.ExtractHS left right) local remote test
      | _ -> fun _ -> ()
    in proof test

let nonselected_implementation (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat)
  (q:Core.request) (local:B.state)
  : Lemma
      (requires not (PA.selected q))
      (ensures R.implementation p background dh max_level q local ==
        Context.reduce (Core.implementation dh false max_level q) (R.backend p background max_level) local)
  = match q with
    | Core.Expand _ _ _ _ | Core.Register _ _ _ _ | Core.Generate _ |
      Core.Combine _ _ | Core.Extract _ _ _ | Core.GetOutput _ -> ()

let nonselected_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (q:Core.request) (state:B.state & B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (requires not (PA.selected q))
      (ensures
        D.expect (Context.interpret (R.implementation p background dh max_level) (S.remote_step p dh max_level bit) q state)
          (fun x -> test (Projection.result J.join x)) ==
        D.expect (global_step p (R.hybrid_policy background) dh max_level bit q (J.join state)) test)
  = nonselected_implementation p background dh max_level q (fst state);
    PA.implementation_access dh max_level q;
    PA.nonselected_randomization dh max_level bit q;
    D.expect_map (E.run (R.implementation p background dh max_level q (fst state))
      (S.remote_step p dh max_level bit) (snd state)) Context.merge (fun x -> test (Projection.result J.join x));
    S.run_sound p background dh max_level bit (Core.implementation dh false max_level q)
      (fst state) (snd state) test

let call_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (q:Core.request) (state:B.state & B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.implementation p background dh max_level) (S.remote_step p dh max_level bit) q state)
          (fun x -> test (Projection.result J.join x)) ==
       D.expect (global_step p (R.hybrid_policy background) dh max_level bit q (J.join state)) test)
  = if PA.selected q then selected_law p background dh max_level bit q (fst state) (snd state) test
    else nonselected_law p background dh max_level bit q state test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (program:O.code Core.request Core.response a) (local remote:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Context.reduce program (R.implementation p background dh max_level) local)
          (S.remote_step p dh max_level bit) remote)
          (fun x -> test (Projection.result J.join (Context.merge x))) ==
       D.expect (E.run (O.link program (Core.implementation dh bit max_level))
          (Pruning.step p (R.hybrid_policy background)) (J.join (local,remote))) test)
  = Context.sound program (R.implementation p background dh max_level) (S.remote_step p dh max_level bit)
      local remote (fun x -> test (Projection.result J.join x));
    assert (global_step p (R.hybrid_policy background) dh max_level bit ==
      (fun q state -> E.run (Core.implementation dh bit max_level q) (Pruning.step p (R.hybrid_policy background)) state))
      by (FStar.Tactics.trefl ());
    Projection.run program (global_step p (R.hybrid_policy background) dh max_level bit)
      (Context.interpret (R.implementation p background dh max_level) (S.remote_step p dh max_level bit))
      J.join (call_law p background dh max_level bit) (local,remote) test;
    E.run_link program (Core.implementation dh bit max_level)
      (Pruning.step p (R.hybrid_policy background)) (J.join (local,remote)) test
