module TLS.PreimageSoundness

open FStar.Real
open TLS.Types
module H = TLS.Handles
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module PA = TLS.PreimageAccess
module R = TLS.PreimageReduction
module J = TLS.PreimageState
module S = TLS.PreimageSimulation
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let global_step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  : E.handler Core.request Core.response B.state =
  fun q state -> E.run (Core.implementation dh randomize_dh max_level q) (Pruning.step p policy) state

let selected_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (strong:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (n:PG.expand_name) (parent:H.handle) (resuming:bool) (args:bytes) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires PG.pi_child family n)
      (ensures
        D.expect (Context.interpret (R.implementation p background family dh randomize_dh max_level)
          (S.remote_step p family max_level strong) (Core.Expand n parent resuming args) (local,remote))
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
        D.expect (global_step p (R.hybrid_policy background family max_level strong) dh randomize_dh max_level
          (Core.Expand n parent resuming args) (J.join family max_level (local,remote))) test)
  = D.expect_map (E.run
      (R.implementation p background family dh randomize_dh max_level (Core.Expand n parent resuming args) local)
      (S.remote_step p family max_level strong) remote) Context.merge
      (fun x -> test (Projection.result (J.join family max_level) x));
    S.forward_law p background family max_level strong (PG.ExpandChild n parent resuming args) local remote test

let nonselected_implementation (p:C.primitives) (background:B.policy) (family:PG.pi_family)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (local:B.state)
  : Lemma
      (requires not (PA.selected family q))
      (ensures R.implementation p background family dh randomize_dh max_level q local ==
        Context.reduce (Core.implementation dh randomize_dh max_level q)
          (R.backend p background family max_level) local)
  = match q with
    | Core.Expand _ _ _ _ | Core.Register _ _ _ _ | Core.Generate _ |
      Core.Combine _ _ | Core.Extract _ _ _ | Core.GetOutput _ -> ()

let nonselected_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (strong:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (state:B.state & B.state)
  (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (requires not (PA.selected family q))
      (ensures
        D.expect (Context.interpret (R.implementation p background family dh randomize_dh max_level)
          (S.remote_step p family max_level strong) q state)
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
        D.expect (global_step p (R.hybrid_policy background family max_level strong)
          dh randomize_dh max_level q (J.join family max_level state)) test)
  = nonselected_implementation p background family dh randomize_dh max_level q (fst state);
    PA.implementation_access family dh randomize_dh max_level q;
    D.expect_map (E.run (R.implementation p background family dh randomize_dh max_level q (fst state))
      (S.remote_step p family max_level strong) (snd state)) Context.merge
      (fun x -> test (Projection.result (J.join family max_level) x));
    S.run_sound p background family max_level strong (Core.implementation dh randomize_dh max_level q)
      (fst state) (snd state) test

let call_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (strong:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (state:B.state & B.state)
  (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.implementation p background family dh randomize_dh max_level)
          (S.remote_step p family max_level strong) q state)
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
       D.expect (global_step p (R.hybrid_policy background family max_level strong)
          dh randomize_dh max_level q (J.join family max_level state)) test)
  = let proof =
    match (q <: Core.request) as q' returns
      (test:(E.result (Core.response q' & B.state) -> Tot real) -> Lemma
        (D.expect (Context.interpret (R.implementation p background family dh randomize_dh max_level)
            (S.remote_step p family max_level strong) q' state)
            (fun x -> test (Projection.result (J.join family max_level) x)) ==
         D.expect (global_step p (R.hybrid_policy background family max_level strong)
            dh randomize_dh max_level q' (J.join family max_level state)) test)) with
    | Core.Expand n parent resuming args -> fun test ->
      if PG.pi_child family n then
        selected_law p background family strong dh randomize_dh max_level n parent resuming args (fst state) (snd state) test
      else nonselected_law p background family strong dh randomize_dh max_level (Core.Expand n parent resuming args) state test
    | other -> fun test -> nonselected_law p background family strong dh randomize_dh max_level other state test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy) (family:PG.pi_family) (strong:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (program:O.code Core.request Core.response a) (local remote:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Context.reduce program (R.implementation p background family dh randomize_dh max_level) local)
          (S.remote_step p family max_level strong) remote)
          (fun x -> test (Projection.result (J.join family max_level) (Context.merge x))) ==
       D.expect (E.run (O.link program (Core.implementation dh randomize_dh max_level))
          (Pruning.step p (R.hybrid_policy background family max_level strong))
          (J.join family max_level (local,remote))) test)
  = Context.sound program (R.implementation p background family dh randomize_dh max_level)
      (S.remote_step p family max_level strong) local remote (fun x -> test (Projection.result (J.join family max_level) x));
    assert (global_step p (R.hybrid_policy background family max_level strong) dh randomize_dh max_level ==
      (fun q state -> E.run (Core.implementation dh randomize_dh max_level q)
        (Pruning.step p (R.hybrid_policy background family max_level strong)) state)) by (FStar.Tactics.trefl ());
    Projection.run program (global_step p (R.hybrid_policy background family max_level strong) dh randomize_dh max_level)
      (Context.interpret (R.implementation p background family dh randomize_dh max_level) (S.remote_step p family max_level strong))
      (J.join family max_level) (call_law p background family strong dh randomize_dh max_level) (local,remote) test;
    E.run_link program (Core.implementation dh randomize_dh max_level)
      (Pruning.step p (R.hybrid_policy background family max_level strong)) (J.join family max_level (local,remote)) test
