module TLS.ExpandSoundness

open FStar.Real
open TLS.Types
module H = TLS.Handles
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module PA = TLS.PrimitiveAccess
module R = TLS.ExpandReduction
module J = TLS.ExpandState
module S = TLS.ExpandSimulation
module BS = TLS.ExpandBackendSimulation
module RS = TLS.ExpandRemoteSimulation
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let global_step (p:C.primitives) (policy:B.policy)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  : E.handler Core.request Core.response B.state =
  fun q state -> E.run (Core.implementation dh randomize_dh max_level q) (Pruning.step p policy) state

let selected_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (n:PG.expand_name) (parent:H.handle) (resuming:bool) (args:bytes) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires PG.child representative n /\ H.level parent == level)
      (ensures
        D.expect (Context.interpret
          (R.implementation p background representative level dh randomize_dh max_level)
          (S.remote_step p representative level bit) (Core.Expand n parent resuming args) (local,remote))
          (fun x -> test (Projection.result (J.join representative level) x)) ==
        D.expect (global_step p (R.hybrid_policy background representative level bit)
          dh randomize_dh max_level (Core.Expand n parent resuming args)
          (J.join representative level (local,remote))) test)
  = if PG.destination_level representative level > max_level then (
      PA.child_resumption representative n;
      (match Core.label n resuming with
       | None -> ()
       | Some label -> assert (H.level (H.Expand n label parent args) > max_level))
    ) else (
      let handler = S.remote_step p representative level bit in
      let score = fun x -> test (Projection.result (J.join representative level) x) in
      D.expect_map (E.run
        (R.implementation p background representative level dh randomize_dh max_level
          (Core.Expand n parent resuming args) local) handler remote) Context.merge score;
      Context.forward_sound (PG.ExpandChild n parent resuming args) local handler remote score;
      PA.selected_expand_implementation representative level max_level n parent resuming args;
      RS.expand_sound p background representative level max_level bit n parent resuming args local remote test;
      D.expect_ext (E.run (Core.expand max_level n parent resuming args)
        (Pruning.step p (PG.xp_policy representative level bit)) remote)
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
        (fun x -> test (Projection.result (RS.project representative level local) x))
    )

let nonselected_implementation (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (local:B.state)
  : Lemma
      (requires not (PA.xp_selected representative level q))
      (ensures R.implementation p background representative level dh randomize_dh max_level q local ==
        Context.reduce (Core.implementation dh randomize_dh max_level q)
          (R.backend p background representative level) local)
  = match q with
    | Core.Expand _ _ _ _ | Core.Register _ _ _ _ | Core.Generate _ |
      Core.Combine _ _ | Core.Extract _ _ _ | Core.GetOutput _ -> ()

let nonselected_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (state:B.state & B.state)
  (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (requires not (PA.xp_selected representative level q))
      (ensures D.expect (Context.interpret
          (R.implementation p background representative level dh randomize_dh max_level)
          (S.remote_step p representative level bit) q state)
          (fun x -> test (Projection.result (J.join representative level) x)) ==
       D.expect (global_step p (R.hybrid_policy background representative level bit)
          dh randomize_dh max_level q (J.join representative level state)) test)
  = nonselected_implementation p background representative level dh randomize_dh max_level q (fst state);
    PA.implementation_access representative level dh randomize_dh max_level q;
    D.expect_map (E.run
      (R.implementation p background representative level dh randomize_dh max_level q (fst state))
      (S.remote_step p representative level bit) (snd state)) Context.merge
      (fun x -> test (Projection.result (J.join representative level) x));
    BS.run_sound p background representative level bit
      (Core.implementation dh randomize_dh max_level q) (fst state) (snd state) test

let call_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (state:B.state & B.state)
  (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret
          (R.implementation p background representative level dh randomize_dh max_level)
          (S.remote_step p representative level bit) q state)
          (fun x -> test (Projection.result (J.join representative level) x)) ==
       D.expect (global_step p (R.hybrid_policy background representative level bit)
          dh randomize_dh max_level q (J.join representative level state)) test)
  = let proof =
    match (q <: Core.request) as q' returns
      (test:(E.result (Core.response q' & B.state) -> Tot real) -> Lemma
        (D.expect (Context.interpret
            (R.implementation p background representative level dh randomize_dh max_level)
            (S.remote_step p representative level bit) q' state)
            (fun x -> test (Projection.result (J.join representative level) x)) ==
         D.expect (global_step p (R.hybrid_policy background representative level bit)
            dh randomize_dh max_level q' (J.join representative level state)) test)) with
    | Core.Expand n parent resuming args -> fun test ->
      if PG.child representative n && H.level parent = level then
        selected_law p background representative level bit dh randomize_dh max_level
          n parent resuming args (fst state) (snd state) test
      else nonselected_law p background representative level bit dh randomize_dh max_level
        (Core.Expand n parent resuming args) state test
    | other -> fun test ->
      nonselected_law p background representative level bit dh randomize_dh max_level other state test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (program:O.code Core.request Core.response a) (local remote:B.state)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run
          (Context.reduce program (R.implementation p background representative level dh randomize_dh max_level) local)
          (S.remote_step p representative level bit) remote)
          (fun x -> test (Projection.result (J.join representative level) (Context.merge x))) ==
       D.expect (E.run (O.link program (Core.implementation dh randomize_dh max_level))
          (Pruning.step p (R.hybrid_policy background representative level bit))
          (J.join representative level (local,remote))) test)
  = Context.sound program (R.implementation p background representative level dh randomize_dh max_level)
      (S.remote_step p representative level bit) local remote
      (fun x -> test (Projection.result (J.join representative level) x));
    assert (global_step p (R.hybrid_policy background representative level bit) dh randomize_dh max_level ==
      (fun q state -> E.run (Core.implementation dh randomize_dh max_level q)
        (Pruning.step p (R.hybrid_policy background representative level bit)) state))
      by (FStar.Tactics.trefl ());
    Projection.run program
      (global_step p (R.hybrid_policy background representative level bit) dh randomize_dh max_level)
      (Context.interpret (R.implementation p background representative level dh randomize_dh max_level)
        (S.remote_step p representative level bit))
      (J.join representative level) (call_law p background representative level bit dh randomize_dh max_level)
      (local,remote) test;
    E.run_link program (Core.implementation dh randomize_dh max_level)
      (Pruning.step p (R.hybrid_policy background representative level bit))
      (J.join representative level (local,remote)) test
