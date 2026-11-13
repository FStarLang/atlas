module TLS.SODHSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module R = TLS.SODHReduction
module J = TLS.SODHState
module PA = TLS.SODHAccess
module Shared = TLS.SplitRemote
module Local = TLS.SplitLocal
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let remote_step (p:C.primitives) (dh:Core.dh) (max_level:nat) (bit:bool)
  : E.handler PG.sodh_request PG.sodh_response B.state =
  fun q state -> E.run (PG.sodh_implementation dh max_level bit q) (Pruning.step p PG.sodh_policy) state

let remote_agrees (background:B.policy)
  : Lemma (Shared.agrees J.layout PG.sodh_policy (R.hybrid_policy background))
  = ()

let local_agrees (background:B.policy)
  : Lemma (Local.agrees J.layout (R.local_policy background) (R.hybrid_policy background))
  = ()

let local_implementation (p:C.primitives) (background:B.policy) (max_level:nat) (q:B.request) (local:B.state)
  : Lemma
      (requires Local.allowed J.layout q)
      (ensures R.backend p background max_level q local == O.sample (Pruning.step p (R.local_policy background) q local))
  = match q with
    | B.Get _ _ | B.Set _ _ _ _ _ | B.QueryLog _ _ | B.Unique _ _ _ _ |
      B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let local_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (q:B.request) (local remote:B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires Local.allowed J.layout q)
      (ensures
        D.expect (Context.interpret (R.backend p background max_level)
          (remote_step p dh max_level bit) q (local,remote))
          (fun x -> test (Projection.result J.join x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background) q (J.join (local,remote))) test)
  = let handler = remote_step p dh max_level bit in
    let score = fun x -> test (Projection.result J.join x) in
    local_implementation p background max_level q local;
    local_agrees background;
    D.expect_map (E.run (R.backend p background max_level q local) handler remote) Context.merge score;
    Context.sample_sound (Pruning.step p (R.local_policy background) q local) handler remote score;
    Local.call_law p J.layout (R.local_policy background) (R.hybrid_policy background) remote q local test;
    D.expect_ext (Pruning.step p (R.local_policy background) q local)
      (fun x -> match x with | E.Win -> score E.Win
       | E.Normal (value,next) -> score (E.Normal (value,(next,remote))))
      (fun x -> test (Projection.result (Local.project J.layout remote) x))

let get_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (h:H.handle) (local remote:B.state) (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (requires H.level h <= max_level)
      (ensures
        D.expect (Context.interpret (R.backend p background max_level)
          (remote_step p dh max_level bit) (B.Get HS h) (local,remote))
          (fun x -> test (Projection.result J.join x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background) (B.Get HS h) (J.join (local,remote))) test)
  = let handler = remote_step p dh max_level bit in
    let score = fun x -> test (Projection.result J.join x) in
    E.run_invoke (B.Get HS h) (Pruning.step p PG.sodh_policy) remote;
    D.expect_map (E.run (R.backend p background max_level (B.Get HS h) local) handler remote) Context.merge score;
    Context.forward_sound (PG.ReadHS h) local handler remote score;
    Shared.get_law p J.layout PG.sodh_policy (R.hybrid_policy background) HS h local remote test;
    D.expect_ext (Pruning.step p PG.sodh_policy (B.Get HS h) remote)
      (fun x -> match x with | E.Win -> score E.Win
       | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
      (fun x -> test (Projection.result (Shared.project J.layout local) x))

let salt_set_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires H.level h <= max_level)
      (ensures
        D.expect (Context.interpret (R.backend p background max_level)
          (remote_step p dh max_level bit) (B.Set ESALT at_level h honest key) (local,remote))
          (fun x -> test (Projection.result J.join x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background)
          (B.Set ESALT at_level h honest key) (J.join (local,remote))) test)
  = if H.name_of h <> ESALT || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      let handler = remote_step p dh max_level bit in
      let score = fun x -> test (Projection.result J.join x) in
      remote_agrees background;
      E.run_invoke (B.Set ESALT (Some (H.level h)) h honest key) (Pruning.step p PG.sodh_policy) remote;
      D.expect_map (E.run (R.backend p background max_level (B.Set ESALT at_level h honest key) local)
        handler remote) Context.merge score;
      Context.forward_sound (PG.RegisterSalt h honest key) local handler remote score;
      Shared.set_law p J.layout PG.sodh_policy (R.hybrid_policy background)
        ESALT (Some (H.level h)) h honest key local remote test;
      B.set_level p (R.hybrid_policy background) ESALT (Some (H.level h)) at_level h honest key (J.join (local,remote));
      D.expect_ext (Pruning.step p PG.sodh_policy (B.Set ESALT (Some (H.level h)) h honest key) remote)
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
        (fun x -> test (Projection.result (Shared.project J.layout local) x))
    )

let call_law (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (q:B.request) (state:B.state & B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires PA.allowed max_level q)
      (ensures
        D.expect (Context.interpret (R.backend p background max_level) (remote_step p dh max_level bit) q state)
          (fun x -> test (Projection.result J.join x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background) q (J.join state)) test)
  = let proof =
    match (q <: B.request) as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) -> Lemma
        (requires PA.allowed max_level q')
        (ensures
          D.expect (Context.interpret (R.backend p background max_level) (remote_step p dh max_level bit) q' state)
            (fun x -> test (Projection.result J.join x)) ==
          D.expect (Pruning.step p (R.hybrid_policy background) q' (J.join state)) test)) with
    | B.Get n h -> fun test ->
      if n = HS then get_law p background dh max_level bit h (fst state) (snd state) test
      else local_law p background dh max_level bit (B.Get n h) (fst state) (snd state) test
    | B.Set n at_level h honest key -> fun test ->
      if n = ESALT then salt_set_law p background dh max_level bit at_level h honest key (fst state) (snd state) test
      else local_law p background dh max_level bit (B.Set n at_level h honest key) (fst state) (snd state) test
    | B.QueryLog n h -> fun test ->
      local_law p background dh max_level bit (B.QueryLog n h) (fst state) (snd state) test
    | B.Unique n h honest key -> fun test ->
      local_law p background dh max_level bit (B.Unique n h honest key) (fst state) (snd state) test
    | B.Eval input -> fun test -> local_law p background dh max_level bit (B.Eval input) (fst state) (snd state) test
    | B.ReadExponent _ | B.WriteExponent _ _ -> fun _ -> ()
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat) (bit:bool)
  (program:O.code B.request B.response a) (local remote:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires Access.uses program (PA.allowed max_level))
      (ensures
        D.expect (E.run (Context.reduce program (R.backend p background max_level) local)
          (remote_step p dh max_level bit) remote)
          (fun x -> test (Projection.result J.join (Context.merge x))) ==
        D.expect (E.run program (Pruning.step p (R.hybrid_policy background)) (J.join (local,remote))) test)
  = Context.sound program (R.backend p background max_level) (remote_step p dh max_level bit)
      local remote (fun x -> test (Projection.result J.join x));
    Access.run_projection program (PA.allowed max_level) (Pruning.step p (R.hybrid_policy background))
      (Context.interpret (R.backend p background max_level) (remote_step p dh max_level bit))
      J.join (fun q state test -> call_law p background dh max_level bit q state test) (local,remote) test
