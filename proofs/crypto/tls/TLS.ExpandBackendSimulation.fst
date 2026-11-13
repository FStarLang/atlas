module TLS.ExpandBackendSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExpandReduction
module J = TLS.ExpandState
module S = TLS.ExpandSimulation
module KS = TLS.ExpandKeySimulation
module RS = TLS.ExpandRemoteSimulation
module Pruning = TLS.CryptoPruning
module PA = TLS.PrimitiveAccess
module Access = SSProve.Access
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let parent_set_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires H.level h == level)
      (ensures
        D.expect (Context.interpret (R.backend p background representative level)
            (S.remote_step p representative level bit)
            (B.Set (fst (Dep.parents representative)) at_level h honest key) (local,remote))
          (fun x -> test (Projection.result (J.join representative level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
          (B.Set (fst (Dep.parents representative)) at_level h honest key)
          (J.join representative level (local,remote))) test)
  = let n = fst (Dep.parents representative) in
    if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      let handler = S.remote_step p representative level bit in
      let score = fun x -> test (Projection.result (J.join representative level) x) in
      E.run_invoke (B.Set n (Some level) h honest key)
        (Pruning.step p (PG.xp_policy representative level bit)) remote;
      assert (handler (PG.RegisterParent h honest key) remote ==
        Pruning.step p (PG.xp_policy representative level bit) (B.Set n (Some level) h honest key) remote);
      D.expect_map (E.run (R.backend p background representative level
        (B.Set n at_level h honest key) local) handler remote) Context.merge score;
      Context.forward_sound (PG.RegisterParent h honest key) local handler remote score;
      RS.set_law p background representative level bit n (Some level) h honest key local remote test;
      B.set_level p (R.hybrid_policy background representative level bit) n
        (Some level) at_level h honest key (J.join representative level (local,remote));
      D.expect_ext (Pruning.step p (PG.xp_policy representative level bit)
        (B.Set n (Some level) h honest key) remote)
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
        (fun x -> test (Projection.result (RS.project representative level local) x))
    )

let call_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (q:B.request) (state:B.state & B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires PA.xp_allowed representative level q)
      (ensures
        D.expect (Context.interpret (R.backend p background representative level)
          (S.remote_step p representative level bit) q state)
          (fun x -> test (Projection.result (J.join representative level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
          q (J.join representative level state)) test)
  = let proof =
    match (q <: B.request) as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) -> Lemma
        (requires PA.xp_allowed representative level q')
        (ensures
          D.expect (Context.interpret (R.backend p background representative level)
            (S.remote_step p representative level bit) q' state)
            (fun x -> test (Projection.result (J.join representative level) x)) ==
          D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
            q' (J.join representative level state)) test)) with
    | B.Get n h -> fun test -> S.get_law p background representative level bit n h (fst state) (snd state) test
    | B.Set n at_level h honest key -> fun test ->
      if n = fst (Dep.parents representative) && H.level h = level then
        parent_set_law p background representative level bit at_level h honest key (fst state) (snd state) test
      else KS.set_law p background representative level bit n at_level h honest key (fst state) (snd state) test
    | B.QueryLog n h -> fun test -> S.query_law p background representative level bit n h (fst state) (snd state) test
    | B.Unique n h honest key -> fun test ->
      S.unique_law p background representative level bit n h honest key (fst state) (snd state) test
    | B.Eval (C.HashInput algorithm args) -> fun test ->
      S.hash_law p background representative level bit algorithm args (fst state) (snd state) test
    | B.WriteExponent x e -> fun test ->
      S.write_exponent_law p background representative level bit x e (fst state) (snd state) test
    | B.Eval input -> fun test ->
      S.local_law p background representative level bit (B.Eval input) (fst state) (snd state) test
    | B.ReadExponent x -> fun test ->
      S.local_law p background representative level bit (B.ReadExponent x) (fst state) (snd state) test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (program:O.code B.request B.response a) (local remote:B.state)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires Access.uses program (PA.xp_allowed representative level))
      (ensures
        D.expect (E.run (Context.reduce program (R.backend p background representative level) local)
          (S.remote_step p representative level bit) remote)
          (fun x -> test (Projection.result (J.join representative level) (Context.merge x))) ==
        D.expect (E.run program (Pruning.step p (R.hybrid_policy background representative level bit))
          (J.join representative level (local,remote))) test)
  = Context.sound program (R.backend p background representative level)
      (S.remote_step p representative level bit) local remote
      (fun x -> test (Projection.result (J.join representative level) x));
    Access.run_projection program (PA.xp_allowed representative level)
      (Pruning.step p (R.hybrid_policy background representative level bit))
      (Context.interpret (R.backend p background representative level) (S.remote_step p representative level bit))
      (J.join representative level)
      (fun q state test -> call_law p background representative level bit q state test)
      (local,remote) test
