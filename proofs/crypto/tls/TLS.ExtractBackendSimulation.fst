module TLS.ExtractBackendSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExtractReduction
module J = TLS.ExtractState
module S = TLS.ExtractSimulation
module KS = TLS.ExtractKeySimulation
module RS = TLS.ExtractRemoteSimulation
module Pruning = TLS.CryptoPruning
module PA = TLS.ExtractAccess
module Access = SSProve.Access
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let input_set_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires J.remote_slot target level n h /\ PA.allowed target level (B.Set n at_level h honest key))
      (ensures
        D.expect (Context.interpret (R.backend p background target level)
            (S.remote_step p target level bit) (B.Set n at_level h honest key) (local,remote))
          (fun x -> test (Projection.result (J.join target level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background target level bit)
          (B.Set n at_level h honest key) (J.join target level (local,remote))) test)
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      (match target with | ES | HS | AS -> ());
      let remote_level = if n = DH then None else Some level in
      let handler = S.remote_step p target level bit in
      let score = fun x -> test (Projection.result (J.join target level) x) in
      E.run_invoke (B.Set n remote_level h honest key) (Pruning.step p (PG.xt_policy target level bit)) remote;
      assert (handler (PG.RegisterInput n h honest key) remote ==
        Pruning.step p (PG.xt_policy target level bit) (B.Set n remote_level h honest key) remote);
      D.expect_map (E.run (R.backend p background target level (B.Set n at_level h honest key) local)
        handler remote) Context.merge score;
      Context.forward_sound (PG.RegisterInput n h honest key) local handler remote score;
      RS.set_law p background target level bit n remote_level h honest key local remote test;
      B.set_level p (R.hybrid_policy background target level bit) n remote_level at_level
        h honest key (J.join target level (local,remote));
      D.expect_ext (Pruning.step p (PG.xt_policy target level bit) (B.Set n remote_level h honest key) remote)
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
        (fun x -> test (Projection.result (RS.project target level local) x))
    )

let call_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (q:B.request) (state:B.state & B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires PA.allowed target level q)
      (ensures
        D.expect (Context.interpret (R.backend p background target level)
          (S.remote_step p target level bit) q state)
          (fun x -> test (Projection.result (J.join target level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background target level bit)
          q (J.join target level state)) test)
  = let proof =
    match (q <: B.request) as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) -> Lemma
        (requires PA.allowed target level q')
        (ensures
          D.expect (Context.interpret (R.backend p background target level)
            (S.remote_step p target level bit) q' state)
            (fun x -> test (Projection.result (J.join target level) x)) ==
          D.expect (Pruning.step p (R.hybrid_policy background target level bit)
            q' (J.join target level state)) test)) with
    | B.Get n h -> fun test -> S.get_law p background target level bit n h (fst state) (snd state) test
    | B.Set n at_level h honest key -> fun test ->
      if J.remote_slot target level n h then
        input_set_law p background target level bit n at_level h honest key (fst state) (snd state) test
      else KS.set_law p background target level bit n at_level h honest key (fst state) (snd state) test
    | B.QueryLog n h -> fun test -> S.query_law p background target level bit n h (fst state) (snd state) test
    | B.Unique n h honest key -> fun test ->
      S.unique_law p background target level bit n h honest key (fst state) (snd state) test
    | B.WriteExponent x e -> fun test ->
      S.write_exponent_law p background target level bit x e (fst state) (snd state) test
    | B.Eval input -> fun test ->
      S.local_law p background target level bit (B.Eval input) (fst state) (snd state) test
    | B.ReadExponent x -> fun test ->
      S.local_law p background target level bit (B.ReadExponent x) (fst state) (snd state) test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool)
  (program:O.code B.request B.response a) (local remote:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires Access.uses program (PA.allowed target level))
      (ensures
        D.expect (E.run (Context.reduce program (R.backend p background target level) local)
          (S.remote_step p target level bit) remote)
          (fun x -> test (Projection.result (J.join target level) (Context.merge x))) ==
        D.expect (E.run program (Pruning.step p (R.hybrid_policy background target level bit))
          (J.join target level (local,remote))) test)
  = Context.sound program (R.backend p background target level) (S.remote_step p target level bit)
      local remote (fun x -> test (Projection.result (J.join target level) x));
    Access.run_projection program (PA.allowed target level)
      (Pruning.step p (R.hybrid_policy background target level bit))
      (Context.interpret (R.backend p background target level) (S.remote_step p target level bit))
      (J.join target level) (fun q state test -> call_law p background target level bit q state test)
      (local,remote) test
