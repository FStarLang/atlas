module TLS.ExtractSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExtractReduction
module J = TLS.ExtractState
module Shared = TLS.SplitRemote
module Pruning = TLS.CryptoPruning
module Access = TLS.ExtractAccess
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let remote_step (p:C.primitives) (target:PG.extract_name) (level:nat) (bit:bool)
  : E.handler PG.xt_request PG.xt_response B.state =
  fun q state -> E.run (PG.xt_implementation target level q)
    (Pruning.step p (PG.xt_policy target level bit)) state

let primitive_read (p:C.primitives) (target:PG.extract_name) (level:nat) (bit:bool)
  (n:name) (l:nat) (h:H.handle) (remote:B.state)
  : Lemma
      (requires (n = target /\ l = level /\ H.level h = level) \/
        (n = J.public_parent target /\ l <> level))
      (ensures remote_step p target level bit (PG.Read n l h) remote ==
        B.step p (PG.xt_policy target level bit) (B.Get n h) remote)
  = (match target with | ES | HS | AS -> ());
    E.run_invoke (B.Get n h) (Pruning.step p (PG.xt_policy target level bit)) remote

let primitive_query (p:C.primitives) (target:PG.extract_name) (level:nat) (bit:bool)
  (n:name) (h:H.handle) (remote:B.state)
  : Lemma
      (requires PG.xt_names target n)
      (ensures remote_step p target level bit (PG.QueryXT n h) remote ==
        B.step p (PG.xt_policy target level bit) (B.QueryLog n h) remote)
  = E.run_invoke (B.QueryLog n h) (Pruning.step p (PG.xt_policy target level bit)) remote

let query_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool)
  (n:name) (h:H.handle) (local remote:B.state)
  (test:E.result (option H.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background target level)
          (remote_step p target level bit) (B.QueryLog n h) (local,remote))
         (fun x -> test (Projection.result (J.join target level) x)) ==
       D.expect (Pruning.step p (R.hybrid_policy background target level bit)
         (B.QueryLog n h) (J.join target level (local,remote))) test)
  = let q = B.QueryLog n h in
    let remote_handler = remote_step p target level bit in
    let score = fun x -> test (Projection.result (J.join target level) x) in
    D.expect_map (E.run (R.backend p background target level q local) remote_handler remote)
      Context.merge score;
    J.log_lookup target level local remote n;
    if PG.xt_names target n then (
      primitive_query p target level bit n h remote;
      Context.forward_sound (PG.QueryXT n h) local remote_handler remote score
    ) else
      E.run_sample (B.step p (R.local_policy background) q local) remote_handler remote
        (fun x -> score (Context.merge x))

let get_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool)
  (n:name) (h:H.handle) (local remote:B.state)
  (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (requires Access.allowed target level (B.Get n h))
      (ensures
        D.expect (Context.interpret (R.backend p background target level)
            (remote_step p target level bit) (B.Get n h) (local,remote))
           (fun x -> test (Projection.result (J.join target level) x)) ==
         D.expect (Pruning.step p (R.hybrid_policy background target level bit)
           (B.Get n h) (J.join target level (local,remote))) test)
  = let q = B.Get n h in
    let remote_handler = remote_step p target level bit in
    let score = fun x -> test (Projection.result (J.join target level) x) in
    D.expect_map (E.run (R.backend p background target level q local) remote_handler remote)
      Context.merge score;
    J.get_lookup target level local remote n h;
    Shared.get_expect p (R.hybrid_policy background target level bit) n h
      (J.join target level (local,remote)) test;
    if (n = target && H.level h = level) || n = J.public_parent target then (
      let l = if n = target && H.level h = level then level else level+1 in
      primitive_read p target level bit n l h remote;
      Context.forward_sound (PG.Read n l h) local remote_handler remote score;
      Shared.get_expect p (PG.xt_policy target level bit) n h remote
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
    ) else (
      Context.sample_sound (B.step p (R.local_policy background) q local) remote_handler remote score;
      Shared.get_expect p (R.local_policy background) n h local
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(next,remote))))
    )

let write_exponent_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool)
  (x e:nat) (local remote:B.state) (test:E.result (unit & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background target level)
          (remote_step p target level bit) (B.WriteExponent x e) (local,remote))
         (fun outcome -> test (Projection.result (J.join target level) outcome)) ==
       D.expect (Pruning.step p (R.hybrid_policy background target level bit)
         (B.WriteExponent x e) (J.join target level (local,remote))) test)
  = let q = B.WriteExponent x e in
    let remote_handler = remote_step p target level bit in
    let score = fun outcome -> test (Projection.result (J.join target level) outcome) in
    D.expect_map (E.run (R.backend p background target level q local) remote_handler remote)
      Context.merge score;
    Context.sample_sound (Pruning.step p (R.local_policy background) q local) remote_handler remote score;
    J.local_exponents target level local remote
      (fun other -> if other = x then Some e else local.exponents other);
    F.abstract_ext
      (fun other -> if other = x then Some e else (J.join target level (local,remote)).exponents other)
      (fun other -> if other = x then Some e else local.exponents other);
    let updated = {local with exponents=(fun other -> if other = x then Some e else local.exponents other)} in
    B.write_exponent_step p (R.local_policy background) x e local;
    B.write_exponent_step p (R.hybrid_policy background target level bit) x e (J.join target level (local,remote));
    assert (Pruning.step p (R.local_policy background) q local == D.Return (E.Normal ((),updated)));
    assert (Pruning.step p (R.hybrid_policy background target level bit) q (J.join target level (local,remote)) ==
      D.Return (E.Normal ((),J.join target level (updated,remote))));
    assert (R.backend p background target level q local == O.sample (Pruning.step p (R.local_policy background) q local))

let local_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (q:B.request) (local remote:B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires (match q with | B.Eval _ | B.ReadExponent _ -> True | _ -> False))
      (ensures
        D.expect (Context.interpret (R.backend p background target level)
            (remote_step p target level bit) q (local,remote))
           (fun x -> test (Projection.result (J.join target level) x)) ==
         D.expect (Pruning.step p (R.hybrid_policy background target level bit)
           q (J.join target level (local,remote))) test)
  = let remote_handler = remote_step p target level bit in
    let score = fun x -> test (Projection.result (J.join target level) x) in
    D.expect_map (E.run (R.backend p background target level q local) remote_handler remote) Context.merge score;
    Context.sample_sound (Pruning.step p (R.local_policy background) q local) remote_handler remote score;
    match q with | B.Eval _ | B.ReadExponent _ -> () | _ -> ()

let primitive_unique (p:C.primitives) (target:PG.extract_name) (level:nat) (bit:bool)
  (n:name) (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (remote:B.state)
  : Lemma
      (requires PG.xt_names target n)
      (ensures remote_step p target level bit (PG.UniqueXT n h honest key) remote ==
        B.step p (PG.xt_policy target level bit) (B.Unique n h honest key) remote)
  = E.run_invoke (B.Unique n h honest key) (Pruning.step p (PG.xt_policy target level bit)) remote

let unique_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool)
  (n:name) (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background target level)
          (remote_step p target level bit) (B.Unique n h honest key) (local,remote))
         (fun x -> test (Projection.result (J.join target level) x)) ==
       D.expect (Pruning.step p (R.hybrid_policy background target level bit)
         (B.Unique n h honest key) (J.join target level (local,remote))) test)
  = let q = B.Unique n h honest key in
    let remote_handler = remote_step p target level bit in
    let score = fun x -> test (Projection.result (J.join target level) x) in
    D.expect_map (E.run (R.backend p background target level q local) remote_handler remote) Context.merge score;
    J.log_lookup target level local remote n;
    if PG.xt_names target n then (
      primitive_unique p target level bit n h honest key remote;
      Context.forward_sound (PG.UniqueXT n h honest key) local remote_handler remote score;
      let policy = PG.xt_policy target level bit in
      match Log.unq (policy.pattern n) (policy.mapping n) h honest key (remote.stores n).log with
      | Log.Rejected | Log.Won -> ()
      | Log.Logged _ log -> J.remote_log target level local remote n log
    ) else (
      Context.sample_sound (B.step p (R.local_policy background) q local) remote_handler remote score;
      match Log.unq (background.pattern n) (background.mapping n) h honest key (local.stores n).log with
      | Log.Rejected | Log.Won -> ()
      | Log.Logged _ log -> J.local_log target level local remote n log
    )
