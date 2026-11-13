module TLS.ExpandSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExpandReduction
module J = TLS.ExpandState
module Pruning = TLS.CryptoPruning
module Access = TLS.PrimitiveAccess
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let remote_step (p:C.primitives) (representative:PG.expand_name) (level:nat) (bit:bool)
  : E.handler PG.xp_request PG.xp_response B.state =
  fun q state -> E.run (PG.xp_implementation representative level q)
    (Pruning.step p (PG.xp_policy representative level bit)) state

let primitive_read (p:C.primitives) (representative:PG.expand_name) (level:nat) (bit:bool)
  (h:H.handle) (remote:B.state)
  : Lemma
      (requires PG.child representative (H.name_of h) /\
        H.level h == PG.destination_level representative level)
      (ensures remote_step p representative level bit (PG.ReadChild h) remote ==
        B.step p (PG.xp_policy representative level bit) (B.Get (H.name_of h) h) remote)
  = E.run_invoke (B.Get (H.name_of h) h)
      (Pruning.step p (PG.xp_policy representative level bit)) remote

let primitive_query (p:C.primitives) (representative:PG.expand_name) (level:nat) (bit:bool)
  (n:name) (h:H.handle) (remote:B.state)
  : Lemma
      (requires PG.xp_names representative n)
      (ensures remote_step p representative level bit (PG.Query n h) remote ==
        B.step p (PG.xp_policy representative level bit) (B.QueryLog n h) remote)
  = E.run_invoke (B.QueryLog n h)
      (Pruning.step p (PG.xp_policy representative level bit)) remote

let query_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (n:name) (h:H.handle) (local remote:B.state)
  (test:E.result (option H.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background representative level)
          (remote_step p representative level bit) (B.QueryLog n h) (local,remote))
         (fun x -> test (Projection.result (J.join representative level) x)) ==
       D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
         (B.QueryLog n h) (J.join representative level (local,remote))) test)
  = let q = B.QueryLog n h in
    let remote_handler = remote_step p representative level bit in
    let score = fun x -> test (Projection.result (J.join representative level) x) in
    D.expect_map (E.run (R.backend p background representative level q local) remote_handler remote)
      Context.merge score;
    J.log_lookup representative level local remote n;
    if PG.xp_names representative n then (
      primitive_query p representative level bit n h remote;
      Context.forward_sound (PG.Query n h) local remote_handler remote score
    ) else
      E.run_sample (B.step p (R.local_policy background) q local) remote_handler remote
        (fun x -> score (Context.merge x))

let get_expect (p:C.primitives) (policy:B.policy) (n:name) (h:H.handle) (state:B.state)
  (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (D.expect (B.step p policy (B.Get n h) state) test ==
       D.expect (K.get h (state.stores n)) (fun value -> test (E.Normal (value,state))))
  = D.expect_map (K.get h (state.stores n)) (fun value -> E.Normal (value,state)) test

let get_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (n:name) (h:H.handle) (local remote:B.state)
  (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (requires Access.xp_allowed representative level (B.Get n h))
      (ensures
        D.expect (Context.interpret (R.backend p background representative level)
            (remote_step p representative level bit) (B.Get n h) (local,remote))
           (fun x -> test (Projection.result (J.join representative level) x)) ==
         D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
           (B.Get n h) (J.join representative level (local,remote))) test)
  = let q = B.Get n h in
    let remote_handler = remote_step p representative level bit in
    let score = fun x -> test (Projection.result (J.join representative level) x) in
    let joined = J.join representative level (local,remote) in
    D.expect_map (E.run (R.backend p background representative level q local) remote_handler remote)
      Context.merge score;
    J.get_lookup representative level local remote n h;
    get_expect p (R.hybrid_policy background representative level bit) n h joined test;
    if PG.child representative n && H.level h = PG.destination_level representative level then (
      if H.name_of h = n then (
        primitive_read p representative level bit h remote;
        Context.forward_sound (PG.ReadChild h) local remote_handler remote score;
        get_expect p (PG.xp_policy representative level bit) n h remote
          (fun x -> match x with | E.Win -> score E.Win
           | E.Normal (value,next) -> score (E.Normal (value,(local,next))))
      )
    ) else (
      Context.sample_sound (B.step p (R.local_policy background) q local) remote_handler remote score;
      get_expect p (R.local_policy background) n h local
        (fun x -> match x with | E.Win -> score E.Win
         | E.Normal (value,next) -> score (E.Normal (value,(next,remote))))
    )

let primitive_hash (p:C.primitives) (representative:PG.expand_name) (level:nat) (bit:bool)
  (algorithm:hash_algorithm) (args:bytes) (remote:B.state)
  : Lemma
      (remote_step p representative level bit (PG.Hash algorithm args) remote ==
       B.step p (PG.xp_policy representative level bit) (B.Eval (C.HashInput algorithm args)) remote)
  = E.run_invoke (B.Eval (C.HashInput algorithm args))
      (Pruning.step p (PG.xp_policy representative level bit)) remote

let hash_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (algorithm:hash_algorithm) (args:bytes) (local remote:B.state)
  (test:E.result (TLS.Secrets.secret & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background representative level)
          (remote_step p representative level bit) (B.Eval (C.HashInput algorithm args)) (local,remote))
         (fun x -> test (Projection.result (J.join representative level) x)) ==
       D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
         (B.Eval (C.HashInput algorithm args)) (J.join representative level (local,remote))) test)
  = let input = C.HashInput algorithm args in
    let remote_handler = remote_step p representative level bit in
    let score = fun x -> test (Projection.result (J.join representative level) x) in
    D.expect_map (E.run (R.backend p background representative level (B.Eval input) local) remote_handler remote)
      Context.merge score;
    primitive_hash p representative level bit algorithm args remote;
    Context.forward_sound (PG.Hash algorithm args) local remote_handler remote score;
    J.remote_crypto representative level local remote (C.record input (C.evaluate p input) remote.crypto)

let write_exponent_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (x e:nat) (local remote:B.state)
  (test:E.result (unit & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background representative level)
          (remote_step p representative level bit) (B.WriteExponent x e) (local,remote))
         (fun outcome -> test (Projection.result (J.join representative level) outcome)) ==
       D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
         (B.WriteExponent x e) (J.join representative level (local,remote))) test)
  = let q = B.WriteExponent x e in
    let remote_handler = remote_step p representative level bit in
    let score = fun outcome -> test (Projection.result (J.join representative level) outcome) in
    D.expect_map (E.run (R.backend p background representative level q local) remote_handler remote)
      Context.merge score;
    Context.sample_sound (Pruning.step p (R.local_policy background) q local) remote_handler remote score;
    J.local_exponents representative level local remote
      (fun other -> if other = x then Some e else local.exponents other);
    F.abstract_ext
      (fun other -> if other = x then Some e else (J.join representative level (local,remote)).exponents other)
      (fun other -> if other = x then Some e else local.exponents other);
    let updated = {local with exponents=(fun other -> if other = x then Some e else local.exponents other)} in
    B.write_exponent_step p (R.local_policy background) x e local;
    B.write_exponent_step p (R.hybrid_policy background representative level bit) x e
      (J.join representative level (local,remote));
    assert (Pruning.step p (R.local_policy background) q local == D.Return (E.Normal ((),updated)));
    assert (Pruning.step p (R.hybrid_policy background representative level bit) q
      (J.join representative level (local,remote)) ==
      D.Return (E.Normal ((),J.join representative level (updated,remote))));
    assert (R.backend p background representative level q local ==
      O.sample (Pruning.step p (R.local_policy background) q local))

let local_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (q:B.request) (local remote:B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires (match q with
        | B.Eval input -> C.kind_of input <> C.Hash
        | B.ReadExponent _ -> True
        | _ -> False))
      (ensures
        D.expect (Context.interpret (R.backend p background representative level)
            (remote_step p representative level bit) q (local,remote))
           (fun x -> test (Projection.result (J.join representative level) x)) ==
         D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
           q (J.join representative level (local,remote))) test)
  = let remote_handler = remote_step p representative level bit in
    let score = fun x -> test (Projection.result (J.join representative level) x) in
    D.expect_map (E.run (R.backend p background representative level q local) remote_handler remote)
      Context.merge score;
    Context.sample_sound (Pruning.step p (R.local_policy background) q local) remote_handler remote score;
    match q with
    | B.Eval input -> (match input with | C.HashInput _ _ | C.ExtractInput _ _ _ | C.ExpandInput _ _ _ _ -> ())
    | _ -> ()

let primitive_unique (p:C.primitives) (representative:PG.expand_name) (level:nat) (bit:bool)
  (n:name) (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (remote:B.state)
  : Lemma
      (requires PG.xp_names representative n)
      (ensures remote_step p representative level bit (PG.Unique n h honest key) remote ==
        B.step p (PG.xp_policy representative level bit) (B.Unique n h honest key) remote)
  = E.run_invoke (B.Unique n h honest key)
      (Pruning.step p (PG.xp_policy representative level bit)) remote

let unique_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool)
  (n:name) (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background representative level)
          (remote_step p representative level bit) (B.Unique n h honest key) (local,remote))
         (fun x -> test (Projection.result (J.join representative level) x)) ==
       D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
         (B.Unique n h honest key) (J.join representative level (local,remote))) test)
  = let q = B.Unique n h honest key in
    let remote_handler = remote_step p representative level bit in
    let score = fun x -> test (Projection.result (J.join representative level) x) in
    D.expect_map (E.run (R.backend p background representative level q local) remote_handler remote)
      Context.merge score;
    J.log_lookup representative level local remote n;
    if PG.xp_names representative n then (
      primitive_unique p representative level bit n h honest key remote;
      Context.forward_sound (PG.Unique n h honest key) local remote_handler remote score;
      let policy = PG.xp_policy representative level bit in
      match Log.unq (policy.pattern n) (policy.mapping n) h honest key (remote.stores n).log with
      | Log.Rejected | Log.Won -> ()
      | Log.Logged _ log -> J.remote_log representative level local remote n log
    ) else (
      Context.sample_sound (B.step p (R.local_policy background) q local) remote_handler remote score;
      match Log.unq (background.pattern n) (background.mapping n) h honest key (local.stores n).log with
      | Log.Rejected | Log.Won -> ()
      | Log.Logged _ log -> J.local_log representative level local remote n log
    )
