module TLS.ExpandKeySimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module KC = TLS.KeyCode
module KS = TLS.KeyState
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExpandReduction
module J = TLS.ExpandState
module S = TLS.ExpandSimulation
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let accessible (representative:PG.expand_name) (level:nat) (n:name) (h:H.handle) : bool =
  not (J.remote_slot representative level n h)

let call_equal (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (q:KC.request n) (local remote:B.state)
  (test:E.result (KC.response q & B.state) -> Tot real) : prop =
  let policy = R.hybrid_policy background representative level bit in
  D.expect (Context.interpret (R.key_implementation p background representative n)
      (S.remote_step p representative level bit) q (local,remote))
    (fun x -> test (Projection.result (J.join representative level) x)) ==
  D.expect (KS.step n (policy.pattern n) (policy.mapping n) q
    (J.join representative level (local,remote))) test

let read_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (h:H.handle) (local remote:B.state)
  (test:E.result (option K.stored & B.state) -> Tot real)
  : Lemma
      (requires accessible representative level n h)
      (ensures call_equal p background representative level bit n (KC.Read h) local remote test)
  = let policy = R.hybrid_policy background representative level bit in
    J.stores_eta representative level local remote;
    J.key_lookup representative level local remote n h;
    KS.read_step n (policy.pattern n) (policy.mapping n) h (J.join representative level (local,remote))

let write_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (h:H.handle) (key:K.stored) (local remote:B.state)
  (test:E.result (unit & B.state) -> Tot real)
  : Lemma
      (requires accessible representative level n h)
      (ensures call_equal p background representative level bit n (KC.Write h key) local remote test)
  = let policy = R.hybrid_policy background representative level bit in
    J.local_write representative level local remote n h key;
    assert (R.key_implementation p background representative n (KC.Write h key) local ==
      O.Ret (E.Normal ((),B.replace local n
        {(local.stores n) with keys=(fun other -> if other = h then Some key else (local.stores n).keys other)})))
      by (FStar.Tactics.trefl ());
    KS.write_step n (policy.pattern n) (policy.mapping n) h key (J.join representative level (local,remote))

let query_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (h:H.handle) (local remote:B.state)
  (test:E.result (option H.handle & B.state) -> Tot real)
  : Lemma (call_equal p background representative level bit n (KC.Query h) local remote test)
  = let policy = R.hybrid_policy background representative level bit in
    J.stores_eta representative level local remote;
    KS.query_step n (policy.pattern n) (policy.mapping n) h (J.join representative level (local,remote));
    assert (R.key_implementation p background representative n (KC.Query h) local ==
      R.backend p background representative level (B.QueryLog n h) local)
      by (FStar.Tactics.trefl ());
    S.query_law p background representative level bit n h local remote test

let unique_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma (call_equal p background representative level bit n (KC.Unique h honest key) local remote test)
  = let policy = R.hybrid_policy background representative level bit in
    KS.unique_step p policy n h honest key (J.join representative level (local,remote));
    assert (R.key_implementation p background representative n (KC.Unique h honest key) local ==
      R.backend p background representative level (B.Unique n h honest key) local)
      by (FStar.Tactics.trefl ());
    S.unique_law p background representative level bit n h honest key local remote test

let call_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (q:KC.request n) (state:B.state & B.state)
  (test:E.result (KC.response q & B.state) -> Tot real)
  : Lemma
      (requires KC.allowed (accessible representative level n) q)
      (ensures call_equal p background representative level bit n q (fst state) (snd state) test)
  = match q with
    | KC.Read h -> read_law p background representative level bit n h (fst state) (snd state) test
    | KC.Write h key -> write_law p background representative level bit n h key (fst state) (snd state) test
    | KC.Query h -> query_law p background representative level bit n h (fst state) (snd state) test
    | KC.Unique h honest key -> unique_law p background representative level bit n h honest key (fst state) (snd state) test

let set_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires accessible representative level n h)
      (ensures
        D.expect (Context.interpret (R.backend p background representative level)
            (S.remote_step p representative level bit) (B.Set n at_level h honest key) (local,remote))
          (fun x -> test (Projection.result (J.join representative level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
          (B.Set n at_level h honest key) (J.join representative level (local,remote))) test)
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      let policy = R.hybrid_policy background representative level bit in
      let program = KC.set #n (background.ideal n (H.level h)) at_level h honest key in
      let implementation = R.key_implementation p background representative n in
      let handler = S.remote_step p representative level bit in
      let score = fun x -> test (Projection.result (J.join representative level) x) in
      assert (policy.ideal n (H.level h) == background.ideal n (H.level h));
      assert (not (J.remote_slot representative level n h));
      assert (R.backend p background representative level (B.Set n at_level h honest key) local ==
        Context.reduce (KC.set #n (background.ideal n (H.level h)) at_level h honest key)
          (R.key_implementation p background representative n) local)
        by (FStar.Tactics.norm [delta_only [`%R.backend]; iota; zeta]; FStar.Tactics.smt ());
      KC.set_access #n (accessible representative level n)
        (background.ideal n (H.level h)) at_level h honest key;
      D.expect_map (E.run (R.backend p background representative level
        (B.Set n at_level h honest key) local) handler remote) Context.merge score;
      Context.sound program implementation handler local remote score;
      Access.run_projection program (KC.allowed (accessible representative level n))
        (KS.step n (policy.pattern n) (policy.mapping n)) (Context.interpret implementation handler)
        (J.join representative level)
        (fun q state test -> call_law p background representative level bit n q state test)
        (local,remote) test;
      J.stores_eta representative level local remote;
      KS.set_sound p policy n at_level h honest key (J.join representative level (local,remote)) test
    )
