module TLS.KeyState

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module KC = TLS.KeyCode
module B = TLS.Components
module Log = TLS.Log
module C = TLS.Crypto
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lift (#a:Type0) (state:B.state) (n:name) (outcome:E.result (a & K.state n))
  : E.result (a & B.state) =
  Projection.result (B.replace state n) outcome

let step (n:name) (pattern:Log.pattern) (mapping:Log.mapping) (q:KC.request n) (state:B.state)
  : D.dist (E.result (KC.response q & B.state)) =
  D.map (lift state n) (KC.step pattern mapping q (state.stores n))

let read_step (n:name) (pattern:Log.pattern) (mapping:Log.mapping) (h:H.handle) (state:B.state)
  : Lemma
      (requires state.stores == (fun (other:name) -> state.stores other))
      (ensures step n pattern mapping (KC.Read h) state ==
        D.Return (E.Normal ((state.stores n).keys h,state)))
  = B.replace_self state n;
    assert (step n pattern mapping (KC.Read h) state ==
      D.Return (E.Normal ((state.stores n).keys h,B.replace state n (state.stores n))))
      by (FStar.Tactics.trefl ())

let query_step (n:name) (pattern:Log.pattern) (mapping:Log.mapping) (h:H.handle) (state:B.state)
  : Lemma
      (requires state.stores == (fun (other:name) -> state.stores other))
      (ensures step n pattern mapping (KC.Query h) state ==
        D.Return (E.Normal (Log.query h (state.stores n).log,state)))
  = B.replace_self state n;
    assert (step n pattern mapping (KC.Query h) state ==
      D.Return (E.Normal (Log.query h (state.stores n).log,B.replace state n (state.stores n))))
      by (FStar.Tactics.trefl ())

let write_step (n:name) (pattern:Log.pattern) (mapping:Log.mapping)
  (h:H.handle) (key:K.stored) (state:B.state)
  : Lemma
      (step n pattern mapping (KC.Write h key) state ==
       D.Return (E.Normal ((),B.replace state n
         {(state.stores n) with keys=(fun other -> if other = h then Some key else (state.stores n).keys other)})))
  = assert (step n pattern mapping (KC.Write h key) state ==
       D.Return (E.Normal ((),B.replace state n
         {(state.stores n) with keys=(fun other -> if other = h then Some key else (state.stores n).keys other)})))
      by (FStar.Tactics.trefl ())

let unique_step (p:C.primitives) (policy:B.policy)
  (n:name) (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (state:B.state)
  : Lemma
      (step n (policy.pattern n) (policy.mapping n) (KC.Unique h honest key) state ==
       B.step p policy (B.Unique n h honest key) state)
  = match Log.unq (policy.pattern n) (policy.mapping n) h honest key (state.stores n).log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let call_law (n:name) (pattern:Log.pattern) (mapping:Log.mapping)
  (root:B.state) (q:KC.request n) (state:K.state n)
  (test:E.result (KC.response q & B.state) -> Tot real)
  : Lemma
      (D.expect (KC.step pattern mapping q state)
         (fun outcome -> test (Projection.result (B.replace root n) outcome)) ==
       D.expect (step n pattern mapping q (B.replace root n state)) test)
  = D.expect_map (KC.step pattern mapping q state) (lift (B.replace root n state) n) test;
    let at (outcome:E.result (KC.response q & K.state n))
      : Lemma
          (test (Projection.result (B.replace root n) outcome) ==
           test (lift (B.replace root n state) n outcome))
      = match outcome with
        | E.Win -> ()
        | E.Normal (_,next) -> B.replace_twice root n state next in
    FStar.Classical.forall_intro at;
    D.expect_ext (KC.step pattern mapping q state)
      (fun outcome -> test (Projection.result (B.replace root n) outcome))
      (fun outcome -> test (lift (B.replace root n state) n outcome))

let set_sound (p:C.primitives) (policy:B.policy)
  (n:name) (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (state:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires state.stores == (fun (other:name) -> state.stores other))
      (ensures
        D.expect (E.run (KC.set (policy.ideal n (H.level h)) level h honest key)
          (step n (policy.pattern n) (policy.mapping n)) state) test ==
        D.expect (B.step p policy (B.Set n level h honest key) state) test)
  = let ideal = policy.ideal n (H.level h) in
    let pattern = policy.pattern n in
    let mapping = policy.mapping n in
    let program = KC.set #n ideal level h honest key in
    assert (B.step p policy (B.Set n level h honest key) state ==
      D.map (B.lift_store state n)
        (K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
          level h honest key (state.stores n)))
      by (FStar.Tactics.trefl ());
    B.replace_self state n;
    Projection.run program (step n pattern mapping) (KC.step pattern mapping)
      (B.replace state n) (call_law n pattern mapping state) (state.stores n) test;
    KC.set_sound ideal pattern mapping level h honest key (state.stores n)
      (fun outcome -> test (Projection.result (B.replace state n) outcome));
    D.expect_map (K.set ideal pattern mapping level h honest key (state.stores n))
      (B.lift_store state n) test;
    D.expect_ext (K.set ideal pattern mapping level h honest key (state.stores n))
      (fun outcome -> test (Projection.result (B.replace state n) outcome))
      (fun outcome -> test (B.lift_store state n outcome))
