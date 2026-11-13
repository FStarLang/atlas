module TLS.LogContext

open FStar.Real
open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module KC = TLS.KeyCode
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type request (n:name) =
  | Query : H.handle -> request n
  | Unique : Log.named_handle n -> bool -> secret -> request n

unfold let response (#n:name) (q:request n) : Type0 =
  match q with | Query _ -> option H.handle | Unique _ _ _ -> H.handle

let step (#n:name) (p:Log.pattern) (m:Log.mapping) (q:request n) (log:Log.log n)
  : D.dist (E.result (response q & Log.log n)) =
  match q as q' returns D.dist (E.result (response q' & Log.log n)) with
  | Query h -> D.Return (E.Normal (Log.query h log,log))
  | Unique h honest key ->
    (match Log.unq p m h honest key log with
     | Log.Rejected -> D.Abort
     | Log.Won -> D.Return E.Win
     | Log.Logged target next -> D.Return (E.Normal (target,next)))

type keys = H.raw -> option K.stored

let implementation (#n:name) (q:KC.request n) (local:keys)
  : O.code (request n) response (E.result (KC.response q & keys)) =
  match q as q' returns O.code (request n) response (E.result (KC.response q' & keys)) with
  | KC.Read h -> O.Ret (E.Normal (local h,local))
  | KC.Write h key ->
    O.Ret (E.Normal ((),(fun other -> if other = h then Some key else local other)))
  | KC.Query h -> O.Call (Query h) (fun target -> O.Ret (E.Normal (target,local)))
  | KC.Unique h honest key ->
    O.Call (Unique h honest key) (fun target -> O.Ret (E.Normal (target,local)))

let join (#n:name) (state:keys & Log.log n) : K.state n =
  {K.keys=fst state; K.log=snd state}

let call_law (#n:name) (p:Log.pattern) (m:Log.mapping)
  (q:KC.request n) (state:keys & Log.log n)
  (test:E.result (KC.response q & K.state n) -> Tot real)
  : Lemma
      (D.expect (Context.interpret implementation (step p m) q state)
         (fun x -> test (Projection.result join x)) ==
       D.expect (KC.step p m q (join state)) test)
  = match q with
    | KC.Read _ | KC.Query _ -> ()
    | KC.Write h key ->
      assert (D.expect (Context.interpret implementation (step p m) (KC.Write h key) state)
          (fun x -> test (Projection.result join x)) ==
        D.expect (KC.step p m (KC.Write h key) (join state)) test)
        by (FStar.Tactics.trefl ())
    | KC.Unique h honest key ->
      match Log.unq p m h honest key (snd state) with
      | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let sound (#n:name) (#a:Type0) (p:Log.pattern) (m:Log.mapping)
  (program:O.code (KC.request n) KC.response a) (state:K.state n)
  (test:E.result (a & K.state n) -> Tot real)
  : Lemma
      (D.expect (E.run (Context.reduce program implementation state.keys) (step p m) state.log)
         (fun x -> test (Projection.result join (Context.merge x))) ==
       D.expect (E.run program (KC.step p m) state) test)
  = Context.sound program implementation (step p m) state.keys state.log
      (fun x -> test (Projection.result join x));
    Projection.run program (KC.step p m) (Context.interpret implementation (step p m))
      join (call_law p m) (state.keys,state.log) test;
    assert (join (state.keys,state.log) == state)

let set_sound (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (state:K.state n)
  (test:E.result (H.handle & K.state n) -> Tot real)
  : Lemma
      (D.expect
         (E.run (Context.reduce (KC.set ideal level h honest key) implementation state.keys)
           (step p m) state.log)
         (fun x -> test (Projection.result join (Context.merge x))) ==
       D.expect (K.set ideal p m level h honest key state) test)
  = sound p m (KC.set ideal level h honest key) state test;
    KC.set_sound ideal p m level h honest key state test
