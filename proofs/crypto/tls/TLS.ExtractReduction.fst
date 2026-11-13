module TLS.ExtractReduction

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module K = TLS.Store
module KC = TLS.KeyCode
module Log = TLS.Log
module C = TLS.Crypto
module Pruning = TLS.CryptoPruning
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module J = TLS.ExtractState
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let local_policy (background:B.policy) : B.policy =
  {background with reject_collision=(fun _ -> false)}

let hybrid_policy (background:B.policy) (target:PG.extract_name) (level:nat) (bit:bool) : B.policy =
  let challenge = PG.xt_policy target level bit in
  {ideal=(fun n l ->
      if n = J.public_parent target || ((n = J.secret_parent target || n = target) && l = level)
      then challenge.ideal n l else background.ideal n l);
   pattern=(fun n -> if PG.xt_names target n then challenge.pattern n else background.pattern n);
   mapping=(fun n -> if PG.xt_names target n then challenge.mapping n else background.mapping n);
   reject_collision=(fun _ -> false)}

let key_implementation (p:C.primitives) (background:B.policy) (target:PG.extract_name)
  (n:name) (q:KC.request n) (local:B.state)
  : O.code PG.xt_request PG.xt_response (E.result (KC.response q & B.state)) =
  match q as q' returns O.code PG.xt_request PG.xt_response (E.result (KC.response q' & B.state)) with
  | KC.Read h -> O.Ret (E.Normal ((local.stores n).keys h,local))
  | KC.Write h key ->
    O.Ret (E.Normal ((),B.replace local n
      {(local.stores n) with keys=(fun other -> if other = h then Some key else (local.stores n).keys other)}))
  | KC.Query h ->
    if PG.xt_names target n
    then Context.forward (PG.QueryXT n h) local
    else O.Ret (E.Normal (Log.query h (local.stores n).log,local))
  | KC.Unique h honest key ->
    if PG.xt_names target n
    then Context.forward (PG.UniqueXT n h honest key) local
    else O.sample (B.step p (local_policy background) (B.Unique n h honest key) local)

let backend (p:C.primitives) (background:B.policy) (target:PG.extract_name)
  (level:nat) (q:B.request) (local:B.state)
  : O.code PG.xt_request PG.xt_response (E.result (B.response q & B.state)) =
  match q as q' returns O.code PG.xt_request PG.xt_response (E.result (B.response q' & B.state)) with
  | B.Get n h ->
    if n = J.secret_parent target && H.level h = level then O.Fail
    else if n = target && H.level h = level then Context.forward (PG.Read n level h) local
    else if n = J.public_parent target then Context.forward (PG.Read n (level+1) h) local
    else O.sample (B.step p (local_policy background) q local)
  | B.Set n at_level h honest key ->
    if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then O.Fail
    else if J.remote_slot target level n h then
      if n = J.secret_parent target || (target = HS && n = DH)
      then Context.forward (PG.RegisterInput n h honest key) local
      else O.Fail
    else Context.reduce (KC.set (background.ideal n (H.level h)) at_level h honest key)
      (key_implementation p background target n) local
  | B.QueryLog n h ->
    if PG.xt_names target n
    then Context.forward (PG.QueryXT n h) local
    else O.sample (B.step p (local_policy background) q local)
  | B.Unique n h honest key ->
    if PG.xt_names target n
    then Context.forward (PG.UniqueXT n h honest key) local
    else O.sample (B.step p (local_policy background) q local)
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ ->
    O.sample (Pruning.step p (local_policy background) q local)

let implementation (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (dh:Core.dh) (max_level:nat)
  (q:Core.request) (local:B.state)
  : O.code PG.xt_request PG.xt_response (E.result (Core.response q & B.state)) =
  match q as q' returns O.code PG.xt_request PG.xt_response (E.result (Core.response q' & B.state)) with
  | Core.Extract n left right ->
    if n = target && H.level (H.Extract n left right) = level then
      if level > max_level then O.Fail
      else Context.forward (PG.Extract left right) local
    else Context.reduce (Core.implementation dh true max_level q)
      (backend p background target level) local
  | _ -> Context.reduce (Core.implementation dh true max_level q)
      (backend p background target level) local

let adversary (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.xt_request PG.xt_response bool =
  O.bind (Context.reduce (O.link a (Check.front parse))
    (implementation p background target level dh max_level) B.initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

let parent_read_blocked (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (h:H.handle) (local:B.state)
  : Lemma
      (requires H.level h == level)
      (ensures backend p background target level (B.Get (J.secret_parent target) h) local == O.Fail)
  = ()

let target_write_blocked (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (h:H.handle) (honest:bool) (key:K.tagged) (local:B.state)
  : Lemma
      (requires H.level h == level)
      (ensures backend p background target level (B.Set target None h honest key) local == O.Fail)
  = match target with | ES | HS | AS -> ()
