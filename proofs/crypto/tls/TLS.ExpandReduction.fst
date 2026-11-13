module TLS.ExpandReduction

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Dep = TLS.Dependencies
module B = TLS.Components
module K = TLS.Store
module KC = TLS.KeyCode
module Log = TLS.Log
module C = TLS.Crypto
module Pruning = TLS.CryptoPruning
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module Access = TLS.PrimitiveAccess
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let local_policy (background:B.policy) : B.policy =
  {background with reject_collision=(fun _ -> false)}

let hybrid_policy (background:B.policy) (representative:PG.expand_name) (level:nat) (bit:bool) : B.policy =
  let challenge = PG.xp_policy representative level bit in
  {ideal=(fun n l ->
      if n = fst (Dep.parents representative) && l = level then true
      else if PG.child representative n && l = PG.destination_level representative level then bit
      else background.ideal n l);
   pattern=(fun n -> if PG.xp_names representative n then challenge.pattern n else background.pattern n);
   mapping=(fun n -> if PG.xp_names representative n then challenge.mapping n else background.mapping n);
   reject_collision=(fun kind -> kind = C.Hash)}

let key_implementation (p:C.primitives) (background:B.policy) (representative:PG.expand_name)
  (n:name) (q:KC.request n) (local:B.state)
  : O.code PG.xp_request PG.xp_response (E.result (KC.response q & B.state)) =
  match q as q' returns O.code PG.xp_request PG.xp_response (E.result (KC.response q' & B.state)) with
  | KC.Read h -> O.Ret (E.Normal ((local.stores n).keys h,local))
  | KC.Write h key ->
    O.Ret (E.Normal ((),B.replace local n
      {(local.stores n) with keys=(fun other -> if other = h then Some key else (local.stores n).keys other)}))
  | KC.Query h ->
    if PG.xp_names representative n
    then Context.forward (PG.Query n h) local
    else O.Ret (E.Normal (Log.query h (local.stores n).log,local))
  | KC.Unique h honest key ->
    if PG.xp_names representative n
    then Context.forward (PG.Unique n h honest key) local
    else O.sample (B.step p (local_policy background) (B.Unique n h honest key) local)

let backend (p:C.primitives) (background:B.policy) (representative:PG.expand_name)
  (level:nat) (q:B.request) (local:B.state)
  : O.code PG.xp_request PG.xp_response (E.result (B.response q & B.state)) =
  match q as q' returns O.code PG.xp_request PG.xp_response (E.result (B.response q' & B.state)) with
  | B.Get n h ->
    if n = fst (Dep.parents representative) && H.level h = level then O.Fail
    else if PG.child representative n && H.level h = PG.destination_level representative level then
      if H.name_of h <> n then O.Fail
      else Context.forward (PG.ReadChild h) local
    else O.sample (B.step p (local_policy background) q local)
  | B.Set n at_level h honest key ->
    if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then O.Fail
    else if n = fst (Dep.parents representative) && H.level h = level then
      Context.forward (PG.RegisterParent h honest key) local
    else if PG.child representative n && H.level h = PG.destination_level representative level then O.Fail
    else Context.reduce (KC.set (background.ideal n (H.level h)) at_level h honest key)
      (key_implementation p background representative n) local
  | B.QueryLog n h ->
    if PG.xp_names representative n
    then Context.forward (PG.Query n h) local
    else O.sample (B.step p (local_policy background) q local)
  | B.Unique n h honest key ->
    if PG.xp_names representative n
    then Context.forward (PG.Unique n h honest key) local
    else O.sample (B.step p (local_policy background) q local)
  | B.Eval (C.HashInput a args) ->
    Context.forward (PG.Hash a args) local
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ ->
    O.sample (Pruning.step p (local_policy background) q local)

let implementation (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (local:B.state)
  : O.code PG.xp_request PG.xp_response (E.result (Core.response q & B.state)) =
  match q as q' returns O.code PG.xp_request PG.xp_response (E.result (Core.response q' & B.state)) with
  | Core.Expand n parent resuming args ->
    if PG.child representative n && H.level parent = level then
      if PG.destination_level representative level > max_level then O.Fail
      else Context.forward (PG.ExpandChild n parent resuming args) local
    else Context.reduce (Core.implementation dh randomize_dh max_level q)
      (backend p background representative level) local
  | _ -> Context.reduce (Core.implementation dh randomize_dh max_level q)
      (backend p background representative level) local

let adversary (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.xp_request PG.xp_response bool =
  O.bind (Context.reduce (O.link a (Check.front parse))
    (implementation p background representative level dh randomize_dh max_level) B.initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

let parent_read_blocked (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (h:H.handle) (local:B.state)
  : Lemma
      (requires H.level h == level)
      (ensures backend p background representative level
        (B.Get (fst (Dep.parents representative)) h) local == O.Fail)
  = ()

let child_write_blocked (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat)
  (n:PG.expand_name) (h:H.handle) (honest:bool) (key:K.tagged) (local:B.state)
  : Lemma
      (requires PG.child representative n /\ H.level h == PG.destination_level representative level)
      (ensures backend p background representative level (B.Set n None h honest key) local == O.Fail)
  = match representative with
    | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ()
