module TLS.SODHReduction

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module K = TLS.Store
module C = TLS.Crypto
module Pruning = TLS.CryptoPruning
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module J = TLS.SODHState
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let local_policy (background:B.policy) : B.policy =
  {background with reject_collision=(fun _ -> false)}

let hybrid_policy (background:B.policy) : B.policy = {
  ideal=(fun n l -> if J.shared n then PG.sodh_policy.ideal n l else background.ideal n l);
  pattern=(fun n -> if J.shared n then PG.sodh_policy.pattern n else background.pattern n);
  mapping=(fun n -> if J.shared n then PG.sodh_policy.mapping n else background.mapping n);
  reject_collision=(fun _ -> false)
}

let backend (p:C.primitives) (background:B.policy) (max_level:nat) (q:B.request) (local:B.state)
  : O.code PG.sodh_request PG.sodh_response (E.result (B.response q & B.state)) =
  match q as q' returns O.code PG.sodh_request PG.sodh_response (E.result (B.response q' & B.state)) with
  | B.Get n h ->
    if n = HS then
      if H.level h <= max_level then Context.forward (PG.ReadHS h) local else O.Fail
    else if J.shared n then O.Fail
    else O.sample (Pruning.step p (local_policy background) q local)
  | B.Set n at_level h honest key ->
    if n = ESALT then
      if H.name_of h <> n || not (K.acceptable h key) || H.level h > max_level ||
         (match at_level with | None -> false | Some l -> H.level h <> l)
      then O.Fail
      else Context.forward (PG.RegisterSalt h honest key) local
    else if J.shared n then O.Fail
    else O.sample (Pruning.step p (local_policy background) q local)
  | B.QueryLog n _ | B.Unique n _ _ _ ->
    if J.shared n then O.Fail else O.sample (Pruning.step p (local_policy background) q local)
  | B.Eval _ -> O.sample (Pruning.step p (local_policy background) q local)
  | B.ReadExponent _ | B.WriteExponent _ _ -> O.Fail

let implementation (p:C.primitives) (background:B.policy) (dh:Core.dh) (max_level:nat)
  (q:Core.request) (local:B.state)
  : O.code PG.sodh_request PG.sodh_response (E.result (Core.response q & B.state)) =
  match q as q' returns O.code PG.sodh_request PG.sodh_response (E.result (Core.response q' & B.state)) with
  | Core.Generate group -> Context.forward (PG.GenerateDH group) local
  | Core.Combine x y -> Context.forward (PG.CombineDH x y) local
  | Core.Extract n left right ->
    if n = HS then Context.forward (PG.ExtractHS left right) local
    else Context.reduce (Core.implementation dh false max_level q) (backend p background max_level) local
  | _ -> Context.reduce (Core.implementation dh false max_level q) (backend p background max_level) local

let adversary (p:C.primitives) (background:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.sodh_request PG.sodh_response bool =
  O.bind (Context.reduce (O.link a (Check.front parse)) (implementation p background dh max_level) B.initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))
