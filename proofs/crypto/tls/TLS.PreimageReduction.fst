module TLS.PreimageReduction

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module K = TLS.Store
module C = TLS.Crypto
module Pruning = TLS.CryptoPruning
module Core = TLS.Core
module Check = TLS.Check
module PG = TLS.PrimitiveGames
module J = TLS.PreimageState
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let local_policy (background:B.policy) : B.policy =
  {background with reject_collision=(fun _ -> false)}

let hybrid_policy (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool) : B.policy =
  let challenge = PG.pi_policy family strong in
  {ideal=(fun n l -> if J.shared family n && l <= max_level then challenge.ideal n l else background.ideal n l);
   pattern=(fun n -> if J.shared family n then challenge.pattern n else background.pattern n);
   mapping=(fun n -> if J.shared family n then challenge.mapping n else background.mapping n);
   reject_collision=(fun kind -> kind = C.Hash)}

let backend (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat)
  (q:B.request) (local:B.state)
  : O.code PG.xp_request PG.xp_response (E.result (B.response q & B.state)) =
  match q as q' returns O.code PG.xp_request PG.xp_response (E.result (B.response q' & B.state)) with
  | B.Get n h ->
    if J.owned family max_level n h then
      if J.readable family n && H.name_of h = n then Context.forward (PG.ReadChild h) local else O.Fail
    else O.sample (Pruning.step p (local_policy background) q local)
  | B.Set n at_level h honest key ->
    if J.shared family n then
      if not (PG.pi_root family n) || H.name_of h <> n || not (K.acceptable h key) || H.level h > max_level ||
         (match at_level with | None -> false | Some l -> H.level h <> l)
      then O.Fail
      else Context.forward (PG.RegisterParent h honest key) local
    else O.sample (Pruning.step p (local_policy background) q local)
  | B.QueryLog n _ | B.Unique n _ _ _ ->
    if J.shared family n then O.Fail else O.sample (Pruning.step p (local_policy background) q local)
  | B.Eval (C.HashInput a args) -> Context.forward (PG.Hash a args) local
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ ->
    O.sample (Pruning.step p (local_policy background) q local)

let implementation (p:C.primitives) (background:B.policy) (family:PG.pi_family)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (local:B.state)
  : O.code PG.xp_request PG.xp_response (E.result (Core.response q & B.state)) =
  match q as q' returns O.code PG.xp_request PG.xp_response (E.result (Core.response q' & B.state)) with
  | Core.Expand n parent resuming args ->
    if PG.pi_child family n then Context.forward (PG.ExpandChild n parent resuming args) local
    else Context.reduce (Core.implementation dh randomize_dh max_level q) (backend p background family max_level) local
  | _ -> Context.reduce (Core.implementation dh randomize_dh max_level q) (backend p background family max_level) local

let adversary (p:C.primitives) (background:B.policy) (family:PG.pi_family) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.xp_request PG.xp_response bool =
  O.bind (Context.reduce (O.link a (Check.front parse))
    (implementation p background family dh randomize_dh max_level) B.initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))
