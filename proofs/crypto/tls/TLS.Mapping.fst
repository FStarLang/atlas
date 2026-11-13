module TLS.Mapping

open TLS.Types
module H = TLS.Handles
module Core = TLS.Core
module Check = TLS.Check
module C = TLS.Crypto
module B = TLS.Components
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Log = TLS.Log

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let canonical_policy : B.policy = {
  Core.real_policy with
  mapping=(fun n -> if n = PSK then Log.Once else if n = DH then Log.Unlimited else Log.NoMap)
}

type table = h:H.handle -> option (target:H.handle{H.name_of target == H.name_of h})

let initial : table = fun h ->
  match h with
  | H.NoPSK _ | H.NoDH _ | H.ZeroSalt | H.ZeroIKM _ -> Some h
  | _ -> None

let put (m:table) (h:H.handle) (target:H.handle{H.name_of target == H.name_of h}) : table =
  fun other -> if other = h then Some target else m other

let remember (m:table) (original canonical:H.handle)
  : O.code Core.request Core.response (E.result (H.handle & table)) =
  if H.name_of original = H.name_of canonical
  then O.Ret (E.Normal (original,put m original canonical))
  else O.Fail

let implementation (max_level:nat) (q:Core.request) (m:table)
  : O.code Core.request Core.response (E.result (Core.response q & table)) =
  match q as q' returns O.code Core.request Core.response (E.result (Core.response q' & table)) with
  | Core.Register id a honest key ->
    let original = H.ApplicationPSK id a in
    O.Call q (fun canonical -> remember m original canonical)
  | Core.Generate _ -> O.Call q (fun share -> O.Ret (E.Normal (share,m)))
  | Core.Combine x y ->
    let original = H.dh_handle x y in
    O.Call q (fun canonical ->
      match m original with
      | None -> remember m original canonical
      | Some _ -> O.Ret (E.Normal (original,m)))
  | Core.Extract n left right ->
    let original = H.Extract n left right in
    if not (H.valid original) || H.level original > max_level then O.Fail
    else
      (match m left,m right with
      | Some left',Some right' ->
        O.Call (Core.Extract n left' right') (fun canonical -> remember m original canonical)
      | _ -> O.Fail)
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with
     | None -> O.Fail
     | Some label ->
       let original = H.Expand n label parent args in
       if not (H.valid original) || H.level original > max_level then O.Fail
       else
         match m parent with
         | None -> O.Fail
         | Some parent' ->
           O.Call (Core.Expand n parent' resuming args) (fun canonical -> remember m original canonical))
  | Core.GetOutput h ->
    match m h with
    | None -> O.Fail
    | Some canonical ->
      O.Call (Core.GetOutput canonical) (fun value -> O.Ret (E.Normal (value,m)))

let adversary (parse:Check.transcript) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code Core.request Core.response bool =
  O.bind (Context.reduce (O.link a (Check.front parse)) (implementation max_level) initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

// Original and canonical levels are distinct; a bound on one is not silently
// used as a bound on the other.
let observe (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (policy:B.policy)
  (randomize_dh:bool) (max_original_level max_canonical_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool) : D.dist bool =
  E.observe (adversary parse max_original_level a on_win)
    (fun q state -> E.run (Core.implementation dh randomize_dh max_canonical_level q)
      (B.step p policy) state)
    (D.Return B.initial) on_win

let core_probability (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (policy:B.policy)
  (randomize_dh:bool) (max_original_level max_canonical_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (observe p parse dh policy randomize_dh max_original_level max_canonical_level a on_win)
         (fun b -> b) ==
       D.probability (Core.observe p dh policy randomize_dh max_canonical_level
         (adversary parse max_original_level a on_win) on_win) (fun b -> b))
  = E.observe_link (adversary parse max_original_level a on_win)
      (Core.implementation dh randomize_dh max_canonical_level) (B.step p policy)
      B.initial on_win (D.indicator (fun b -> b))

let lookup_put (m:table) (h:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  : Lemma ((put m h target) h == Some target)
  = ()

let lookup_frame (m:table) (h:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  (other:H.handle)
  : Lemma (requires h <> other) (ensures (put m h target) other == m other)
  = ()

let remember_returns_original (m:table) (original canonical:H.handle)
  : Lemma
      (requires H.name_of original == H.name_of canonical)
      (ensures remember m original canonical ==
        O.Ret (E.Normal (original,put m original canonical)))
  = ()
