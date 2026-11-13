module TLS.OutputSimulator

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Dep = TLS.Dependencies
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module EP = TLS.EndpointPolicies
module Ideal = TLS.OutputFunctionality
module O = SSProve.Oracle
module E = SSProve.Stopped
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type state = Map.table & B.state
let initial : state = Map.initial,B.initial

let source (q:Core.request) : option H.output_handle =
  match q with
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with
     | None -> None
     | Some label ->
       let h = H.Expand n label parent args in
       if H.valid h && Dep.is_output n then Some h else None)
  | _ -> None

let issue_output (original:H.output_handle) (target:H.handle) (honest:bool) (key:K.tagged) (local:B.state)
  : O.code Ideal.simulator_request Ideal.simulator_response (E.result (H.handle & B.state)) =
  O.Call (if honest then Ideal.Sample original else Ideal.Supply original key.K.value)
    (fun _ -> O.Ret (E.Normal (target,local)))

let backend (p:C.primitives) (limit:nat) (original:Core.request) (q:B.request) (local:B.state)
  : O.code Ideal.simulator_request Ideal.simulator_response (E.result (B.response q & B.state)) =
  match q as q' returns
    O.code Ideal.simulator_request Ideal.simulator_response (E.result (B.response q' & B.state)) with
  | B.Set n at_level h honest key ->
    if not (Dep.is_output n) then O.sample (B.step p (EP.endpoint limit) q local)
    else if H.name_of h <> n || not (K.acceptable h key) ||
      (match at_level with | None -> false | Some level -> H.level h <> level)
    then O.Fail
    else
      (match source original with
       | None -> O.Fail
       | Some original_h ->
         if H.name_of original_h <> n || H.algorithm original_h <> key.K.algorithm then O.Fail
         else issue_output original_h h honest key local)
  | B.Get n _ | B.QueryLog n _ | B.Unique n _ _ _ ->
    if Dep.is_output n then O.Fail else O.sample (B.step p (EP.endpoint limit) q local)
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ ->
    O.sample (B.step p (EP.endpoint limit) q local)

let canonical (p:C.primitives) (dh:Core.dh) (limit:nat)
  (original canonical:Core.request) (local:B.state)
  : O.code Ideal.simulator_request Ideal.simulator_response (E.result (Core.response canonical & B.state)) =
  Context.reduce (Core.implementation dh true limit canonical) (backend p limit original) local

let mapped (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request) (current:state)
  : O.code Ideal.simulator_request Ideal.simulator_response (E.result (Core.response q & state)) =
  let m,local = current in
  match q as q' returns
    O.code Ideal.simulator_request Ideal.simulator_response (E.result (Core.response q' & (Map.table & B.state))) with
  | Core.GetOutput h ->
    if H.name_of h <> BINDER then O.Fail
    else (match m h with | None -> O.Fail | Some _ -> Context.forward (Ideal.Binder h) current)
  | _ ->
    O.bind (Context.reduce (Map.implementation original_limit q m) (canonical p dh limit q) local)
      (fun result -> O.Ret (Context.merge result))

let simulate (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  : Ideal.simulator state =
  fun q state -> Context.reduce (Check.front parse q) (mapped p dh original_limit limit) state

let observe (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) =
  Ideal.observe (simulate p dh original_limit limit parse) initial adversary on_win
