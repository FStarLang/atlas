module TLS.OutputFunctionality

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Dep = TLS.Dependencies
module Log = TLS.Log
module Core = TLS.Core
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type request =
  | Fresh : H.output_handle -> request
  | Chosen : H.output_handle -> secret -> request
  | Read : H.output_handle -> request

unfold let response (q:request) : Type0 =
  match q with | Read _ -> K.tagged & bool | _ -> unit

type state = n:Dep.output_name -> K.state n

let initial : state = fun n -> K.empty n

let put (s:state) (n:Dep.output_name) (next:K.state n) : state =
  fun other -> if other = n then next else s other

let finish (s:state) (n:Dep.output_name) (result:E.result (H.handle & K.state n))
  : E.result (unit & state) =
  match result with
  | E.Win -> E.Win
  | E.Normal (_,next) -> E.Normal ((),put s n next)

let issue (h:H.output_handle) (honest:bool) (value:secret) (s:state)
  : D.dist (E.result (unit & state)) =
  D.map (finish s (H.name_of h))
    (K.set true Log.F Log.NoMap (Some (H.level h)) h honest
      {K.algorithm=H.algorithm h; K.value=value} (s (H.name_of h)))

let step (q:request) (s:state) : D.dist (E.result (response q & state)) =
  match q as q' returns D.dist (E.result (response q' & state)) with
  | Fresh h ->
    (match H.algorithm h with
     | None -> D.Abort
     | Some a -> issue h true (zeros (width a)) s)
  | Chosen h value -> issue h false value s
  | Read h -> D.map (fun value -> E.Normal (value,s)) (K.get h (s (H.name_of h)))

// The simulator can read binders, but not other output keys.
type simulator_request =
  | Sample : H.output_handle -> simulator_request
  | Supply : H.output_handle -> secret -> simulator_request
  | Binder : h:H.output_handle{H.name_of h == BINDER} -> simulator_request

unfold let simulator_response (q:simulator_request) : Type0 =
  match q with | Binder _ -> K.tagged & bool | _ -> unit

let simulator_interface (q:simulator_request) : O.code request response (simulator_response q) =
  match q as q' returns O.code request response (simulator_response q') with
  | Sample h -> O.invoke (Fresh h)
  | Supply h value -> O.invoke (Chosen h value)
  | Binder h -> O.invoke (Read h)

let simulator_step (q:simulator_request) (s:state) : D.dist (E.result (simulator_response q & state)) =
  match q as q' returns D.dist (E.result (simulator_response q' & state)) with
  | Sample h -> step (Fresh h) s
  | Supply h value -> step (Chosen h value) s
  | Binder h -> step (Read h) s

let issuance (h:H.output_handle) (honest:bool) (key:K.tagged) (s:state)
  : Lemma
      (requires K.acceptable h key)
      (ensures simulator_step (if honest then Sample h else Supply h key.K.value) s ==
        D.map (finish s (H.name_of h))
          (K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (s (H.name_of h))))
  = H.algorithm_shape h;
    match H.algorithm h with
    | None -> ()
    | Some a ->
      if honest then K.ideal_ignores_supplied_value Log.F Log.NoMap (Some (H.level h)) h
        {K.algorithm=H.algorithm h; K.value=zeros (width a)} key (s (H.name_of h))

let issuance_at (n:Dep.output_name) (h:H.output_handle) (honest:bool) (key:K.tagged) (s:state)
  : Lemma
      (requires H.name_of h == n /\ K.acceptable h key)
      (ensures simulator_step (if honest then Sample h else Supply h key.K.value) s ==
        D.map (finish s n) (K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (s n)))
  = issuance h honest key s;
    assert (simulator_step (if honest then Sample h else Supply h key.K.value) s ==
      D.map (finish s n) (K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (s n))) by (
      FStar.Tactics.grewrite (quote n) (quote (H.name_of h));
      FStar.Tactics.iseq [FStar.Tactics.smt; FStar.Tactics.smt])

let issuance_response (h:H.output_handle) (honest:bool) (key:K.tagged)
  : Lemma (simulator_response (if honest then Sample h else Supply h key.K.value) == unit)
  = if honest then () else ()

type simulator (local:Type0) =
  q:Core.request{not (Core.GetOutput? q)} ->
  local -> O.code simulator_request simulator_response (E.result (Core.response q & local))

let implementation (#local:Type0) (simulate:simulator local) (q:Core.request) (s:local)
  : O.code request response (E.result (Core.response q & local)) =
  match q as q' returns O.code request response (E.result (Core.response q' & local)) with
  | Core.GetOutput h -> Context.forward (Read h) s
  | _ -> O.link (simulate q s) simulator_interface

let observe (#local:Type0) (simulate:simulator local) (start:local)
  (adversary:O.code Core.request Core.response bool) (on_win:bool) : D.dist bool =
  E.observe
    (O.bind (Context.reduce adversary (implementation simulate) start)
      (fun result -> O.Ret (E.resolve on_win result)))
    step (D.Return initial) on_win

let honest_fresh (h:H.output_handle) (s:state) (a:hash_algorithm)
  : Lemma
      (requires H.algorithm h == Some a /\ Log.query h (s (H.name_of h)).log == None)
      (ensures step (Fresh h) s ==
        D.map (finish s (H.name_of h))
          (D.bind (uniform (width a))
            (fun value -> K.commit Log.F Log.NoMap h true value (s (H.name_of h)))))
  = K.set_fresh true Log.F Log.NoMap (Some (H.level h)) h true
      {K.algorithm=H.algorithm h; K.value=zeros (width a)} (s (H.name_of h))
