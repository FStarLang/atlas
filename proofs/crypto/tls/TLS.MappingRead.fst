module TLS.MappingRead

module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module History = TLS.MappingEndpointHistory
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Context = SSProve.Context
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let read (h:H.output_handle) (m:Map.table) (s:B.state)
  : D.dist (E.result ((K.tagged & bool) & (Map.table & B.state))) =
  match m h with
  | None -> D.Abort
  | Some target ->
    (match (s.stores (H.name_of target)).keys target with
     | None -> D.Abort
     | Some stored ->
       D.Return (E.Normal (({K.algorithm=H.algorithm target; K.value=stored.value},stored.honest),(m,s))))

let get (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (h:H.output_handle) (m:Map.table) (s:B.state)
  : Lemma
      (Context.interpret (Map.implementation original_limit) (History.core_step p dh limit)
        (Core.GetOutput h) (m,s) == read h m s)
  = match m h with
    | None ->
      assert (Context.interpret (Map.implementation original_limit) (History.core_step p dh limit)
        (Core.GetOutput h) (m,s) == read h m s) by (
        FStar.Tactics.norm [delta_only [`%Context.interpret; `%Map.implementation; `%History.core_step;
          `%Core.implementation; `%O.invoke; `%E.run; `%E.finish; `%D.bind; `%D.map; `%Context.merge;
          `%B.step; `%K.get; `%read]; iota; zeta];
        FStar.Tactics.smt ())
    | Some target ->
      (match (s.stores (H.name_of target)).keys target with
       | None | Some _ ->
         assert (Context.interpret (Map.implementation original_limit) (History.core_step p dh limit)
           (Core.GetOutput h) (m,s) == read h m s) by (
           FStar.Tactics.norm [delta_only [`%Context.interpret; `%Map.implementation; `%History.core_step;
             `%Core.implementation; `%O.invoke; `%E.run; `%E.finish; `%D.bind; `%D.map; `%Context.merge;
             `%B.step; `%K.get; `%read]; iota; zeta];
           FStar.Tactics.smt ()))

let value (h:H.output_handle) (m:Map.table) (s:B.state) (answer:K.tagged & bool) : prop =
  match m h with
  | None -> False
  | Some target ->
    (match (s.stores (H.name_of target)).keys target with
     | None -> False
     | Some stored ->
       answer == ({K.algorithm=H.algorithm target; K.value=stored.value},stored.honest))

let supported (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (h:H.output_handle) (m:Map.table) (s:B.state)
  : Lemma
      (D.supported
        (Context.interpret (Map.implementation original_limit) (History.core_step p dh limit)
          (Core.GetOutput h) (m,s))
        (Hoare.outcome (fun answer next -> next == (m,s) /\ value h m s answer)))
  = get p dh original_limit limit h m s;
    match m h with
    | None -> ()
    | Some target ->
      (match (s.stores (H.name_of target)).keys target with | None | Some _ -> ())
