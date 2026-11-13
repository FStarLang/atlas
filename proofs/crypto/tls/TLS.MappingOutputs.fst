module TLS.MappingOutputs

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module State = TLS.MappingCheckedState
module Endpoint = TLS.EndpointState
module S = TLS.StateInvariant
module Sep = TLS.MappingSeparation
module Injective = TLS.MappingInjective
module Unique = TLS.OutputUnique
module Front = TLS.MappingFront
module Read = TLS.MappingRead
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (m:Map.table) : prop =
  forall n. Dep.is_output n \/ n == BIND \/ n == RM ==> Sep.injective m n

let state (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  : Lemma
      (requires State.invariant parse limit (m,s))
      (ensures invariant m)
  = S.store limit s BINDER;
    Endpoint.homomorphic limit m s;
    assert (Injective.invariant parse m s);
    let per_name (n:name) : Lemma
      (Dep.is_output n \/ n == BIND \/ n == RM ==> Sep.injective m n)
      = if Dep.is_output n || n = BIND || n = RM then Injective.injective parse m s n in
    FStar.Classical.forall_intro per_name

let unique (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (left:H.output_handle) (right:H.output_handle{H.name_of left == H.name_of right})
  (first second:K.tagged & bool)
  : Lemma
      (requires State.invariant parse limit (m,s) /\
        Read.value left m s first /\ Read.value right m s second /\ (fst first).K.value == (fst second).K.value)
      (ensures left == right)
  = state parse limit m s;
    S.store limit s (H.name_of left);
    match m left,m right with
    | Some target,Some target' ->
      (match (s.stores (H.name_of left)).keys target,(s.stores (H.name_of left)).keys target' with
       | Some {K.value=value; K.honest=honest},Some {K.value=_; K.honest=honest'} ->
         Unique.keys_unique (s.stores (H.name_of left)) target target' value honest honest'
       | _ -> ())
    | _ -> ()

let initialized (#a:Type0) (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (parse:Check.transcript) (adversary:O.code Core.request Core.response a)
  : Lemma
      (D.supported
        (E.run (O.link adversary (Check.front parse)) (Front.handler p dh original_limit limit) (Map.initial,B.initial))
        (Hoare.outcome #a (fun _ next -> State.invariant parse limit next /\ invariant (fst next))))
  = State.initialized p dh original_limit limit parse adversary;
    let per_result (x:E.result (a & (Map.table & B.state)){
        Hoare.outcome #a (fun _ next -> State.invariant parse limit next) x}) : Lemma
      (Hoare.outcome #a (fun _ next -> State.invariant parse limit next /\ invariant (fst next)) x)
      = match x with | E.Win -> () | E.Normal (_,(m,s)) -> state parse limit m s in
    FStar.Classical.forall_intro per_result;
    D.supported_mono
      (E.run (O.link adversary (Check.front parse)) (Front.handler p dh original_limit limit) (Map.initial,B.initial))
      (Hoare.outcome #a (fun _ next -> State.invariant parse limit next))
      (Hoare.outcome #a (fun _ next -> State.invariant parse limit next /\ invariant (fst next)))
