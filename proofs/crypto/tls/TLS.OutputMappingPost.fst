module TLS.OutputMappingPost

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Normal = TLS.MappingNormal
module Domain = TLS.MappingDomain
module History = TLS.MappingHistory
module Endpoint = TLS.EndpointState
module Mapped = TLS.MappingEndpointHistory
module Front = TLS.MappingFront
module Direct = TLS.DirectLogs
module Dep = TLS.Dependencies
module Preparation = TLS.OutputMapPreparation
module Simulator = TLS.OutputSimulator
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module Prefix = SSProve.HoarePrefix
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let agrees (prepared next:Map.table) : prop =
  forall (h:H.output_handle). prepared h == next h

unfold let post (#a:Type0) (prepared:Map.table) (result:E.result (a & Map.table)) (_:B.state) : prop =
  match result with | E.Win -> True | E.Normal (_,next) -> agrees prepared next

let private_frame (m next:Map.table) (q:Core.request)
  : Lemma
      (requires Simulator.source q == None /\ History.extends m next /\ Domain.changed q m next)
      (ensures agrees (Preparation.prepared m q) next)
  = let per_handle (h:H.output_handle) : Lemma (m h == next h)
      = if Domain.created q h then Preparation.created_source q h;
        match m h,next h with | None,None | Some _,Some _ | None,Some _ | Some _,None -> () in
    FStar.Classical.forall_intro per_handle

let consequence (#a:Type0) (program:O.code Core.request Core.response a)
  (step:E.handler Core.request Core.response B.state) (strong weak:a -> B.state -> prop)
  (law:(value:a -> next:B.state{strong value next} -> Lemma (weak value next))) (s:B.state)
  : Lemma (requires Hoare.wp program step strong s) (ensures Hoare.wp program step weak s)
  = FStar.Classical.forall_intro (fun value -> FStar.Classical.forall_intro (law value));
    Hoare.consequence program step strong weak s

let private_program (#a:Type0) (p:C.primitives) (dh:Core.dh) (limit:nat)
  (q:Core.request) (m:Map.table) (s:B.state)
  (program:O.code Core.request Core.response (E.result (a & Map.table)))
  : Lemma
      (requires Simulator.source q == None /\
        Hoare.wp program (Mapped.core_step p dh limit) (Mapped.post #a limit m s q) s)
      (ensures Hoare.wp program (Mapped.core_step p dh limit) (post #a (Preparation.prepared m q)) s)
  = let per_result (result:E.result (a & Map.table)) (next:B.state{
        Mapped.post limit m s q result next}) : Lemma
      (post (Preparation.prepared m q) result next)
      = match result with | E.Win -> () | E.Normal (_,next_m) -> private_frame m next_m q in
    consequence program (Mapped.core_step p dh limit)
      (Mapped.post #a limit m s q) (post #a (Preparation.prepared m q)) per_result s

let private_call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request) (m:Map.table) (s:B.state)
  : Lemma
      (requires Mapped.invariant limit m s /\ Simulator.source q == None)
      (ensures Hoare.wp (Map.implementation original_limit q m) (Mapped.core_step p dh limit)
        (post #(Core.response q) (Preparation.prepared m q)) s)
  = Mapped.implementation p dh original_limit limit q m s;
    private_program p dh limit q m s (Map.implementation original_limit q m)

let remember (p:C.primitives) (dh:Core.dh) (limit:nat) (m:Map.table) (before after:B.state)
  (n:Dep.output_name) (parent:H.handle) (resuming:bool) (args label:bytes)
  (parent':TLS.Log.named_handle (H.name_of parent)) (target:H.handle)
  : Lemma
      (requires MC.algorithms m /\ Core.label n resuming == Some label /\
        H.valid (H.Expand n label parent args) /\ m parent == Some parent' /\
        Endpoint.post limit before (Core.Expand n parent' resuming args) target after)
      (ensures Hoare.wp (Map.remember m (H.Expand n label parent args) target) (Mapped.core_step p dh limit)
        (post #H.handle (Preparation.prepared m (Core.Expand n parent resuming args))) after)
  = MC.shape m (H.Expand n label parent args);
    Endpoint.laws limit;
    Direct.query (after.stores n).log (H.Expand n label parent' args) target;
    Preparation.candidate_known m (Core.Expand n parent resuming args)
      (H.Expand n label parent args) (H.Expand n label parent' args);
    Map.remember_returns_original m (H.Expand n label parent args) target;
    Prefix.ret #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response
      (E.Normal (H.Expand n label parent args,Map.put m (H.Expand n label parent args) target))
      (Mapped.core_step p dh limit) (post #H.handle (Preparation.prepared m (Core.Expand n parent resuming args))) after

let implementation (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request) (m:Map.table) (s:B.state)
  : Lemma
      (requires Mapped.invariant limit m s)
      (ensures Hoare.wp (Map.implementation original_limit q m) (Mapped.core_step p dh limit)
        (post #(Core.response q) (Preparation.prepared m q)) s)
  = (match q as request returns
      (m:Map.table -> s:B.state{Mapped.invariant limit m s} ->
        Lemma (Hoare.wp (Map.implementation original_limit request m) (Mapped.core_step p dh limit)
          (post #(Core.response request) (Preparation.prepared m request)) s)) with
    | Core.Expand n parent resuming args -> fun m s ->
      if not (Dep.is_output n) then private_call p dh original_limit limit (Core.Expand n parent resuming args) m s
      else (match Core.label n resuming with
        | None -> ()
        | Some label ->
          let h = H.Expand n label parent args in
          if not (H.valid h) || H.level h > original_limit then ()
          else (match m parent with
            | None -> ()
            | Some parent' ->
              Normal.expand original_limit m n parent resuming args label parent';
              Endpoint.core p dh limit (Core.Expand n parent' resuming args) s;
              Hoare.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response
                (Core.Expand n parent' resuming args)
                (fun target -> Map.remember m (H.Expand n label parent args) target) (Mapped.core_step p dh limit)
                (Endpoint.post limit s (Core.Expand n parent' resuming args))
                (post #H.handle (Preparation.prepared m (Core.Expand n parent resuming args)))
                (fun target next -> remember p dh limit m s next n parent resuming args label parent' target) s))
    | _ -> fun m s -> private_call p dh original_limit limit q m s) m s

let step (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request) (m:Map.table) (s:B.state)
  : Lemma
      (requires Mapped.invariant limit m s)
      (ensures D.supported (Front.handler p dh original_limit limit q (m,s))
        (Hoare.outcome #(Core.response q) (fun _ next -> agrees (Preparation.prepared m q) (fst next))))
  = implementation p dh original_limit limit q m s;
    Hoare.sound (Map.implementation original_limit q m) (Mapped.core_step p dh limit)
      (post #(Core.response q) (Preparation.prepared m q)) s;
    let d = E.run (Map.implementation original_limit q m) (Mapped.core_step p dh limit) s in
    let per_result (x:E.result (E.result (Core.response q & Map.table) & B.state){
        Hoare.outcome (post (Preparation.prepared m q)) x}) : Lemma
      (Hoare.outcome #(Core.response q) (fun _ next -> agrees (Preparation.prepared m q) (fst next)) (Context.merge x))
      = match x with | E.Win | E.Normal (E.Win,_) | E.Normal (E.Normal _,_) -> () in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d (Hoare.outcome (post (Preparation.prepared m q)))
      (fun x -> Hoare.outcome #(Core.response q) (fun _ next -> agrees (Preparation.prepared m q) (fst next)) (Context.merge x));
    D.supported_map d Context.merge
      (Hoare.outcome #(Core.response q) (fun _ next -> agrees (Preparation.prepared m q) (fst next)))
