module TLS.OutputMappingAccess

open TLS.Types
module H = TLS.Handles
module Core = TLS.Core
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Normal = TLS.MappingNormal
module Preparation = TLS.OutputMapPreparation
module Backend = TLS.OutputBackendSimulation
module Simulator = TLS.OutputSimulator
module O = SSProve.Oracle
module E = SSProve.Stopped
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (m:Map.table) (original q:Core.request) : bool =
  not (Core.GetOutput? q) && Backend.aligned m original q

let remember (m:Map.table) (h target:H.handle) (permitted:Core.request -> bool)
  : Lemma (Access.uses (Map.remember m h target) permitted)
  = if H.name_of h = H.name_of target then () else ()

let expand_aligned (m:Map.table) (n:name) (parent:H.handle) (resuming:bool) (args label:bytes)
  (parent':TLS.Log.named_handle (H.name_of parent))
  : Lemma
      (requires MC.algorithms m /\ Core.label n resuming == Some label /\ H.valid (H.Expand n label parent args) /\
        m parent == Some parent')
      (ensures allowed (Preparation.prepared m (Core.Expand n parent resuming args))
        (Core.Expand n parent resuming args) (Core.Expand n parent' resuming args))
  = if Dep.is_output n then (
      let h = H.Expand n label parent args in
      let target = H.Expand n label parent' args in
      MC.shape m h;
      assert (MC.translate m h == Some target);
      assert (Simulator.source (Core.Expand n parent resuming args) == Some h);
      assert (Simulator.source (Core.Expand n parent' resuming args) == Some target);
      Preparation.candidate_known m (Core.Expand n parent resuming args) h target;
      Map.lookup_put m h target;
      Backend.alignment_known (Preparation.prepared m (Core.Expand n parent resuming args)) h target
    )

let implementation (limit:nat) (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table)
  : Lemma
      (requires MC.algorithms m)
      (ensures Access.uses (Map.implementation limit q m) (allowed (Preparation.prepared m q) q))
  = match q with
    | Core.Register id a honest key ->
      Normal.register limit m id a honest key;
      FStar.Classical.forall_intro (fun target ->
        remember m (H.ApplicationPSK id a) target
          (allowed (Preparation.prepared m (Core.Register id a honest key)) (Core.Register id a honest key)))
    | Core.Generate group -> Normal.generate limit m group
    | Core.Combine x y ->
      Normal.combine limit m x y;
      let per_target (target:H.handle) : Lemma
        (Access.uses (match m (H.dh_handle x y) with
         | None -> Map.remember m (H.dh_handle x y) target
         | Some _ -> O.Ret (E.Normal (H.dh_handle x y,m)))
          (allowed (Preparation.prepared m (Core.Combine x y)) (Core.Combine x y)))
        = match m (H.dh_handle x y) with
          | None -> remember m (H.dh_handle x y) target
              (allowed (Preparation.prepared m (Core.Combine x y)) (Core.Combine x y))
          | Some _ -> () in
      FStar.Classical.forall_intro per_target
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match m left,m right with
      | Some left',Some right' ->
        Normal.extract limit m n left right left' right';
        FStar.Classical.forall_intro (fun target -> remember m h target
          (allowed (Preparation.prepared m (Core.Extract n left right)) (Core.Extract n left right)))
      | _ -> Normal.extract_missing limit m n left right)
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
      | None -> ()
      | Some label ->
        let h = H.Expand n label parent args in
        if not (H.valid h) || H.level h > limit then ()
        else match m parent with
        | None -> ()
        | Some parent' ->
          Normal.expand limit m n parent resuming args label parent';
          expand_aligned m n parent resuming args label parent';
          FStar.Classical.forall_intro (fun target -> remember m h target
            (allowed (Preparation.prepared m (Core.Expand n parent resuming args)) (Core.Expand n parent resuming args))))
    | Core.GetOutput _ -> ()
