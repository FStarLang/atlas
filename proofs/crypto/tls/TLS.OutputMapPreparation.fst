module TLS.OutputMapPreparation

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Domain = TLS.MappingDomain
module Evidence = TLS.MappingEvidence
module Checked = TLS.MappingCheckedState
module Outputs = TLS.MappingOutputs
module Extension = TLS.OutputMappingExtension
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Backend = TLS.OutputBackendSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type translation = {
  source:H.output_handle;
  target:h:H.output_handle{H.name_of h == H.name_of source}
}

let candidate (m:Map.table) (q:Core.request) : option translation =
  match Simulator.source q with
  | None -> None
  | Some h ->
    match MC.translate m h with
    | None -> None
    | Some target ->
      if H.valid target && H.name_of target = H.name_of h then Some {source=h; target=target}
      else None

let prepared (m:Map.table) (q:Core.request) : Map.table =
  match candidate m q with | None -> m | Some t -> Map.put m t.source t.target

let source_created (q:Core.request) (h:H.output_handle)
  : Lemma
      (requires Simulator.source q == Some h)
      (ensures Domain.created q h)
  = match q with
    | Core.Expand n parent resuming args -> (match Core.label n resuming with | None | Some _ -> ())
    | _ -> ()

let created_source (q:Core.request) (h:H.output_handle)
  : Lemma
      (requires Domain.created q h)
      (ensures Simulator.source q == Some h)
  = match q with
    | Core.Expand n parent resuming args -> (match Core.label n resuming with | None | Some _ -> ())
    | Core.Extract _ _ _ | Core.Register _ _ _ _ | Core.Generate _ | Core.Combine _ _ | Core.GetOutput _ -> ()

let candidate_known (m:Map.table) (q:Core.request) (h:H.output_handle)
  (target:H.output_handle{H.name_of target == H.name_of h})
  : Lemma
      (requires Simulator.source q == Some h /\ MC.translate m h == Some target)
      (ensures candidate m q == Some {source=h; target=target} /\
        prepared m q == Map.put m h target)
  = ()

let candidate_properties (m:Map.table) (q:Core.request) (t:translation)
  : Lemma
      (requires candidate m q == Some t)
      (ensures Simulator.source q == Some t.source /\ MC.translate m t.source == Some t.target)
  = match Simulator.source q with
    | None -> ()
    | Some h -> (match MC.translate m h with | None | Some _ -> ())

let initialized (parse:Check.transcript) (limit:nat) (q:Core.request)
  (m:Map.table) (s:B.state) (simulated:B.state & Ideal.state)
  : Lemma
      (requires Checked.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\ State.backend m s simulated)
      (ensures Backend.separated (prepared m q) /\ State.backend (prepared m q) s simulated)
  = Outputs.state parse limit m s;
    match candidate m q with
    | None -> ()
    | Some t ->
      candidate_properties m q t;
      source_created q t.source;
      Extension.prepare parse limit m s q t.source t.target;
      Extension.prepare_outputs parse limit m s q t.source t.target;
      Extension.known parse limit m s t.source t.target;
      match m t.source with
      | None -> State.extend m s simulated t.source t.target
      | Some _ -> State.extend m s simulated t.source t.target
