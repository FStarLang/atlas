module TLS.MappingEvidence

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Domain = TLS.MappingDomain
module History = TLS.MappingHistory
module Checked = TLS.MappingCheckedSeparation
module Sep = TLS.MappingSeparation
module SE = TLS.StateExtension
module Labels = TLS.KeySchedule

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let label (h:H.handle) : prop =
  match h with
  | H.Expand BIND bytes parent _ ->
    bytes == Labels.label_bytes (if H.level parent > 0 then Labels.ResumptionBinder else Labels.ExternalBinder)
  | _ -> True

let invariant (parse:Check.transcript) (m:Map.table) (s:B.state) : prop =
  forall h. Some? (m h) ==> label h /\ Checked.checked parse m s h

let approved (parse:Check.transcript) (m:Map.table) (s:B.state) (q:Core.request) : prop =
  match q with
  | Core.Expand n parent resuming args ->
    if n = BIND then resuming == (H.level parent > 0)
    else if Check.separation n then Checked.check parse m s n parent args
    else True
  | _ -> True

let created (parse:Check.transcript) (m:Map.table) (s:B.state) (q:Core.request) (h:H.handle)
  : Lemma
      (requires approved parse m s q /\ Domain.created q h)
      (ensures label h /\ Checked.checked parse m s h)
  = match q with
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
       | None -> ()
       | Some bytes -> if n = BIND then (
           assert (Core.label BIND resuming ==
             Some (Labels.label_bytes (if resuming then Labels.ResumptionBinder else Labels.ExternalBinder))))
         else ())
    | Core.Register _ _ _ _ | Core.Combine _ _ | Core.Extract _ _ _
    | Core.Generate _ | Core.GetOutput _ -> ()

let advance (parse:Check.transcript) (m next_m:Map.table) (s next:B.state) (q:Core.request)
  : Lemma
      (requires invariant parse m s /\ approved parse m s q /\ Domain.changed q m next_m /\
        History.extends m next_m /\ SE.extends s next)
      (ensures invariant parse next_m next)
  = let per_handle (h:H.handle) : Lemma
      (Some? (next_m h) ==> label h /\ Checked.checked parse next_m next h)
      = if Some? (next_m h) then (
          if not (Some? (m h)) then created parse m s q h;
          History.checked_frame parse m next_m s next h
        ) in
    FStar.Classical.forall_intro per_handle

let binder_labels (parse:Check.transcript) (m:Map.table) (s:B.state)
  : Lemma
      (requires invariant parse m s)
      (ensures Sep.binder_labels m)
  = let per_handle (h:TLS.Log.named_handle BIND) : Lemma
      (Some? (m h) ==>
        (match h with
         | H.Expand _ bytes parent _ ->
           bytes == Labels.label_bytes (if H.level parent > 0 then Labels.ResumptionBinder else Labels.ExternalBinder)
         | _ -> False))
      = match h with | H.Expand _ _ _ _ -> () | _ -> () in
    FStar.Classical.forall_intro per_handle

let initial (parse:Check.transcript) : Lemma (invariant parse Map.initial B.initial) =
  let per_handle (h:H.handle) : Lemma
    (Some? (Map.initial h) ==> label h /\ Checked.checked parse Map.initial B.initial h)
    = match h with
      | H.NoPSK _ | H.NoDH _ | H.ZeroSalt | H.ZeroIKM _ -> ()
      | _ -> () in
  FStar.Classical.forall_intro per_handle
