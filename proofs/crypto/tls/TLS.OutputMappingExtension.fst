module TLS.OutputMappingExtension

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module Log = TLS.Log
module MC = TLS.MappingCorrespondence
module Domain = TLS.MappingDomain
module History = TLS.MappingHistory
module Coverage = TLS.MappingCoverage
module Evidence = TLS.MappingEvidence
module State = TLS.MappingCheckedState
module Endpoint = TLS.EndpointState
module S = TLS.StateInvariant
module SE = TLS.StateExtension
module LE = TLS.LogExtension
module Outputs = TLS.MappingOutputs
module Sep = TLS.MappingSeparation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let known (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (h:H.output_handle) (translated:H.output_handle{H.name_of translated == H.name_of h})
  : Lemma
      (requires State.invariant parse limit (m,s) /\ MC.translate m h == Some translated)
      (ensures Some? (m h) ==> m h == Some translated /\ Some? ((s.stores (H.name_of h)).keys translated))
  = History.available limit m s;
    Endpoint.homomorphic limit m s;
    match m h with
    | None -> ()
    | Some target -> Coverage.image m h translated target

let coverage_frame (m next_m:Map.table) (s:B.state)
  : Lemma
      (requires Coverage.invariant m s /\ History.extends m next_m)
      (ensures Coverage.invariant next_m s)
  = ()

let cached_query (#n:name) (s:TLS.Store.state n) (h:H.handle)
  : Lemma
      (requires TLS.StoreInvariant.backed s /\ Some? (s.keys h))
      (ensures Log.query h s.log == Some h)
  = match s.keys h with
    | None -> ()
    | Some _ -> (match Log.lookup h s.log.entries with | None | Some _ -> ())

let cached (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (q:Core.request) (h:H.output_handle) (translated:H.output_handle{H.name_of translated == H.name_of h})
  : Lemma
      (requires State.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\ Domain.created q h /\
        MC.translate m h == Some translated /\ Some? ((s.stores (H.name_of h)).keys translated))
      (ensures m h == Some translated)
  = S.store limit s (H.name_of h);
    cached_query (s.stores (H.name_of h)) translated;
    LE.reflexive s;
    SE.reflexive s;
    History.advance limit m s s h translated translated;
    Domain.put q m h translated;
    Evidence.advance parse m (Map.put m h translated) s s q;
    coverage_frame m (Map.put m h translated) s;
    assert (State.invariant parse limit (Map.put m h translated,s));
    Outputs.state parse limit (Map.put m h translated) s;
    assert (exists (old:H.output_handle{H.name_of old == H.name_of translated}). m old == Some translated);
    let per_old (old:H.output_handle{H.name_of old == H.name_of translated /\ m old == Some translated}) : Lemma
      (old == h)
      = assert ((Map.put m h translated) old == Some translated) in
    FStar.Classical.forall_intro per_old

let fresh (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (h:H.output_handle) (translated:H.output_handle{H.name_of translated == H.name_of h})
  : Lemma
      (requires State.invariant parse limit (m,s) /\ MC.translate m h == Some translated /\
        (s.stores (H.name_of h)).keys translated == None)
      (ensures m h == None /\ History.extends m (Map.put m h translated) /\
        Sep.injective (Map.put m h translated) (H.name_of h))
  = known parse limit m s h translated;
    History.available limit m s;
    Outputs.state parse limit m s;
    History.put_extends m h translated;
    let per_pair (left right target:Log.named_handle (H.name_of h)) : Lemma
      ((Map.put m h translated) left == Some target /\ (Map.put m h translated) right == Some target ==> left == right)
      = if (Map.put m h translated) left = Some target && (Map.put m h translated) right = Some target then (
          if left = h then (
            if right <> h then (
              Map.lookup_frame m h translated right;
              assert ((s.stores (H.name_of h)).keys translated <> None)
            )
          ) else if right = h then (
            Map.lookup_frame m h translated left;
            assert ((s.stores (H.name_of h)).keys translated <> None)
          ) else (
            Map.lookup_frame m h translated left;
            Map.lookup_frame m h translated right
          )
        ) in
    FStar.Classical.forall_intro (fun left ->
      FStar.Classical.forall_intro (fun right -> FStar.Classical.forall_intro (per_pair left right)))

let prepare (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (q:Core.request) (h:H.output_handle) (translated:H.output_handle{H.name_of translated == H.name_of h})
  : Lemma
      (requires State.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\ Domain.created q h /\
        MC.translate m h == Some translated)
      (ensures History.extends m (Map.put m h translated) /\ Sep.injective (Map.put m h translated) (H.name_of h) /\
        ((s.stores (H.name_of h)).keys translated == None <==> m h == None))
  = match (s.stores (H.name_of h)).keys translated with
    | None -> fresh parse limit m s h translated
    | Some _ ->
      cached parse limit m s q h translated;
      History.put_extends m h translated;
      Outputs.state parse limit m s;
      let per_pair (left right target:Log.named_handle (H.name_of h)) : Lemma
        ((Map.put m h translated) left == Some target /\ (Map.put m h translated) right == Some target ==> left == right)
        = if left <> h then Map.lookup_frame m h translated left;
          if right <> h then Map.lookup_frame m h translated right in
      FStar.Classical.forall_intro (fun left ->
        FStar.Classical.forall_intro (fun right -> FStar.Classical.forall_intro (per_pair left right)))

let injective_frame (m:Map.table) (h:H.handle) (target:H.handle{H.name_of target == H.name_of h}) (n:name)
  : Lemma
      (requires Sep.injective m n /\ H.name_of h <> n)
      (ensures Sep.injective (Map.put m h target) n)
  = let per_pair (left right image:Log.named_handle n) : Lemma
      ((Map.put m h target) left == Some image /\ (Map.put m h target) right == Some image ==> left == right)
      = Map.lookup_frame m h target left;
        Map.lookup_frame m h target right in
    FStar.Classical.forall_intro (fun left ->
      FStar.Classical.forall_intro (fun right -> FStar.Classical.forall_intro (per_pair left right)))

let prepare_outputs (parse:Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (q:Core.request) (h:H.output_handle) (translated:H.output_handle{H.name_of translated == H.name_of h})
  : Lemma
      (requires State.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\ Domain.created q h /\
        MC.translate m h == Some translated)
      (ensures forall (n:Dep.output_name). Sep.injective (Map.put m h translated) n)
  = prepare parse limit m s q h translated;
    Outputs.state parse limit m s;
    FStar.Classical.forall_intro (fun (n:Dep.output_name) ->
      if n <> H.name_of h then injective_frame m h translated n)
