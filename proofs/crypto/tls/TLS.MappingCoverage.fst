module TLS.MappingCoverage

module H = TLS.Handles
module B = TLS.Components
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module History = TLS.MappingHistory
module MC = TLS.MappingCorrespondence
module Sep = TLS.MappingSeparation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (m:Map.table) (s:B.state) : prop =
  forall (target:H.output_handle). Some? ((s.stores (H.name_of target)).keys target) ==>
    exists (original:H.output_handle{H.name_of original == H.name_of target}). m original == Some target

let born_at (source:H.raw) (before after:B.state) : prop =
  forall (h:H.output_handle). Some? ((after.stores (H.name_of h)).keys h) ==>
    Some? ((before.stores (H.name_of h)).keys h) \/ h == source

let frame (m:Map.table) (before after:B.state)
  : Lemma
      (requires invariant m before /\ born_at H.ZeroSalt before after)
      (ensures invariant m after)
  = let per_handle (h:H.output_handle) : Lemma
      (Some? ((after.stores (H.name_of h)).keys h) ==>
        exists (original:H.output_handle{H.name_of original == H.name_of h}). m original == Some h)
      = assert (h <> H.ZeroSalt) in
    FStar.Classical.forall_intro per_handle

let image (m:Map.table) (h:H.handle) (source:H.raw) (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires Sep.homomorphic m /\ MC.translate m h == Some source /\ m h == Some target)
      (ensures Dep.is_output (H.name_of h) ==> source == target)
  = if Dep.is_output (H.name_of h) then (
      assert (H.name_of h <> TLS.Types.PSK /\ H.name_of h <> TLS.Types.DH);
      assert (Sep.direct m (H.name_of h))
    )

let advance (m next_m:Map.table) (before after:B.state) (h:H.handle) (source:H.raw)
  (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires invariant m before /\ History.extends m next_m /\ next_m h == Some target /\
        H.name_of source == H.name_of h /\ (Dep.is_output (H.name_of h) ==> source == target) /\
        born_at source before after)
      (ensures invariant next_m after)
  = let per_handle (key:H.output_handle) : Lemma
      (Some? ((after.stores (H.name_of key)).keys key) ==>
        exists (original:H.output_handle{H.name_of original == H.name_of key}). next_m original == Some key)
      = if Some? ((after.stores (H.name_of key)).keys key) then (
          if key = source then assert (next_m h == Some key)
          else assert (exists (original:H.output_handle{H.name_of original == H.name_of key}). m original == Some key)
        ) in
    FStar.Classical.forall_intro per_handle

let initial () : Lemma (invariant Map.initial B.initial) =
  let per_handle (h:H.output_handle) : Lemma ((B.initial.stores (H.name_of h)).keys h == None)
    = match H.name_of h with
      | TLS.Types.CET | TLS.Types.EEM | TLS.Types.BINDER | TLS.Types.CHT
      | TLS.Types.SHT | TLS.Types.CAT | TLS.Types.SAT | TLS.Types.EAM -> ()
      | _ -> () in
  FStar.Classical.forall_intro per_handle
