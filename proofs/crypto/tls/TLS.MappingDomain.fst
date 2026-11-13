module TLS.MappingDomain

module H = TLS.Handles
module Core = TLS.Core
module Map = TLS.Mapping

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let created (q:Core.request) (h:H.handle) : bool =
  match q with
  | Core.Register id a _ _ -> h = H.ApplicationPSK id a
  | Core.Combine x y -> h = H.dh_handle x y
  | Core.Extract n left right -> h = H.Extract n left right
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with
     | None -> false
     | Some label -> h = H.Expand n label parent args)
  | _ -> false

let changed (q:Core.request) (before after:Map.table) : prop =
  forall h. Some? (after h) ==> Some? (before h) \/ created q h

let reflexive (q:Core.request) (m:Map.table) : Lemma (changed q m m) = ()

let put (q:Core.request) (m:Map.table) (h:H.handle)
  (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires created q h)
      (ensures changed q m (Map.put m h target))
  = let per_handle (other:H.handle) : Lemma
      (Some? ((Map.put m h target) other) ==> Some? (m other) \/ created q other)
      = if other <> h then Map.lookup_frame m h target other in
    FStar.Classical.forall_intro per_handle
