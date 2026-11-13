module TLS.SODHAccess

open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module J = TLS.SODHState
module Shared = TLS.SplitRemote
module PA = TLS.PrimitiveAccess
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (max_level:nat) (q:B.request) : bool =
  match q with
  | B.Get n h -> n <> ESALT && n <> DH && (n <> HS || H.level h <= max_level)
  | B.Set n _ h _ _ -> n <> HS && n <> DH && (n <> ESALT || H.level h <= max_level)
  | B.QueryLog n _ | B.Unique n _ _ _ -> not (J.shared n)
  | B.Eval _ -> true
  | B.ReadExponent _ | B.WriteExponent _ _ -> false

let selected (q:Core.request) : bool =
  match q with
  | Core.Generate _ | Core.Combine _ _ -> true
  | Core.Extract n _ _ -> n = HS
  | _ -> false

let extract_access (max_level:nat) (n:name) (left right:H.handle)
  : Lemma
      (requires n <> HS)
      (ensures Access.uses (Core.extract false max_level n left right) (allowed max_level))
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > max_level then ()
    else (
      (match n with | ES | AS -> () | _ -> ());
      match H.algorithm h with
      | None -> ()
      | Some a -> PA.extract_body_access_generic (allowed max_level) false n a h left right
    )

let expand_shape (n:PG.expand_name)
  : Lemma (fst (Dep.parents n) <> ESALT /\ fst (Dep.parents n) <> DH /\ n <> HS /\ n <> DH)
  = match n with
    | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ()

let expand_access (max_level:nat) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma (Access.uses (Core.expand max_level n parent resuming args) (allowed max_level))
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else (
        expand_shape n;
        match H.algorithm h with
        | None -> ()
        | Some a -> PA.expand_body_access_generic (allowed max_level) n a h parent label args
      )

let implementation_access (dh:Core.dh) (max_level:nat) (q:Core.request)
  : Lemma
      (requires not (selected q))
      (ensures Access.uses (Core.implementation dh false max_level q) (allowed max_level))
  = match q with
    | Core.Register _ _ _ _ -> ()
    | Core.GetOutput h ->
      Dep.outputs_are_leaves (H.name_of h) HS;
      (match H.name_of h with | CET | EEM | BINDER | CHT | SHT | CAT | SAT | EAM -> () | _ -> ())
    | Core.Extract n left right -> extract_access max_level n left right
    | Core.Expand n parent resuming args -> expand_access max_level n parent resuming args
    | Core.Generate _ | Core.Combine _ _ -> ()

let nonselected_randomization (dh:Core.dh) (max_level:nat) (bit:bool) (q:Core.request)
  : Lemma
      (requires not (selected q))
      (ensures Core.implementation dh bit max_level q == Core.implementation dh false max_level q)
  = match q with
    | Core.Extract n left right -> Core.extract_randomization bit false max_level n left right
    | _ -> ()

let selected_access (dh:Core.dh) (max_level:nat) (bit:bool) (q:Core.request)
  : Lemma
      (requires selected q)
      (ensures Access.uses (Core.implementation dh bit max_level q) (Shared.allowed J.layout))
  = match q with
    | Core.Generate group -> PA.generate_access_generic (Shared.allowed J.layout) dh group
    | Core.Combine x y -> PA.combine_access_generic (Shared.allowed J.layout) dh x y
    | Core.Extract _ left right ->
      let h = H.Extract HS left right in
      if not (H.valid h) || H.level h > max_level then ()
      else match H.algorithm h with
        | None -> ()
        | Some a -> PA.extract_body_access_generic (Shared.allowed J.layout) bit HS a h left right
    | _ -> ()

let primitive_access (dh:Core.dh) (max_level:nat) (bit:bool) (q:PG.sodh_request)
  : Lemma (Access.uses (PG.sodh_implementation dh max_level bit q) (Shared.allowed J.layout))
  = match q with
    | PG.GenerateDH group -> selected_access dh max_level bit (Core.Generate group)
    | PG.CombineDH x y -> selected_access dh max_level bit (Core.Combine x y)
    | PG.ExtractHS left right -> selected_access dh max_level bit (Core.Extract HS left right)
    | PG.RegisterSalt _ _ _ | PG.ReadHS _ -> ()
