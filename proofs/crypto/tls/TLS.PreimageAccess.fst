module TLS.PreimageAccess

open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module J = TLS.PreimageState
module Shared = TLS.SplitRemote
module PA = TLS.PrimitiveAccess
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (family:PG.pi_family) (max_level:nat) (q:B.request) : bool =
  match q with
  | B.Get n h -> not (J.owned family max_level n h) || J.readable family n
  | B.Set n _ h _ _ -> not (J.shared family n) || (PG.pi_root family n && H.level h <= max_level)
  | B.QueryLog n _ | B.Unique n _ _ _ -> not (J.shared family n)
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ -> true

let selected (family:PG.pi_family) (q:Core.request) : bool =
  match q with | Core.Expand n _ _ _ -> PG.pi_child family n | _ -> false

let extract_shape (family:PG.pi_family) (n:name)
  : Lemma
      (requires H.is_extract n)
      (ensures
        (J.shared family n ==> PG.pi_root family n) /\
        (J.shared family (fst (Dep.parents n)) ==> J.readable family (fst (Dep.parents n))) /\
        (J.shared family (snd (Dep.parents n)) ==> J.readable family (snd (Dep.parents n))))
  = match family with
    | PG.EarlySalt | PG.Outputs -> (match n with | ES | HS | AS -> () | _ -> ())

let expand_shape (family:PG.pi_family) (n:PG.expand_name)
  : Lemma
      (requires not (PG.pi_child family n))
      (ensures not (J.shared family n) /\ not (PG.pi_parent family (fst (Dep.parents n))))
  = match family with
    | PG.EarlySalt | PG.Outputs ->
      (match n with
       | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ())

let output_shape (family:PG.pi_family) (n:name)
  : Lemma (Dep.is_output n ==> not (J.shared family n) \/ J.readable family n)
  = match family with
    | PG.EarlySalt | PG.Outputs ->
      (match n with | EEM | CET | BINDER | SHT | CHT | CAT | SAT | EAM -> () | _ -> ())

let extract_access (family:PG.pi_family) (randomize_dh:bool) (max_level:nat)
  (n:name) (left right:H.handle)
  : Lemma (Access.uses (Core.extract randomize_dh max_level n left right) (allowed family max_level))
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > max_level then ()
    else (
      extract_shape family n;
      match H.algorithm h with
      | None -> ()
      | Some a -> PA.extract_body_access_generic (allowed family max_level) randomize_dh n a h left right
    )

let expand_access (family:PG.pi_family) (max_level:nat)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma
      (requires not (PG.pi_child family n))
      (ensures Access.uses (Core.expand max_level n parent resuming args) (allowed family max_level))
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else (
        expand_shape family n;
        match H.algorithm h with
        | None -> ()
        | Some a -> PA.expand_body_access_generic (allowed family max_level) n a h parent label args
      )

let implementation_access (family:PG.pi_family) (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request)
  : Lemma
      (requires not (selected family q))
      (ensures Access.uses (Core.implementation dh randomize_dh max_level q) (allowed family max_level))
  = match q with
    | Core.Register _ _ _ _ -> (match family with | PG.EarlySalt | PG.Outputs -> ())
    | Core.GetOutput h -> output_shape family (H.name_of h)
    | Core.Extract n left right -> extract_access family randomize_dh max_level n left right
    | Core.Expand n parent resuming args -> expand_access family max_level n parent resuming args
    | Core.Generate group -> PA.generate_access_generic (allowed family max_level) dh group
    | Core.Combine x y ->
      (match family with | PG.EarlySalt | PG.Outputs -> ());
      PA.combine_access_generic (allowed family max_level) dh x y

let selected_access (family:PG.pi_family) (max_level:nat)
  (n:PG.expand_name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma
      (requires PG.pi_child family n)
      (ensures Access.uses (Core.expand max_level n parent resuming args) (Shared.allowed (J.layout family max_level)))
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else match H.algorithm h with
        | None -> ()
        | Some a -> PA.expand_body_access_generic (Shared.allowed (J.layout family max_level)) n a h parent label args

let primitive_access (family:PG.pi_family) (max_level:nat) (q:PG.xp_request)
  : Lemma (Access.uses (PG.pi_implementation family max_level q) (Shared.allowed (J.layout family max_level)))
  = match q with
    | PG.ExpandChild n parent resuming args ->
      if PG.pi_child family n then selected_access family max_level n parent resuming args
    | PG.RegisterParent _ _ _ | PG.ReadChild _ | PG.Hash _ _ | PG.Query _ _ | PG.Unique _ _ _ _ -> ()
