module TLS.ExtractAccess

open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module J = TLS.ExtractState
module Shared = TLS.SplitRemote
module PA = TLS.PrimitiveAccess
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (target:PG.extract_name) (level:nat) (q:B.request) : bool =
  match q with
  | B.Get n h -> not (n = J.secret_parent target && H.level h = level)
  | B.Set n _ h _ _ ->
    not (n = target && H.level h = level) && n <> ZERO_SALT && n <> ZERO_IKM
  | _ -> true

let selected (target:PG.extract_name) (level:nat) (q:Core.request) : bool =
  match q with
  | Core.Extract n left right -> n = target && H.level (H.Extract n left right) = level
  | _ -> false

let extract_access (target:PG.extract_name) (level max_level:nat)
  (n:name) (left right:H.handle)
  : Lemma
      (requires not (n = target && H.level (H.Extract n left right) = level))
      (ensures Access.uses (Core.extract true max_level n left right) (allowed target level))
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > max_level then ()
    else (
      if (H.name_of left = J.secret_parent target && H.level left = level) ||
         (H.name_of right = J.secret_parent target && H.level right = level)
      then J.input_level target n left right level;
      match H.algorithm h with
      | None -> ()
      | Some a -> PA.extract_body_access_generic (allowed target level) true n a h left right
    )

let expand_access (target:PG.extract_name) (level max_level:nat)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma (Access.uses (Core.expand max_level n parent resuming args) (allowed target level))
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else (
        J.expand_parent_separate target n;
        (match target with | ES | HS | AS -> ());
        match H.algorithm h with
        | None -> ()
        | Some a -> PA.expand_body_access_generic (allowed target level) n a h parent label args
      )

let implementation_access (target:PG.extract_name) (level:nat)
  (dh:Core.dh) (max_level:nat) (q:Core.request)
  : Lemma
      (requires not (selected target level q))
      (ensures Access.uses (Core.implementation dh true max_level q) (allowed target level))
  = match q with
    | Core.Register _ _ _ _ -> (match target with | ES | HS | AS -> ())
    | Core.Generate group -> PA.generate_access_generic (allowed target level) dh group
    | Core.Combine x y ->
      (match target with | ES | HS | AS -> ());
      PA.combine_access_generic (allowed target level) dh x y
    | Core.GetOutput h -> J.output_separate target (H.name_of h)
    | Core.Extract n left right -> extract_access target level max_level n left right
    | Core.Expand n parent resuming args -> expand_access target level max_level n parent resuming args

unfold let remote_allowed target level = Shared.allowed (J.layout target level)

let selected_access (target:PG.extract_name) (level:nat) (left right:H.handle)
  : Lemma
      (requires H.level (H.Extract target left right) = level)
      (ensures Access.uses (Core.extract (target = HS) level target left right) (remote_allowed target level))
  = let h = H.Extract target left right in
    if not (H.valid h) then ()
    else (
      J.extraction_level target left right;
      (match target with | ES | HS | AS -> ());
      match H.algorithm h with
      | None -> ()
      | Some a -> PA.extract_body_access_generic (remote_allowed target level) (target = HS) target a h left right
    )

let selected_implementation (target:PG.extract_name) (level max_level:nat) (left right:H.handle)
  : Lemma
      (requires H.level (H.Extract target left right) = level /\ level <= max_level)
      (ensures PG.xt_implementation target level (PG.Extract left right) ==
        Core.extract true max_level target left right)
  = Core.extract_randomization (target = HS) true max_level target left right;
    let h = H.Extract target left right in
    if H.valid h then match H.algorithm h with | None | Some _ -> ()
