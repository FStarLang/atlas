module TLS.CoreAccess

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module Primitive = TLS.PrimitiveAccess
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (max_level:nat) (q:B.request) : bool =
  match q with
  | B.Set _ _ h _ _ -> H.level h <= max_level
  | B.Unique _ _ _ _ -> false
  | _ -> true

let implementation (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request)
  : Lemma (Access.uses (Core.implementation dh randomize_dh max_level q) (allowed max_level))
  = match q with
    | Core.Register _ _ _ _ | Core.GetOutput _ -> ()
    | Core.Generate group -> Primitive.generate_access_generic (allowed max_level) dh group
    | Core.Combine x y -> Primitive.combine_access_generic (allowed max_level) dh x y
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > max_level then ()
      else (match H.algorithm h with
        | None -> ()
        | Some a -> Primitive.extract_body_access_generic (allowed max_level) randomize_dh n a h left right)
    | Core.Expand n parent resuming args ->
      match Core.label n resuming with
      | None -> ()
      | Some label ->
        let h = H.Expand n label parent args in
        if not (H.valid h) || H.level h > max_level then ()
        else match H.algorithm h with
          | None -> ()
          | Some a -> Primitive.expand_body_access_generic (allowed max_level) n a h parent label args
