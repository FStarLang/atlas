module TLS.PrimitiveAccess

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Dep = TLS.Dependencies
module B = TLS.Components
module K = TLS.Store
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module O = SSProve.Oracle
module D = SSProve.Distribution
module Access = SSProve.Access
module E = SSProve.Stopped

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let xp_allowed (representative:PG.expand_name) (level:nat) (q:B.request) : bool =
  match q with
  | B.Get n h -> n <> fst (Dep.parents representative) || H.level h <> level
  | B.Set n _ h _ _ ->
    not (PG.child representative n) || H.level h <> PG.destination_level representative level
  | _ -> true

let xp_selected (representative:PG.expand_name) (level:nat) (q:Core.request) : bool =
  match q with
  | Core.Expand n parent _ _ -> PG.child representative n && H.level parent = level
  | _ -> false

let xp_parent_separate (representative:PG.expand_name) (n:name{H.is_extract n})
  : Lemma
      (fst (Dep.parents representative) <> fst (Dep.parents n) /\
       fst (Dep.parents representative) <> snd (Dep.parents n))
  = match representative with
    | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT ->
      (match n with | ES | HS | AS -> ())

let child_resumption (representative:PG.expand_name) (n:PG.expand_name)
  : Lemma
      (requires PG.child representative n)
      (ensures (n == PSK <==> representative == PSK))
  = match representative with
    | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ()

let extract_body_access_generic (allowed:B.request -> bool)
  (randomize_dh:bool) (n:name) (a:hash_algorithm) (h left right:H.handle)
  : Lemma
      (requires allowed (B.Get (H.name_of left) left) /\
        allowed (B.Get (H.name_of right) right) /\
        (forall input. allowed (B.Eval input)) /\
        (forall honest key. allowed (B.Set n (Some (H.level h)) h honest key)))
      (ensures Access.uses (Core.extract_body randomize_dh n a h left right) allowed)
  =
        let after_parents (k1:K.tagged) (hon1:bool) (k2:K.tagged) (hon2:bool) (computed:secret)
          : Lemma (Access.uses
              (O.bind #B.request #B.response #secret #H.handle
                (O.sample (if (randomize_dh && n = HS) && hon2 then uniform (width a) else D.Return computed))
                (fun key -> O.invoke (B.Set n (Some (H.level h)) h (hon1 || hon2)
                  {K.algorithm=Some a; K.value=key})))
              allowed)
          = let fresh = if (randomize_dh && n = HS) && hon2 then uniform (width a) else D.Return computed in
            Access.sample #B.request #secret #B.response fresh allowed;
            Access.bind #B.request #secret #H.handle #B.response (O.sample fresh)
              (fun key -> O.invoke (B.Set n (Some (H.level h)) h (hon1 || hon2)
                {K.algorithm=Some a; K.value=key}))
              allowed in
        let after_salt (k1:K.tagged) (hon1:bool) (stored:K.tagged & bool) : Lemma
          (Access.uses
            (O.Call #B.request #B.response (B.Eval (C.ExtractInput a k1.value (fst stored).value))
              (fun computed ->
                O.bind #B.request #B.response #secret #H.handle
                  (O.sample (if (randomize_dh && n = HS) && snd stored
                  then uniform (width a) else D.Return computed))
                  (fun key -> O.invoke (B.Set n (Some (H.level h)) h (hon1 || snd stored)
                    {K.algorithm=Some a; K.value=key}))))
            allowed)
          = FStar.Classical.forall_intro (after_parents k1 hon1 (fst stored) (snd stored)) in
        let after_first (stored:K.tagged & bool) : Lemma
          (Access.uses
            (O.Call #B.request #B.response (B.Get (H.name_of right) right) (fun (stored2:K.tagged & bool) ->
              let k2:K.tagged = fst stored2 in
              let hon2 = snd stored2 in
              O.Call (B.Eval (C.ExtractInput a (fst stored).value k2.value)) (fun computed ->
                O.bind #B.request #B.response #secret #H.handle
                  (O.sample (if (randomize_dh && n = HS) && hon2
                  then uniform (width a) else D.Return computed))
                  (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored || hon2)
                    {K.algorithm=Some a; K.value=key})))))
            allowed)
          = FStar.Classical.forall_intro (after_salt (fst stored) (snd stored)) in
        Access.call #B.request #H.handle #B.response (B.Get (H.name_of left) left)
          (fun (stored1:K.tagged & bool) ->
            O.Call (B.Get (H.name_of right) right) (fun (stored2:K.tagged & bool) ->
              O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
                O.bind #B.request #B.response #secret #H.handle
                  (O.sample (if (randomize_dh && n = HS) && snd stored2
                    then uniform (width a) else D.Return computed))
                  (fun key -> O.invoke (B.Set n (Some (H.level h))
                    h (snd stored1 || snd stored2)
                    {K.algorithm=Some a; K.value=key})))))
          allowed after_first;
        assert (Access.uses (Core.extract_body randomize_dh n a h left right)
          allowed)
          by (FStar.Tactics.norm [delta_only [`%Core.extract_body; `%Core.extract_body_with_randomization; `%B.response]; iota; zeta];
              FStar.Tactics.smt ())

let extract_body_access (representative:PG.expand_name) (level:nat)
  (randomize_dh:bool) (n:name) (a:hash_algorithm) (h left right:H.handle)
  : Lemma
      (requires H.valid (H.Extract n left right))
      (ensures Access.uses (Core.extract_body randomize_dh n a h left right) (xp_allowed representative level))
  = xp_parent_separate representative n;
    extract_body_access_generic (xp_allowed representative level) randomize_dh n a h left right

let extract_access (representative:PG.expand_name) (level:nat)
  (randomize_dh:bool) (max_level:nat) (n:name) (left right:H.handle)
  : Lemma (Access.uses (Core.extract randomize_dh max_level n left right) (xp_allowed representative level))
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > max_level then ()
    else match H.algorithm h with
      | None -> ()
      | Some a -> extract_body_access representative level randomize_dh n a h left right

let expand_body_access_generic (allowed:B.request -> bool)
  (n:name) (a:hash_algorithm) (h parent:H.handle) (label args:bytes)
  : Lemma
      (requires allowed (B.Get (H.name_of parent) parent) /\
        (forall input. allowed (B.Eval input)) /\
        (forall honest value. allowed (B.Set n (Some (H.level h)) h honest {K.algorithm=Some a; K.value=value})))
      (ensures Access.uses (Core.expand_body n a h parent label args) allowed)
  = let after_parent (stored:K.tagged & bool) : Lemma
            (Access.uses
              (O.bind #B.request #B.response #C.context #H.handle
                (if n = PSK then O.Ret (C.Raw args)
                 else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
                (fun context -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label context)) (fun value ->
                  O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))))
              allowed)
            = let per_context (context:C.context) : Lemma
                (Access.uses
                  (O.Call #B.request #B.response #H.handle (B.Eval (C.ExpandInput a (fst stored).value label context)) (fun value ->
                    O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})))
                  allowed)
                = Access.call #B.request #H.handle #B.response
                    (B.Eval (C.ExpandInput a (fst stored).value label context))
                    (fun value -> O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))
                    allowed
                    (fun value -> Access.invoke #B.request #B.response
                      (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})
                      allowed) in
              FStar.Classical.forall_intro per_context;
              Access.bind #B.request #C.context #H.handle #B.response
                (if n = PSK then O.Ret (C.Raw args)
                 else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
                (fun context -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label context)) (fun value ->
                  O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})))
                allowed in
    Access.call #B.request #H.handle #B.response (B.Get (H.name_of parent) parent)
      (fun (stored:K.tagged & bool) ->
        O.bind #B.request #B.response #C.context #H.handle
          (if n = PSK then O.Ret (C.Raw args)
           else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (fun context -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label context)) (fun value ->
            O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))))
      allowed after_parent

let expand_body_access (representative:PG.expand_name) (level:nat)
  (n:name) (a:hash_algorithm) (h parent:H.handle) (label args:bytes)
  : Lemma
      (requires xp_allowed representative level (B.Get (H.name_of parent) parent) /\
        (not (PG.child representative n) || H.level h <> PG.destination_level representative level))
      (ensures Access.uses (Core.expand_body n a h parent label args) (xp_allowed representative level))
  = expand_body_access_generic (xp_allowed representative level) n a h parent label args

let expand_access (representative:PG.expand_name) (level max_level:nat)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma
      (requires not (PG.child representative n && H.level parent = level))
      (ensures Access.uses (Core.expand max_level n parent resuming args) (xp_allowed representative level))
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else (
        assert (xp_allowed representative level (B.Get (H.name_of parent) parent));
        if PG.child representative n then child_resumption representative n;
        assert (not (PG.child representative n) || H.level h <> PG.destination_level representative level);
        match H.algorithm h with
        | None -> ()
        | Some a -> expand_body_access representative level n a h parent label args
      )

let generate_access_generic (allowed:B.request -> bool) (dh:Core.dh) (group:nat)
  : Lemma
      (requires forall share exponent. allowed (B.WriteExponent share exponent))
      (ensures Access.uses (Core.generate dh group) allowed)
  = Access.sample #B.request #nat #B.response (dh.sample_exponent group) allowed;
    Access.bind #B.request #nat #nat #B.response (O.sample (dh.sample_exponent group))
      (fun exponent ->
        if dh.origin (dh.public_share group exponent) <> group then O.Fail
        else O.Call (B.WriteExponent (dh.public_share group exponent) exponent) (fun _ -> O.Ret (dh.public_share group exponent)))
      allowed

let generate_access (representative:PG.expand_name) (level:nat) (dh:Core.dh) (group:nat)
  : Lemma (Access.uses (Core.generate dh group) (xp_allowed representative level))
  = generate_access_generic (xp_allowed representative level) dh group

let combine_access_generic (allowed:B.request -> bool) (dh:Core.dh) (x y:nat)
  : Lemma
      (requires allowed (B.ReadExponent x) /\ allowed (B.ReadExponent y) /\
        (forall honest key. allowed (B.Set DH None (H.dh_handle x y) honest key)))
      (ensures Access.uses (Core.combine dh x y) allowed)
  = if dh.group x <> dh.group y then ()
    else (
      let per_exponent (exponent:option nat) : Lemma
        (Access.uses
          (match exponent with
           | None -> O.Fail #B.request #B.response #H.handle
           | Some e ->
             O.Call (B.ReadExponent y) (fun other ->
               O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                 {K.algorithm=None; K.value=dh.shared e y})))
          allowed)
        = match exponent with
          | None -> ()
          | Some e ->
            Access.call #B.request #H.handle #B.response (B.ReadExponent y)
              (fun other -> O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                {K.algorithm=None; K.value=dh.shared e y}))
              allowed
              (fun other -> Access.invoke #B.request #B.response
                (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x)) {K.algorithm=None; K.value=dh.shared e y})
                allowed) in
      Access.call #B.request #H.handle #B.response (B.ReadExponent x)
        (fun exponent -> match exponent with
         | None -> O.Fail
         | Some e -> O.Call (B.ReadExponent y) (fun other ->
             O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
               {K.algorithm=None; K.value=dh.shared e y})))
        allowed per_exponent
    )

let combine_access (representative:PG.expand_name) (level:nat) (dh:Core.dh) (x y:nat)
  : Lemma (Access.uses (Core.combine dh x y) (xp_allowed representative level))
  = combine_access_generic (xp_allowed representative level) dh x y

let implementation_access (representative:PG.expand_name) (level:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request)
  : Lemma
      (requires not (xp_selected representative level q))
      (ensures Access.uses (Core.implementation dh randomize_dh max_level q) (xp_allowed representative level))
  = match q with
    | Core.Register _ _ _ _ ->
      if PG.child representative PSK then child_resumption representative PSK
    | Core.Combine x y -> combine_access representative level dh x y
    | Core.GetOutput h -> Dep.outputs_are_leaves (H.name_of h) representative
    | Core.Extract n left right -> extract_access representative level randomize_dh max_level n left right
    | Core.Expand n parent resuming args -> expand_access representative level max_level n parent resuming args
    | Core.Generate group -> generate_access representative level dh group

let restricted_step (p:C.primitives) (policy:B.policy)
  (representative:PG.expand_name) (level:nat) (q:B.request) (state:B.state)
  : D.dist (E.result (B.response q & B.state)) =
  if xp_allowed representative level q then B.step p policy q state else D.Abort

let challenge_slots_unneeded (p:C.primitives) (policy:B.policy)
  (representative:PG.expand_name) (level:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (q:Core.request) (state:B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma
      (requires not (xp_selected representative level q))
      (ensures
        D.expect (E.run (Core.implementation dh randomize_dh max_level q) (B.step p policy) state) test ==
        D.expect (E.run (Core.implementation dh randomize_dh max_level q)
          (restricted_step p policy representative level) state) test)
  = implementation_access representative level dh randomize_dh max_level q;
    Access.run_congruence (Core.implementation dh randomize_dh max_level q)
      (xp_allowed representative level) (B.step p policy)
      (restricted_step p policy representative level) (fun _ _ _ -> ()) state test

let selected_expand_implementation (representative:PG.expand_name) (level max_level:nat)
  (n:PG.expand_name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma
      (requires PG.child representative n /\ H.level parent == level /\
        PG.destination_level representative level <= max_level)
      (ensures
        PG.xp_implementation representative level (PG.ExpandChild n parent resuming args) ==
        Core.expand max_level n parent resuming args)
  = child_resumption representative n;
    match Core.label n resuming with
    | None -> ()
    | Some label ->
      assert (H.level (H.Expand n label parent args) == PG.destination_level representative level);
      if H.valid (H.Expand n label parent args) then
        (match H.algorithm (H.Expand n label parent args) with | None | Some _ -> ())
