module TLS.CoreWrites

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Domain = TLS.MappingDomain
module Primitive = TLS.PrimitiveAccess
module Access = SSProve.Access
module Hoare = SSProve.Hoare
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Log = TLS.Log

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (original:Core.request) (q:B.request) : bool =
  match q with
  | B.Set _ _ h _ _ -> Domain.created original h
  | B.Unique _ _ _ _ -> false
  | _ -> true

let access (dh:Core.dh) (randomize:bool) (limit:nat) (q:Core.request)
  : Lemma (Access.uses (Core.implementation dh randomize limit q) (allowed q))
  = match q with
    | Core.Register _ _ _ _ | Core.GetOutput _ -> ()
    | Core.Generate group -> Primitive.generate_access_generic (allowed q) dh group
    | Core.Combine x y -> Primitive.combine_access_generic (allowed q) dh x y
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match H.algorithm h with
        | None -> ()
        | Some a -> Primitive.extract_body_access_generic (allowed q) randomize n a h left right)
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let h = H.Expand n label parent args in
         if not (H.valid h) || H.level h > limit then ()
         else (match H.algorithm h with
           | None -> ()
           | Some a -> Primitive.expand_body_access_generic (allowed q) n a h parent label args))

let private_reads (q:B.request) : bool =
  match q with
  | B.Get n _ | B.QueryLog n _ -> not (TLS.Dependencies.is_output n)
  | B.Unique _ _ _ _ -> false
  | _ -> true

let parents_private (h:H.handle)
  : Lemma
      (match h with
       | H.Extract _ left right ->
         not (TLS.Dependencies.is_output (H.name_of left)) /\ not (TLS.Dependencies.is_output (H.name_of right))
       | H.Expand _ _ parent _ -> not (TLS.Dependencies.is_output (H.name_of parent))
       | _ -> True)
  = match h with
    | H.Extract _ left right ->
      if TLS.Dependencies.is_output (H.name_of left) then H.output_cannot_be_parent left h;
      if TLS.Dependencies.is_output (H.name_of right) then H.output_cannot_be_parent right h
    | H.Expand _ _ parent _ ->
      if TLS.Dependencies.is_output (H.name_of parent) then H.output_cannot_be_parent parent h
    | _ -> ()

let no_output_reads (dh:Core.dh) (randomize:bool) (limit:nat) (q:Core.request{not (Core.GetOutput? q)})
  : Lemma (Access.uses (Core.implementation dh randomize limit q) private_reads)
  = match q with
    | Core.Register _ _ _ _ | Core.GetOutput _ -> ()
    | Core.Generate group -> Primitive.generate_access_generic private_reads dh group
    | Core.Combine x y -> Primitive.combine_access_generic private_reads dh x y
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match H.algorithm h with
        | None -> ()
        | Some a ->
          parents_private h;
          Primitive.extract_body_access_generic private_reads randomize n a h left right)
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let h = H.Expand n label parent args in
         if not (H.valid h) || H.level h > limit then ()
         else (match H.algorithm h with
           | None -> ()
           | Some a ->
             parents_private h;
             Primitive.expand_body_access_generic private_reads n a h parent label args))

let born (q:Core.request) (before after:B.state) : prop =
  forall (n:name) (h:H.handle).
    Some? ((after.stores n).keys h) ==> Some? ((before.stores n).keys h) \/ Domain.created q h

let store_born (#n:name) (q:Core.request) (before after:K.state n) : prop =
  forall (h:H.handle). Some? (after.keys h) ==> Some? (before.keys h) \/ Domain.created q h

let reflexive (q:Core.request) (s:B.state) : Lemma (born q s s) = ()

let transitive (q:Core.request) (before middle after:B.state)
  : Lemma
      (requires born q before middle /\ born q middle after)
      (ensures born q before after)
  = ()

let commit (#n:name) (q:Core.request) (pattern:Log.pattern) (mapping:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:TLS.Secrets.secret) (s:K.state n)
  : Lemma
      (requires Domain.created q h)
      (ensures D.supported (K.commit pattern mapping h honest value s)
        (Hoare.outcome #H.handle (fun _ next -> store_born q s next)))
  = match Log.unq pattern mapping h honest value s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      let per_handle (other:H.handle) : Lemma
        (Some? ((K.install s h target honest value log).keys other) ==> Some? (s.keys other) \/ Domain.created q other)
        = if target = h then (if other = h then () else ()) in
      FStar.Classical.forall_intro per_handle

let set (#n:name) (q:Core.request) (ideal:bool) (pattern:Log.pattern) (mapping:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires Domain.created q h)
      (ensures D.supported (K.set ideal pattern mapping level h honest key s)
        (Hoare.outcome #H.handle (fun _ next -> store_born q s next)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else match Log.query h s.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        K.set_fresh ideal pattern mapping level h honest key s;
        FStar.Classical.forall_intro (fun fresh -> commit q pattern mapping h honest fresh s);
        D.supported_all (TLS.Secrets.uniform (FStar.List.Tot.length key.K.value)) (fun fresh ->
          D.supported (K.commit pattern mapping h honest fresh s)
            (Hoare.outcome #H.handle (fun _ next -> store_born q s next)));
        D.supported_bind (TLS.Secrets.uniform (FStar.List.Tot.length key.K.value))
          (fun fresh -> K.commit pattern mapping h honest fresh s)
          (Hoare.outcome #H.handle (fun _ next -> store_born q s next))
      ) else commit q pattern mapping h honest key.K.value s

let replace (q:Core.request) (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires store_born q (s.stores n) next)
      (ensures born q s (B.replace s n next))
  = let per_key (other:name) (h:H.handle) : Lemma
      (Some? (((B.replace s n next).stores other).keys h) ==>
        Some? ((s.stores other).keys h) \/ Domain.created q h)
      = if other <> n then B.replace_frame s n other next h in
    FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (per_key n))

let step (p:C.primitives) (policy:B.policy) (original:Core.request) (q:B.request) (s:B.state)
  : Lemma
      (requires allowed original q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> born original s next)))
  = match q with
    | B.Set n level h honest key ->
      set original (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
      let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
      let per_result (x:E.result (H.handle & K.state n){
          Hoare.outcome (fun _ next -> store_born original (s.stores n) next) x}) : Lemma
        (Hoare.outcome #H.handle (fun _ next -> born original s next) (B.lift_store s n x))
        = match x with | E.Win -> () | E.Normal (_,next) -> replace original s n next in
      FStar.Classical.forall_intro per_result;
      D.supported_mono d (Hoare.outcome (fun _ next -> store_born original (s.stores n) next))
        (fun x -> Hoare.outcome #H.handle (fun _ next -> born original s next) (B.lift_store s n x));
      D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> born original s next));
      B.set_step p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #H.handle (fun _ next -> born original s next))
        (Hoare.outcome #(B.response q) (fun _ next -> born original s next))
    | B.Get n h ->
      reflexive original s;
      D.supported_all (K.get h (s.stores n))
        (fun value -> Hoare.outcome #(K.tagged & bool) (fun _ next -> born original s next) (E.Normal (value,s)));
      D.supported_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (Hoare.outcome #(K.tagged & bool) (fun _ next -> born original s next))
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.WriteExponent x e -> B.write_exponent_step p policy x e s
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat) (q:Core.request) (s:B.state)
  : Lemma
      (D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> born q s next)))
  = access dh randomize limit q;
    reflexive q s;
    let law (request:B.request{allowed q request}) (current:B.state{born q s current}) : Lemma
      (D.supported (B.step p policy request current) (Hoare.outcome (fun _ next -> born q s next)))
      = step p policy q request current;
        let per_result (x:E.result (B.response request & B.state){
            Hoare.outcome (fun _ next -> born q current next) x}) : Lemma
          (Hoare.outcome (fun _ next -> born q s next) x)
          = match x with | E.Win -> () | E.Normal (_,next) -> transitive q s current next in
        FStar.Classical.forall_intro per_result;
        D.supported_mono (B.step p policy request current)
          (Hoare.outcome (fun _ next -> born q current next)) (Hoare.outcome (fun _ next -> born q s next)) in
    Hoare.access_invariant (Core.implementation dh randomize limit q) (allowed q) (B.step p policy)
      (born q s) law s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (fun _ next -> born q s next) s
