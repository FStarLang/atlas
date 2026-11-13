module TLS.StateInvariant

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Shape = TLS.StoreShape
module M = TLS.StoreMetadata
module I = TLS.StoreInvariant
module B = TLS.Components
module C = TLS.Crypto
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (limit:nat) (s:B.state) : prop =
  forall n. M.invariant limit (s.stores n)

let store (limit:nat) (s:B.state) (n:name)
  : Lemma (requires invariant limit s) (ensures M.invariant limit (s.stores n))
  = ()

let same_stores (limit:nat) (left right:B.state)
  : Lemma
      (requires invariant limit left /\ right.stores == left.stores)
      (ensures invariant limit right)
  = let per_store (n:name) : Lemma (M.invariant limit (right.stores n))
      = store limit left n in
    FStar.Classical.forall_intro per_store

let monotone (lower upper:nat) (s:B.state)
  : Lemma
      (requires invariant lower s /\ lower <= upper)
      (ensures invariant upper s)
  = FStar.Classical.forall_intro (fun n -> Shape.monotone lower upper (s.stores n))

let initial (limit:nat) : Lemma (invariant limit B.initial) =
  FStar.Classical.forall_intro (fun n -> M.initial_invariant limit n)

let replace (limit:nat) (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires invariant limit s /\ M.invariant limit next)
      (ensures invariant limit (B.replace s n next))
  = FStar.Classical.forall_intro (fun (other:name) ->
      if other = n then () else B.replace_frame s n other next H.ZeroSalt)

unfold let stored (limit:nat) (n:name) (h:H.handle) (s:B.state) (value:K.tagged & bool) : prop =
  H.name_of h == n /\ H.level h <= limit /\
  (fst value).algorithm == H.algorithm h /\ Shape.key_width h (fst value).value /\
  (s.stores n).keys h == Some {K.value=(fst value).value; K.honest=snd value}

let get (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (h:H.handle) (s:B.state)
  : Lemma
      (requires invariant limit s)
      (ensures D.supported (B.step p policy (B.Get n h) s)
        (Hoare.outcome (fun value next -> next == s /\ stored limit n h s value)))
  = if H.name_of h <> n then ()
    else match (s.stores n).keys h with | None | Some _ -> ()

let get_above_bound (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (h:H.handle) (s:B.state)
  : Lemma
      (requires invariant limit s /\ H.level h > limit)
      (ensures B.step p policy (B.Get n h) s == D.Abort)
  = store limit s n;
    M.bounds limit (s.stores n);
    match (s.stores n).keys h with | None | Some _ -> ()

let available (h:H.handle) (s:B.state) : prop =
  Some? ((s.stores (H.name_of h)).keys h)

let available_bounded (limit:nat) (h:H.handle) (s:B.state)
  : Lemma
      (requires invariant limit s /\ available h s)
      (ensures H.level h <= limit)
  = store limit s (H.name_of h);
    M.bounds limit (s.stores (H.name_of h));
    match (s.stores (H.name_of h)).keys h with | None | Some _ -> ()

let replaced_available (s:B.state) (n:name) (next:K.state n) (target:H.handle)
  : Lemma
      (requires I.stored_target target next)
      (ensures available target (B.replace s n next))
  = I.stored_target_present target next

unfold let set_post (limit:nat) (h:H.handle) (target:H.handle) (next:B.state) : prop =
  invariant limit next /\ H.level target <= limit /\ H.algorithm target == H.algorithm h /\ available target next

#push-options "--fuel 0 --ifuel 0"
let set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant limit s /\ H.level h <= limit)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome (set_post limit h)))
  = let ideal = policy.ideal n (H.level h) in
    store limit s n;
    M.bounds limit (s.stores n);
    M.set_invariant limit ideal (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    M.set_algorithm limit ideal (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    Shape.set_returns_bounded limit ideal (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    I.set_consistent ideal (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    let d = K.set ideal (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    D.supported_conj d
      (Hoare.outcome #H.handle (fun _ next -> M.invariant limit next))
      (Hoare.outcome #H.handle (fun target _ -> H.algorithm target == H.algorithm h));
    D.supported_conj d
      (fun x ->
        Hoare.outcome #H.handle (fun _ next -> M.invariant limit next) x /\
        Hoare.outcome #H.handle (fun target _ -> H.algorithm target == H.algorithm h) x)
      (Hoare.outcome #H.handle (fun target next -> Shape.bounded limit next /\ H.level target <= limit));
    D.supported_conj d
      (fun x ->
        (Hoare.outcome #H.handle (fun _ next -> M.invariant limit next) x /\
         Hoare.outcome #H.handle (fun target _ -> H.algorithm target == H.algorithm h) x) /\
        Hoare.outcome #H.handle (fun target next -> Shape.bounded limit next /\ H.level target <= limit) x)
      (Hoare.outcome #H.handle (fun target next -> I.consistent next /\ I.stored_target target next));
    let per_result (x:E.result (H.handle & K.state n){
        ((Hoare.outcome #H.handle (fun _ next -> M.invariant limit next) x /\
          Hoare.outcome #H.handle (fun target _ -> H.algorithm target == H.algorithm h) x) /\
         Hoare.outcome #H.handle (fun target next -> Shape.bounded limit next /\ H.level target <= limit) x) /\
        Hoare.outcome #H.handle (fun target next -> I.consistent next /\ I.stored_target target next) x})
      : Lemma (Hoare.outcome (set_post limit h) (B.lift_store s n x))
      = match x with
        | E.Win -> ()
        | E.Normal (target,next) ->
          replace limit s n next;
          replaced_available s n next target in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d
      (fun x ->
        ((Hoare.outcome #H.handle (fun _ next -> M.invariant limit next) x /\
          Hoare.outcome #H.handle (fun target _ -> H.algorithm target == H.algorithm h) x) /\
         Hoare.outcome #H.handle (fun target next -> Shape.bounded limit next /\ H.level target <= limit) x) /\
        Hoare.outcome #H.handle (fun target next -> I.consistent next /\ I.stored_target target next) x)
      (fun x -> Hoare.outcome (set_post limit h) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome (set_post limit h));
    B.set_step p policy n level h honest key s
#pop-options

let eval (p:C.primitives) (policy:B.policy) (limit:nat) (input:C.input) (s:B.state)
  : Lemma
      (requires invariant limit s)
      (ensures D.supported (B.step p policy (B.Eval input) s)
        (Hoare.outcome #secret (fun value next -> invariant limit next /\ value == C.evaluate p input)))
  = if policy.reject_collision (C.kind_of input) &&
       C.collision input (C.evaluate p input) s.crypto then ()
    else same_stores limit s {s with crypto=C.record input (C.evaluate p input) s.crypto}

let read_exponent (p:C.primitives) (policy:B.policy) (limit:nat) (x:nat) (s:B.state)
  : Lemma
      (requires invariant limit s)
      (ensures D.supported (B.step p policy (B.ReadExponent x) s)
        (Hoare.outcome #(option nat) (fun _ next -> invariant limit next)))
  = ()

let write_exponent (p:C.primitives) (policy:B.policy) (limit:nat) (x e:nat) (s:B.state)
  : Lemma
      (requires invariant limit s)
      (ensures D.supported (B.step p policy (B.WriteExponent x e) s)
        (Hoare.outcome #unit (fun _ next -> invariant limit next)))
  = B.write_exponent_step p policy x e s
