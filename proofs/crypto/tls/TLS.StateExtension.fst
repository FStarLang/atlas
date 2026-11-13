module TLS.StateExtension

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module I = TLS.StoreInvariant
module SE = TLS.StoreExtension
module S = TLS.StateInvariant
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module CA = TLS.CoreAccess
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extends (before after:B.state) : prop =
  forall n. SE.extends (before.stores n) (after.stores n)

let store (before after:B.state) (n:name)
  : Lemma (requires extends before after) (ensures SE.extends (before.stores n) (after.stores n))
  = ()

let reflexive (s:B.state) : Lemma (extends s s) =
  FStar.Classical.forall_intro (fun n -> SE.reflexive (s.stores n))

let transitive (first middle last:B.state)
  : Lemma
      (requires extends first middle /\ extends middle last)
      (ensures extends first last)
  = FStar.Classical.forall_intro (fun n ->
      store first middle n;
      store middle last n;
      SE.transitive (first.stores n) (middle.stores n) (last.stores n))

let lookup (before after:B.state) (n:name) (h:H.raw) (value:K.stored)
  : Lemma
      (requires extends before after /\ (before.stores n).keys h == Some value)
      (ensures (after.stores n).keys h == Some value)
  = store before after n;
    SE.lookup (before.stores n) (after.stores n) h value

let same_stores (before after:B.state)
  : Lemma (requires before.stores == after.stores) (ensures extends before after)
  = let per_store (n:name) : Lemma (SE.extends (before.stores n) (after.stores n))
      = SE.reflexive (before.stores n) in
    FStar.Classical.forall_intro per_store

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires SE.extends (s.stores n) next)
      (ensures extends s (B.replace s n next))
  = let per_store (other:name) : Lemma (SE.extends (s.stores other) ((B.replace s n next).stores other))
      = if other = n then () else (
          B.replace_frame s n other next H.ZeroSalt;
          SE.reflexive (s.stores other)
        ) in
    FStar.Classical.forall_intro per_store

let set (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires I.backed (s.stores n))
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> extends s next)))
  = SE.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
      level h honest key (s.stores n);
    let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
      level h honest key (s.stores n) in
    let per_result (x:E.result (H.handle & K.state n){
        Hoare.outcome #H.handle (fun _ next -> SE.extends (s.stores n) next) x}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> extends s next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d
      (Hoare.outcome #H.handle (fun _ next -> SE.extends (s.stores n) next))
      (fun x -> Hoare.outcome #H.handle (fun _ next -> extends s next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> extends s next));
    B.set_step p policy n level h honest key s

let step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ CA.allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> S.invariant limit next /\ extends s next)))
  = match q with
    | B.Get n h ->
      S.get p policy limit n h s;
      reflexive s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome (fun value next -> next == s /\ S.stored limit n h s value))
        (Hoare.outcome (fun _ next -> S.invariant limit next /\ extends s next))
    | B.Set n level h honest key ->
      S.store limit s n;
      S.set p policy limit n level h honest key s;
      set p policy n level h honest key s;
      D.supported_conj (B.step p policy q s)
        (Hoare.outcome (S.set_post limit h))
        (Hoare.outcome #H.handle (fun _ next -> extends s next));
      D.supported_mono (B.step p policy q s)
        (fun x -> Hoare.outcome (S.set_post limit h) x /\
          Hoare.outcome #H.handle (fun _ next -> extends s next) x)
        (Hoare.outcome #(B.response q) (fun _ next -> S.invariant limit next /\ extends s next))
    | B.QueryLog _ _ | B.ReadExponent _ -> reflexive s
    | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) &&
         C.collision input (C.evaluate p input) s.crypto then ()
      else (
        S.same_stores limit s {s with crypto=C.record input (C.evaluate p input) s.crypto};
        same_stores s {s with crypto=C.record input (C.evaluate p input) s.crypto}
      )
    | B.WriteExponent x e ->
      S.same_stores limit s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      same_stores s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      B.write_exponent_step p policy x e s

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (randomize_dh:bool) (max_level:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires S.invariant max_level s)
      (ensures D.supported
        (E.run (Core.implementation dh randomize_dh max_level q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> S.invariant max_level next /\ extends s next)))
  = CA.implementation dh randomize_dh max_level q;
    reflexive s;
    let law (request:B.request{CA.allowed max_level request})
      (state:B.state{S.invariant max_level state /\ extends s state}) : Lemma
      (D.supported (B.step p policy request state)
        (Hoare.outcome #(B.response request) (fun _ next -> S.invariant max_level next /\ extends s next)))
      = step p policy max_level request state;
        let per_result (x:E.result (B.response request & B.state){
            Hoare.outcome #(B.response request)
              (fun _ next -> S.invariant max_level next /\ extends state next) x}) : Lemma
          (Hoare.outcome #(B.response request)
            (fun _ next -> S.invariant max_level next /\ extends s next) x)
          = match x with | E.Win -> () | E.Normal (_,next) -> transitive s state next in
        FStar.Classical.forall_intro per_result;
        D.supported_mono (B.step p policy request state)
          (Hoare.outcome #(B.response request) (fun _ next -> S.invariant max_level next /\ extends state next))
          (Hoare.outcome #(B.response request) (fun _ next -> S.invariant max_level next /\ extends s next)) in
    Hoare.access_invariant (Core.implementation dh randomize_dh max_level q) (CA.allowed max_level)
      (B.step p policy) (fun next -> S.invariant max_level next /\ extends s next)
      (fun request state -> law request state) s;
    Hoare.sound (Core.implementation dh randomize_dh max_level q) (B.step p policy)
      (fun _ next -> S.invariant max_level next /\ extends s next) s
