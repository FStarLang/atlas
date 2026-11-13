module TLS.LogExtension

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module SE = TLS.StoreExtension
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module CA = TLS.CoreAccess
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extends (before after:B.state) : prop =
  forall n. SE.log_extends (before.stores n) (after.stores n)

let reflexive (s:B.state) : Lemma (extends s s) =
  FStar.Classical.forall_intro (fun n -> SE.log_reflexive (s.stores n))

let transitive (first middle last:B.state)
  : Lemma
      (requires extends first middle /\ extends middle last)
      (ensures extends first last)
  = let per_store (n:name) : Lemma (SE.log_extends (first.stores n) (last.stores n))
      = let per_entry (h:H.raw) (entry:Log.entry n) : Lemma
          (Log.lookup h (first.stores n).log.entries == Some entry ==>
            Log.lookup h (last.stores n).log.entries == Some entry)
          = () in
        FStar.Classical.forall_intro (fun h -> FStar.Classical.forall_intro (per_entry h)) in
    FStar.Classical.forall_intro per_store

let query (before after:B.state) (n:name) (h:H.raw) (target:H.handle)
  : Lemma
      (requires extends before after /\ Log.query h (before.stores n).log == Some target)
      (ensures Log.query h (after.stores n).log == Some target)
  = SE.log_query (before.stores n) (after.stores n) h target

let same_stores (before after:B.state)
  : Lemma (requires before.stores == after.stores) (ensures extends before after)
  = reflexive before

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires SE.log_extends (s.stores n) next)
      (ensures extends s (B.replace s n next))
  = let per_store (other:name) : Lemma
      (SE.log_extends (s.stores other) ((B.replace s n next).stores other))
      = if other <> n then (
          B.replace_frame s n other next H.ZeroSalt;
          SE.log_reflexive (s.stores other)
        ) in
    FStar.Classical.forall_intro per_store

let set (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> extends s next)))
  = SE.set_log (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    let per_result (x:E.result (H.handle & K.state n){
        match x with | E.Win -> True | E.Normal (_,next) -> SE.log_extends (s.stores n) next}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> extends s next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d
      (fun x -> match x with | E.Win -> True | E.Normal (_,next) -> SE.log_extends (s.stores n) next)
      (fun x -> Hoare.outcome #H.handle (fun _ next -> extends s next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> extends s next));
    B.set_step p policy n level h honest key s

let step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires CA.allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> extends s next)))
  = match q with
    | B.Set n level h honest key ->
      set p policy n level h honest key s;
      D.supported_mono (B.step p policy q s) (Hoare.outcome #H.handle (fun _ next -> extends s next))
        (Hoare.outcome #(B.response q) (fun _ next -> extends s next))
    | B.Get n h ->
      reflexive s;
      D.supported_all (K.get h (s.stores n)) (fun value -> Hoare.outcome (fun _ next -> extends s next) (E.Normal (value,s)));
      D.supported_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (Hoare.outcome (fun _ next -> extends s next))
    | B.QueryLog _ _ | B.ReadExponent _ -> reflexive s
    | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then ()
      else same_stores s {s with crypto=C.record input (C.evaluate p input) s.crypto}
    | B.WriteExponent x e ->
      same_stores s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      B.write_exponent_step p policy x e s

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> extends s next)))
  = CA.implementation dh randomize limit q;
    reflexive s;
    let law (request:B.request{CA.allowed limit request}) (state:B.state{extends s state}) : Lemma
      (D.supported (B.step p policy request state)
        (Hoare.outcome #(B.response request) (fun _ next -> extends s next)))
      = step p policy limit request state;
        let per_result (x:E.result (B.response request & B.state){
            Hoare.outcome #(B.response request) (fun _ next -> extends state next) x}) : Lemma
          (Hoare.outcome #(B.response request) (fun _ next -> extends s next) x)
          = match x with | E.Win -> () | E.Normal (_,next) -> transitive s state next in
        FStar.Classical.forall_intro per_result;
        D.supported_mono (B.step p policy request state)
          (Hoare.outcome #(B.response request) (fun _ next -> extends state next))
          (Hoare.outcome #(B.response request) (fun _ next -> extends s next)) in
    Hoare.access_invariant (Core.implementation dh randomize limit q) (CA.allowed limit) (B.step p policy)
      (extends s) (fun request state -> law request state) s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (fun _ next -> extends s next) s
