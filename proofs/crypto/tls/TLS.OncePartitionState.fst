module TLS.OncePartitionState

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module S = TLS.StateInvariant
module Once = TLS.OnceMapping
module Part = TLS.OncePartition
module CA = TLS.CoreAccess
module Core = TLS.Core
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let partition (s:B.state) : prop = Part.partition (s.stores PSK).log
let base (limit:nat) (s:B.state) : prop = S.invariant limit s /\ partition s
let invariant (limit:nat) (s:B.state) : prop = base limit s /\ Once.state_invariant s

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires partition s /\ (n == PSK ==> Part.partition next.log))
      (ensures partition (B.replace s n next))
  = if n <> PSK then B.replace_frame s n PSK next H.ZeroSalt

let set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant limit s /\ policy.mapping PSK == Log.Once)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> partition next)))
  = let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    let post = Hoare.outcome #H.handle (fun _ (next:K.state n) -> n == PSK ==> Part.partition next.log) in
    if n = PSK then (
      S.store limit s n;
      Part.set (policy.ideal n (H.level h)) (policy.pattern n) level h honest key (s.stores n);
      D.supported_mono d (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Part.partition next.log)) post
    ) else D.supported_all d post;
    let per_result (x:E.result (H.handle & K.state n){post x}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> partition next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d post (fun x -> Hoare.outcome #H.handle (fun _ next -> partition next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> partition next));
    B.set_step p policy n level h honest key s

let same_stores (limit:nat) (before after:B.state)
  : Lemma
      (requires base limit before /\ before.stores == after.stores)
      (ensures base limit after)
  = S.same_stores limit before after

let step_base (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant limit s /\ policy.mapping PSK == Log.Once /\ CA.allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> base limit next)))
  = match q with
    | B.Set n level h honest key ->
      S.set p policy limit n level h honest key s;
      set p policy limit n level h honest key s;
      D.supported_conj (B.step p policy q s) (Hoare.outcome (S.set_post limit h))
        (Hoare.outcome #H.handle (fun _ next -> partition next));
      D.supported_mono (B.step p policy q s)
        (fun x -> Hoare.outcome (S.set_post limit h) x /\ Hoare.outcome #H.handle (fun _ next -> partition next) x)
        (Hoare.outcome #(B.response q) (fun _ next -> base limit next))
    | B.Get n h ->
      S.get p policy limit n h s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome (fun value next -> next == s /\ S.stored limit n h s value))
        (Hoare.outcome (fun _ next -> base limit next))
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then ()
      else same_stores limit s {s with crypto=C.record input (C.evaluate p input) s.crypto}
    | B.WriteExponent x e ->
      same_stores limit s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      B.write_exponent_step p policy x e s

let step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant limit s /\ policy.mapping PSK == Log.Once /\ CA.allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant limit next)))
  = step_base p policy limit q s;
    Once.step p policy q s;
    D.supported_conj (B.step p policy q s)
      (Hoare.outcome #(B.response q) (fun _ next -> base limit next))
      (Hoare.outcome #(B.response q) (fun _ next -> Once.state_invariant next));
    D.supported_mono (B.step p policy q s)
      (fun x -> Hoare.outcome #(B.response q) (fun _ next -> base limit next) x /\
        Hoare.outcome #(B.response q) (fun _ next -> Once.state_invariant next) x)
      (Hoare.outcome #(B.response q) (fun _ next -> invariant limit next))

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant limit s /\ policy.mapping PSK == Log.Once)
      (ensures D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant limit next)))
  = CA.implementation dh randomize limit q;
    Hoare.access_invariant (Core.implementation dh randomize limit q) (CA.allowed limit) (B.step p policy)
      (invariant limit) (fun request state -> step p policy limit request state) s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (fun _ next -> invariant limit next) s

let initial (limit:nat) : Lemma (invariant limit B.initial) =
  S.initial limit;
  Once.initial ();
  Once.seed_zero (K.empty PSK) (H.NoPSK SHA512) (zeros 512);
  Once.seed_zero (B.seed (H.NoPSK SHA512) (zeros 512) (K.empty PSK)) (H.NoPSK SHA384) (zeros 384);
  Once.seed_zero (B.seed (H.NoPSK SHA384) (zeros 384)
    (B.seed (H.NoPSK SHA512) (zeros 512) (K.empty PSK))) (H.NoPSK SHA256) (zeros 256)

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (requires policy.mapping PSK == Log.Once)
      (ensures D.supported (E.run adversary (fun q state -> E.run (Core.implementation dh randomize limit q)
        (B.step p policy) state) B.initial) (Hoare.outcome #a (fun _ next -> invariant limit next)))
  = initial limit;
    let handler = fun q state -> E.run (Core.implementation dh randomize limit q) (B.step p policy) state in
    Hoare.invariant adversary handler (invariant limit) (fun q state -> core p policy dh randomize limit q state) B.initial;
    Hoare.sound adversary handler (fun _ next -> invariant limit next) B.initial
