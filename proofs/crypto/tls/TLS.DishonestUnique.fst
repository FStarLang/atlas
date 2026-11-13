module TLS.DishonestUnique

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module B = TLS.Components
module C = TLS.Crypto
module S = TLS.StateInvariant
module CA = TLS.CoreAccess
module Core = TLS.Core
module Once = TLS.OnceMapping
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Hoare = SSProve.Hoare
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let complete (#n:name) (s:K.state n) (h:Log.named_handle n) (value:secret) (old:Log.entry n)
  : Lemma
      (requires I.consistent s /\ L.mem old s.log.entries /\ not old.honest /\ old.value == value)
      (ensures Some? (Log.find_mapping Log.Unlimited (H.level h) false value (L.mem value s.log.mapped) s.log.entries))
  = assert (I.entry_consistent s old);
    Log.lookup_member old.target s.log.entries;
    match Log.lookup old.target s.log.entries with
    | None -> ()
    | Some canonical ->
      Once.find_complete Log.Unlimited (H.level h) false value (L.mem value s.log.mapped) s.log.entries canonical

let unlimited (#n:name) (pattern:Log.pattern) (s:K.state n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires I.consistent s /\ Log.dishonest_unique s.log)
      (ensures (match Log.unq pattern Log.Unlimited h honest value s.log with
       | Log.Logged _ next -> Log.dishonest_unique next
       | Log.Rejected | Log.Won -> True))
  = Log.mapping_witness Log.Unlimited (H.level h) honest value (L.mem value s.log.mapped) s.log.entries;
    match Log.find_mapping Log.Unlimited (H.level h) honest value (L.mem value s.log.mapped) s.log.entries with
    | Some old ->
      Log.put_dishonest_unique s.log {Log.source=h; Log.target=old.target; Log.honest=honest; Log.value=value}
    | None ->
      let per_old (old:Log.entry n) : Lemma
        (L.mem old s.log.entries /\ not honest /\ not old.honest /\ old.value == value ==> False)
        = if L.mem old s.log.entries && not honest && not old.honest && old.value = value then complete s h value old in
      FStar.Classical.forall_intro per_old;
      Log.put_dishonest_unique s.log {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value};
      (match Log.collision_action pattern (H.level h) honest value s.log.entries with
       | Log.Allow | Log.Abort | Log.Win -> ())

let safe (pattern:Log.pattern) (mapping:Log.mapping) : bool =
  pattern = Log.D || pattern = Log.R || pattern = Log.F || mapping = Log.Unlimited

let commit (#n:name) (pattern:Log.pattern) (mapping:Log.mapping)
  (s:K.state n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires I.consistent s /\ Log.dishonest_unique s.log /\ safe pattern mapping)
      (ensures D.supported (K.commit pattern mapping h honest value s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log)))
  = if mapping = Log.Unlimited then unlimited pattern s h honest value
    else Log.unq_preserves_dishonest_unique pattern mapping h honest value s.log;
    match Log.unq pattern mapping h honest value s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (pattern:Log.pattern) (mapping:Log.mapping) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires I.consistent s /\ Log.dishonest_unique s.log /\ safe pattern mapping)
      (ensures D.supported (K.set ideal pattern mapping level h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else match Log.query h s.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        K.set_fresh ideal pattern mapping level h honest key s;
        let per_value (fresh:secret) : Lemma
          (D.supported (K.commit pattern mapping h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log)))
          = commit pattern mapping s h honest fresh in
        FStar.Classical.forall_intro per_value;
        D.supported_all (uniform (L.length key.value)) (fun fresh ->
          D.supported (K.commit pattern mapping h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log)));
        D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern mapping h honest fresh s)
          (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log))
      ) else commit pattern mapping s h honest key.value

let unique (s:B.state) : prop = forall n. Log.dishonest_unique (s.stores n).log

let safe_policy (policy:B.policy) : prop = forall n. safe (policy.pattern n) (policy.mapping n)

let invariant (limit:nat) (s:B.state) : prop = S.invariant limit s /\ unique s

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires unique s /\ Log.dishonest_unique next.log)
      (ensures unique (B.replace s n next))
  = let per_store (other:name) : Lemma (Log.dishonest_unique ((B.replace s n next).stores other).log)
      = if other <> n then B.replace_frame s n other next H.ZeroSalt in
    FStar.Classical.forall_intro per_store

let set_state (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant limit s /\ safe_policy policy)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> unique next)))
  = S.store limit s n;
    set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    let per_result (x:E.result (H.handle & K.state n){
        Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log) x}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> unique next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d
      (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.dishonest_unique next.log))
      (fun x -> Hoare.outcome #H.handle (fun _ next -> unique next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> unique next));
    B.set_step p policy n level h honest key s

let same_stores (limit:nat) (before after:B.state)
  : Lemma
      (requires invariant limit before /\ before.stores == after.stores)
      (ensures invariant limit after)
  = S.same_stores limit before after

let step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant limit s /\ safe_policy policy /\ CA.allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant limit next)))
  = match q with
    | B.Set n level h honest key ->
      S.set p policy limit n level h honest key s;
      set_state p policy limit n level h honest key s;
      D.supported_conj (B.step p policy q s) (Hoare.outcome (S.set_post limit h))
        (Hoare.outcome #H.handle (fun _ next -> unique next));
      D.supported_mono (B.step p policy q s)
        (fun x -> Hoare.outcome (S.set_post limit h) x /\ Hoare.outcome #H.handle (fun _ next -> unique next) x)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant limit next))
    | B.Get n h ->
      S.get p policy limit n h s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome (fun value next -> next == s /\ S.stored limit n h s value))
        (Hoare.outcome (fun _ next -> invariant limit next))
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then ()
      else same_stores limit s {s with crypto=C.record input (C.evaluate p input) s.crypto}
    | B.WriteExponent x e ->
      same_stores limit s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      B.write_exponent_step p policy x e s

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant limit s /\ safe_policy policy)
      (ensures D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant limit next)))
  = CA.implementation dh randomize limit q;
    Hoare.access_invariant (Core.implementation dh randomize limit q) (CA.allowed limit) (B.step p policy)
      (invariant limit) (fun request state -> step p policy limit request state) s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (fun _ next -> invariant limit next) s

let seed (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma
      (requires Log.dishonest_unique s.log /\
        (forall (entry:Log.entry n). L.mem entry s.log.entries /\ not entry.honest /\ entry.value == value ==> entry.target == h))
      (ensures Log.dishonest_unique (B.seed h value s).log)
  = Log.put_dishonest_unique s.log {Log.source=h; Log.target=h; Log.honest=false; Log.value=value}

let seed_three (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma
      (requires v1 <> v2 /\ v1 <> v3 /\ v2 <> v3)
      (ensures Log.dishonest_unique (B.seed h3 v3 (B.seed h2 v2 (B.seed h1 v1 (K.empty n)))).log)
  = let first = B.seed h1 v1 (K.empty n) in
    let second = B.seed h2 v2 first in
    seed h1 v1 (K.empty n);
    seed h2 v2 first;
    let per_entry (entry:Log.entry n) : Lemma
      (L.mem entry second.log.entries ==> entry.value == v1 \/ entry.value == v2)
      = Log.put_membership {Log.source=h2; Log.target=h2; Log.honest=false; Log.value=v2} entry first.log;
        Log.put_membership {Log.source=h1; Log.target=h1; Log.honest=false; Log.value=v1} entry (K.empty n).log in
    FStar.Classical.forall_intro per_entry;
    seed h3 v3 second

let initial_store (n:name) : Lemma (Log.dishonest_unique (B.initial_store n).log) =
  match n with
  | PSK -> seed_three #n (H.NoPSK SHA512) (H.NoPSK SHA384) (H.NoPSK SHA256) (zeros 512) (zeros 384) (zeros 256)
  | DH -> seed_three #n (H.NoDH SHA512) (H.NoDH SHA384) (H.NoDH SHA256) (zeros 512) (zeros 384) (zeros 256)
  | ZERO_IKM -> seed_three #n (H.ZeroIKM SHA512) (H.ZeroIKM SHA384) (H.ZeroIKM SHA256) (zeros 512) (zeros 384) (zeros 256)
  | ZERO_SALT -> seed H.ZeroSalt [false] (K.empty n)
  | _ -> ()

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (requires safe_policy policy)
      (ensures D.supported (E.run adversary (fun q state -> E.run (Core.implementation dh randomize limit q)
        (B.step p policy) state) B.initial) (Hoare.outcome #a (fun _ next -> invariant limit next)))
  = S.initial limit;
    FStar.Classical.forall_intro initial_store;
    let handler = fun q state -> E.run (Core.implementation dh randomize limit q) (B.step p policy) state in
    Hoare.invariant adversary handler (invariant limit) (fun q state -> core p policy dh randomize limit q state) B.initial;
    Hoare.sound adversary handler (fun _ next -> invariant limit next) B.initial
