module TLS.OutputUnique

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module Dep = TLS.Dependencies
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module CA = TLS.CoreAccess
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Hoare = SSProve.Hoare
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let log_unique (#n:name) (s:Log.log n) : prop =
  forall (left right:Log.entry n).
    L.mem left s.entries /\ L.mem right s.entries /\ left.value == right.value ==> left.target == right.target

let put (#n:name) (s:Log.log n) (entry:Log.entry n)
  : Lemma
      (requires log_unique s /\
        (forall (old:Log.entry n). L.mem old s.entries /\ old.value == entry.value ==> old.target == entry.target))
      (ensures log_unique (Log.put entry s))
  = let per_pair (left right:Log.entry n) : Lemma
      (L.mem left (Log.put entry s).entries /\ L.mem right (Log.put entry s).entries /\
        left.value == right.value ==> left.target == right.target)
      = Log.put_membership entry left s;
        Log.put_membership entry right s in
    FStar.Classical.forall_intro (fun left -> FStar.Classical.forall_intro (per_pair left))

let unq (#n:name) (mapping:Log.mapping) (h:Log.named_handle n) (honest:bool) (value:secret) (s:Log.log n)
  : Lemma
      (requires log_unique s)
      (ensures (match Log.unq Log.F mapping h honest value s with
       | Log.Logged _ next -> log_unique next | Log.Rejected | Log.Won -> True))
  = Log.mapping_witness mapping (H.level h) honest value (L.mem value s.mapped) s.entries;
    match Log.find_mapping mapping (H.level h) honest value (L.mem value s.mapped) s.entries with
    | Some old -> put s {Log.source=h; Log.target=old.target; Log.honest=honest; Log.value=value}
    | None ->
      (match Log.collision_action Log.F (H.level h) honest value s.entries with
       | Log.Abort | Log.Win -> ()
       | Log.Allow ->
         let absent (old:Log.entry n) : Lemma (L.mem old s.entries /\ old.value == value ==> False)
           = if L.mem old s.entries && old.value = value then
               Log.collision_action_complete Log.F (H.level h) honest value s.entries old in
         FStar.Classical.forall_intro absent;
         put s {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value})

let commit (#n:name) (mapping:Log.mapping) (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires log_unique s.log)
      (ensures D.supported (K.commit Log.F mapping h honest value s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> log_unique next.log)))
  = unq mapping h honest value s.log;
    match Log.unq Log.F mapping h honest value s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (mapping:Log.mapping) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires log_unique s.log)
      (ensures D.supported (K.set ideal Log.F mapping level h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> log_unique next.log)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else match Log.query h s.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        K.set_fresh ideal Log.F mapping level h honest key s;
        FStar.Classical.forall_intro (fun fresh -> commit mapping h honest fresh s);
        D.supported_all (uniform (L.length key.value)) (fun fresh ->
          D.supported (K.commit Log.F mapping h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> log_unique next.log)));
        D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit Log.F mapping h honest fresh s)
          (Hoare.outcome #H.handle (fun _ (next:K.state n) -> log_unique next.log))
      ) else commit mapping h honest key.value s

let invariant (s:B.state) : prop = forall n. Dep.is_output n ==> log_unique (s.stores n).log
let policy (p:B.policy) : prop = forall n. Dep.is_output n ==> p.pattern n == Log.F

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires invariant s /\ (Dep.is_output n ==> log_unique next.log))
      (ensures invariant (B.replace s n next))
  = let per_store (other:name) : Lemma
      (Dep.is_output other ==> log_unique ((B.replace s n next).stores other).log)
      = if other <> n then B.replace_frame s n other next H.ZeroSalt in
    FStar.Classical.forall_intro per_store

let set_state (p:C.primitives) (pol:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant s /\ policy pol)
      (ensures D.supported (B.step p pol (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> invariant next)))
  = let d = K.set (pol.ideal n (H.level h)) (pol.pattern n) (pol.mapping n) level h honest key (s.stores n) in
    let post = Hoare.outcome #H.handle (fun _ (next:K.state n) -> Dep.is_output n ==> log_unique next.log) in
    if Dep.is_output n then (
      set (pol.ideal n (H.level h)) (pol.mapping n) level h honest key (s.stores n);
      D.supported_mono d (Hoare.outcome #H.handle (fun _ (next:K.state n) -> log_unique next.log)) post
    ) else D.supported_all d post;
    let per_result (x:E.result (H.handle & K.state n){post x}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> invariant next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d post (fun x -> Hoare.outcome #H.handle (fun _ next -> invariant next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> invariant next));
    B.set_step p pol n level h honest key s

let step (p:C.primitives) (pol:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant s /\ policy pol /\ CA.allowed limit q)
      (ensures D.supported (B.step p pol q s)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant next)))
  = match q with
    | B.Set n level h honest key ->
      set_state p pol n level h honest key s;
      D.supported_mono (B.step p pol q s)
        (Hoare.outcome #H.handle (fun _ next -> invariant next))
        (Hoare.outcome #(B.response q) (fun _ next -> invariant next))
    | B.Get n h ->
      D.supported_all (K.get h (s.stores n))
        (fun value -> Hoare.outcome (fun _ next -> invariant next) (E.Normal (value,s)));
      D.supported_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (Hoare.outcome (fun _ next -> invariant next))
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      if pol.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.WriteExponent x e -> B.write_exponent_step p pol x e s

let core (p:C.primitives) (pol:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant s /\ policy pol)
      (ensures D.supported (E.run (Core.implementation dh randomize limit q) (B.step p pol) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant next)))
  = CA.implementation dh randomize limit q;
    Hoare.access_invariant (Core.implementation dh randomize limit q) (CA.allowed limit) (B.step p pol)
      invariant (fun request state -> step p pol limit request state) s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p pol) (fun _ next -> invariant next) s

let initial () : Lemma (invariant B.initial) =
  let per_name (n:name) : Lemma (Dep.is_output n ==> log_unique (B.initial_store n).log)
    = match n with
      | EEM | CET | BINDER | SHT | CHT | CAT | SAT | EAM -> ()
      | _ -> () in
  FStar.Classical.forall_intro per_name

let initialized (#a:Type0) (p:C.primitives) (pol:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (requires policy pol)
      (ensures D.supported (E.run adversary (fun q state -> E.run (Core.implementation dh randomize limit q)
        (B.step p pol) state) B.initial) (Hoare.outcome #a (fun _ next -> invariant next)))
  = initial ();
    let handler = fun q state -> E.run (Core.implementation dh randomize limit q) (B.step p pol) state in
    Hoare.invariant adversary handler invariant (fun q state -> core p pol dh randomize limit q state) B.initial;
    Hoare.sound adversary handler (fun _ next -> invariant next) B.initial

let keys_unique (#n:name) (s:K.state n) (left right:H.raw) (value:secret) (honest_left honest_right:bool)
  : Lemma
      (requires I.backed s /\ log_unique s.log /\
        s.keys left == Some {K.value=value; K.honest=honest_left} /\
        s.keys right == Some {K.value=value; K.honest=honest_right})
      (ensures left == right)
  = Log.lookup_member left s.log.entries;
    Log.lookup_member right s.log.entries;
    match Log.lookup left s.log.entries,Log.lookup right s.log.entries with
    | Some _,Some _ -> ()
    | _ -> ()
