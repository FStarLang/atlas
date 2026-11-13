module TLS.DirectLogs

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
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

unfold let direct (#n:name) (s:Log.log n) : prop =
  forall (entry:Log.entry n). L.mem entry s.entries ==> entry.source == entry.target

let rec no_mapping (#n:name) (level:nat) (honest:bool) (value:secret) (used:bool) (entries:list (Log.entry n))
  : Lemma (Log.find_mapping Log.NoMap level honest value used entries == None)
  = match entries with | [] -> () | _::rest -> no_mapping level honest value used rest

let put (#n:name) (s:Log.log n) (entry:Log.entry n)
  : Lemma
      (requires direct s /\ entry.source == entry.target)
      (ensures direct (Log.put entry s))
  = let per_entry (old:Log.entry n) : Lemma
      (L.mem old (Log.put entry s).entries ==> old.source == old.target)
      = Log.put_membership entry old s in
    FStar.Classical.forall_intro per_entry

let unq (#n:name) (pattern:Log.pattern) (s:Log.log n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires direct s)
      (ensures (match Log.unq pattern Log.NoMap h honest value s with
       | Log.Logged target next -> target == h /\ direct next | Log.Rejected | Log.Won -> True))
  = no_mapping (H.level h) honest value (L.mem value s.mapped) s.entries;
    put s {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value};
    match Log.collision_action pattern (H.level h) honest value s.entries with
    | Log.Allow | Log.Abort | Log.Win -> ()

let query (#n:name) (s:Log.log n) (h:H.raw) (target:H.handle)
  : Lemma
      (requires direct s /\ Log.query h s == Some target)
      (ensures h == target)
  = Log.lookup_member h s.entries;
    match Log.lookup h s.entries with | None | Some _ -> ()

let commit (#n:name) (pattern:Log.pattern) (s:K.state n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires direct s.log)
      (ensures D.supported (K.commit pattern Log.NoMap h honest value s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> direct next.log)))
  = unq pattern s.log h honest value;
    match Log.unq pattern Log.NoMap h honest value s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (pattern:Log.pattern) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires direct s.log)
      (ensures D.supported (K.set ideal pattern Log.NoMap level h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> direct next.log)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else match Log.query h s.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        K.set_fresh ideal pattern Log.NoMap level h honest key s;
        FStar.Classical.forall_intro (fun fresh -> commit pattern s h honest fresh);
        D.supported_all (uniform (L.length key.value)) (fun fresh ->
          D.supported (K.commit pattern Log.NoMap h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> direct next.log)));
        D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern Log.NoMap h honest fresh s)
          (Hoare.outcome #H.handle (fun _ (next:K.state n) -> direct next.log))
      ) else commit pattern s h honest key.value

let invariant (policy:B.policy) (s:B.state) : prop =
  forall n. policy.mapping n == Log.NoMap ==> direct (s.stores n).log

let replace (policy:B.policy) (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires invariant policy s /\ (policy.mapping n == Log.NoMap ==> direct next.log))
      (ensures invariant policy (B.replace s n next))
  = let per_store (other:name) : Lemma
      (policy.mapping other == Log.NoMap ==> direct ((B.replace s n next).stores other).log)
      = if other <> n then B.replace_frame s n other next H.ZeroSalt in
    FStar.Classical.forall_intro per_store

let set_state (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant policy s)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> invariant policy next)))
  = let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    let post = Hoare.outcome #H.handle (fun _ (next:K.state n) -> policy.mapping n == Log.NoMap ==> direct next.log) in
    if policy.mapping n = Log.NoMap then (
      set (policy.ideal n (H.level h)) (policy.pattern n) level h honest key (s.stores n);
      D.supported_mono d (Hoare.outcome #H.handle (fun _ (next:K.state n) -> direct next.log)) post
    ) else D.supported_all d post;
    let per_result (x:E.result (H.handle & K.state n){post x}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> invariant policy next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace policy s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d post (fun x -> Hoare.outcome #H.handle (fun _ next -> invariant policy next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> invariant policy next));
    B.set_step p policy n level h honest key s

let step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant policy s /\ CA.allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant policy next)))
  = match q with
    | B.Set n level h honest key ->
      set_state p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #H.handle (fun _ next -> invariant policy next))
        (Hoare.outcome #(B.response q) (fun _ next -> invariant policy next))
    | B.Get n h ->
      D.supported_all (K.get h (s.stores n))
        (fun value -> Hoare.outcome (fun _ next -> invariant policy next) (E.Normal (value,s)));
      D.supported_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (Hoare.outcome (fun _ next -> invariant policy next))
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.WriteExponent x e -> B.write_exponent_step p policy x e s

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant policy s)
      (ensures D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant policy next)))
  = CA.implementation dh randomize limit q;
    Hoare.access_invariant (Core.implementation dh randomize limit q) (CA.allowed limit) (B.step p policy)
      (invariant policy) (fun request state -> step p policy limit request state) s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (fun _ next -> invariant policy next) s

let seed (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma (requires direct s.log) (ensures direct (B.seed h value s).log)
  = put s.log {Log.source=h; Log.target=h; Log.honest=false; Log.value=value}

let seed_three (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma (direct (B.seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))).log)
  = seed h3 v3 (K.empty n);
    seed h2 v2 (B.seed h3 v3 (K.empty n));
    seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))

let initial_store (n:name) : Lemma (direct (B.initial_store n).log) =
  match n with
  | PSK -> seed_three #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512) (zeros 256) (zeros 384) (zeros 512)
  | DH -> seed_three #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512) (zeros 256) (zeros 384) (zeros 512)
  | ZERO_IKM -> seed_three #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_SALT -> seed H.ZeroSalt [false] (K.empty n)
  | _ -> ()

let initial (policy:B.policy) : Lemma (invariant policy B.initial) =
  FStar.Classical.forall_intro initial_store
