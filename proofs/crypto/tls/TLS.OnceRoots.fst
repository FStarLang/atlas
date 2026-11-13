module TLS.OnceRoots

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module Once = TLS.OnceMapping
module RC = TLS.RegistrationCollision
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

let level_witness (#n:name) (root:bool) (s:Log.log n) (value:secret) : prop =
  exists (entry:Log.entry n).
    L.mem entry s.entries /\ (H.level entry.source = 0) == root /\ not entry.honest /\ entry.value == value

let witness (#n:name) (s:Log.log n) (value:secret) : prop =
  level_witness true s value /\ level_witness false s value

let invariant (#n:name) (s:Log.log n) : prop =
  forall value. L.mem value s.mapped ==> witness s value

let rec absent_source (#n:name) (h:H.raw) (entries:list (Log.entry n)) (entry:Log.entry n)
  : Lemma
      (requires Log.lookup h entries == None /\ L.mem entry entries)
      (ensures entry.source <> h)
  = match entries with
    | [] -> ()
    | old::rest -> if entry <> old then absent_source h rest entry

let put_witness (#n:name) (s:Log.log n) (entry:Log.entry n) (value:secret)
  : Lemma
      (requires Log.query entry.source s == None /\ witness s value)
      (ensures witness (Log.put entry s) value)
  = Log.query_none entry.source s;
    let per_old (old:Log.entry n) : Lemma
      (L.mem old s.entries ==> L.mem old (Log.put entry s).entries)
      = if L.mem old s.entries then (
          absent_source entry.source s.entries old;
          Log.put_membership entry old s
        ) in
    FStar.Classical.forall_intro per_old

let put (#n:name) (s:Log.log n) (entry:Log.entry n) (flags:list secret)
  : Lemma
      (requires invariant s /\ Log.query entry.source s == None /\
        (flags == s.mapped \/ (flags == entry.value::s.mapped /\ witness (Log.put entry s) entry.value)))
      (ensures invariant {(Log.put entry s) with mapped=flags})
  = let per_value (value:secret) : Lemma
      (L.mem value flags ==> witness (Log.put entry s) value)
      = if L.mem value flags then (
          if L.mem value s.mapped then put_witness s entry value
        ) in
    FStar.Classical.forall_intro per_value

let rec eligible (#n:name) (level:nat) (honest:bool) (value:secret) (used:bool) (entries:list (Log.entry n))
  : Lemma
      (match Log.find_mapping Log.Once level honest value used entries with
       | None -> True
       | Some entry -> Log.maps Log.Once level honest (H.level entry.source) entry.honest used)
  = match entries with
    | [] -> ()
    | entry::rest ->
      if entry.value = value && entry.source = entry.target &&
         Log.maps Log.Once level honest (H.level entry.source) entry.honest used then ()
      else eligible level honest value used rest

let unq (#n:name) (pattern:Log.pattern) (s:Log.log n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires invariant s /\ Log.query h s == None)
      (ensures (match Log.unq pattern Log.Once h honest value s with
       | Log.Logged _ next -> invariant next
       | Log.Rejected | Log.Won -> True))
  = eligible (H.level h) honest value (L.mem value s.mapped) s.entries;
    Log.mapping_witness Log.Once (H.level h) honest value (L.mem value s.mapped) s.entries;
    match Log.find_mapping Log.Once (H.level h) honest value (L.mem value s.mapped) s.entries with
    | Some old ->
      let entry = {Log.source=h; Log.target=old.target; Log.honest=honest; Log.value=value} in
      Log.query_none h s;
      absent_source h s.entries old;
      Log.put_membership entry entry s;
      Log.put_membership entry old s;
      assert (witness (Log.put entry s) value);
      put s entry (value::s.mapped)
    | None ->
      match Log.collision_action pattern (H.level h) honest value s.entries with
      | Log.Abort | Log.Win -> ()
      | Log.Allow -> put s {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value} s.mapped

let commit (#n:name) (pattern:Log.pattern) (s:K.state n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires invariant s.log /\ Log.query h s.log == None)
      (ensures D.supported (K.commit pattern Log.Once h honest value s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)))
  = unq pattern s.log h honest value;
    match Log.unq pattern Log.Once h honest value s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (pattern:Log.pattern) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires invariant s.log)
      (ensures D.supported (K.set ideal pattern Log.Once level h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else (
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          K.set_fresh ideal pattern Log.Once level h honest key s;
          let per_value (fresh:secret) : Lemma
            (D.supported (K.commit pattern Log.Once h honest fresh s)
              (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)))
            = commit pattern s h honest fresh in
          FStar.Classical.forall_intro per_value;
          D.supported_all (uniform (L.length key.value)) (fun fresh ->
            D.supported (K.commit pattern Log.Once h honest fresh s)
              (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern Log.Once h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log))
        ) else commit pattern s h honest key.value
    )

let state_invariant (s:B.state) : prop = invariant (s.stores PSK).log

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires state_invariant s /\ (n == PSK ==> invariant next.log))
      (ensures state_invariant (B.replace s n next))
  = if n = PSK then () else B.replace_frame s n PSK next H.ZeroSalt

let set_state (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires state_invariant s /\ policy.mapping PSK == Log.Once)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> state_invariant next)))
  = let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
      level h honest key (s.stores n) in
    let local () : Lemma
      (D.supported d (Hoare.outcome #H.handle (fun _ (next:K.state n) -> n == PSK ==> invariant next.log)))
      = if n = PSK then (
          set (policy.ideal n (H.level h)) (policy.pattern n) level h honest key (s.stores n);
          D.supported_mono d (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log))
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> n == PSK ==> invariant next.log))
        ) else D.supported_all d
          (Hoare.outcome #H.handle (fun _ (next:K.state n) -> n == PSK ==> invariant next.log)) in
    local ();
    let per_result (x:E.result (H.handle & K.state n){
        Hoare.outcome #H.handle (fun _ (next:K.state n) -> n == PSK ==> invariant next.log) x}) : Lemma
      (Hoare.outcome #H.handle (fun _ next -> state_invariant next) (B.lift_store s n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d
      (Hoare.outcome #H.handle (fun _ (next:K.state n) -> n == PSK ==> invariant next.log))
      (fun x -> Hoare.outcome #H.handle (fun _ next -> state_invariant next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> state_invariant next));
    B.set_step p policy n level h honest key s

let step (p:C.primitives) (policy:B.policy) (q:B.request) (s:B.state)
  : Lemma
      (requires state_invariant s /\ policy.mapping PSK == Log.Once /\ not (B.Unique? q))
      (ensures D.supported (B.step p policy q s) (Hoare.outcome #(B.response q) (fun _ next -> state_invariant next)))
  = match q with
    | B.Set n level h honest key ->
      set_state p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #H.handle (fun _ next -> state_invariant next))
        (Hoare.outcome #(B.response q) (fun _ next -> state_invariant next))
    | B.Get n h ->
      if H.name_of h <> n then () else (match (s.stores n).keys h with | None | Some _ -> ())
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.Unique _ _ _ _ | B.QueryLog _ _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires state_invariant s /\ policy.mapping PSK == Log.Once)
      (ensures D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> state_invariant next)))
  = CA.implementation dh randomize limit q;
    Hoare.access_invariant (Core.implementation dh randomize limit q) (CA.allowed limit) (B.step p policy)
      state_invariant (fun request state -> step p policy request state) s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (fun _ next -> state_invariant next) s

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (requires policy.mapping PSK == Log.Once)
      (ensures D.supported
        (E.run adversary (fun q s -> E.run (Core.implementation dh randomize limit q) (B.step p policy) s) B.initial)
        (Hoare.outcome #a (fun _ next -> state_invariant next)))
  = assert (state_invariant B.initial);
    Hoare.invariant adversary (fun q s -> E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
      state_invariant (fun q s -> core p policy dh randomize limit q s) B.initial;
    Hoare.sound adversary (fun q s -> E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
      (fun _ next -> state_invariant next) B.initial

let collision (#n:name) (value:secret) (entries:list (Log.entry n)) : prop =
  exists (entry:Log.entry n). L.mem entry entries /\ not entry.honest /\ entry.value == value

let rec d_action (#n:name) (honest:bool) (value:secret) (entries:list (Log.entry n))
  : Lemma
      (Log.collision_action Log.D 0 honest value entries <> Log.Win /\
       (Log.collision_action Log.D 0 honest value entries == Log.Abort <==>
        not honest /\ collision value entries))
  = match entries with
    | [] -> ()
    | entry::rest ->
      d_action honest value rest;
      if entry.value = value && not honest && not entry.honest then
        assert (collision value entries)

let root_actions (#n:name) (s:Log.log n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires invariant s /\ Once.aliases s /\ H.level h == 0 /\
        Log.find_mapping Log.Once 0 honest value (L.mem value s.mapped) s.entries == None)
      (ensures Log.collision_action Log.A 0 honest value s.entries ==
        Log.collision_action Log.D 0 honest value s.entries)
  = RC.action honest value s.entries;
    d_action honest value s.entries;
    if not honest then (
      if L.mem value s.mapped then (
        assert (witness s value);
        assert (RC.collision value s.entries /\ collision value s.entries)
      ) else (
        let per_entry (entry:Log.entry n) : Lemma
          (L.mem entry s.entries /\ not entry.honest /\ entry.value == value ==> H.level entry.source == 0)
          = if L.mem entry s.entries && not entry.honest && entry.value = value then
              Once.no_unused_crossing s h honest value entry in
        FStar.Classical.forall_intro per_entry;
        assert (collision value s.entries <==> RC.collision value s.entries)
      )
    );
    match Log.collision_action Log.A 0 honest value s.entries with
    | Log.Allow | Log.Abort | Log.Win ->
      (match Log.collision_action Log.D 0 honest value s.entries with
       | Log.Allow | Log.Abort | Log.Win -> ())

let root_patterns (#n:name) (s:Log.log n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires invariant s /\ Once.aliases s /\ H.level h == 0)
      (ensures Log.unq Log.A Log.Once h honest value s == Log.unq Log.D Log.Once h honest value s)
  = match Log.find_mapping Log.Once 0 honest value (L.mem value s.mapped) s.entries with
    | Some _ -> ()
    | None -> root_actions s h honest value
