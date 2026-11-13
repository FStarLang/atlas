module TLS.OnceMapping

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Log = TLS.Log
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module L = FStar.List.Tot
module O = SSProve.Oracle
module Core = TLS.Core

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let crosses (#n:name) (left right:Log.entry n) : bool =
  Log.maps Log.Once (H.level left.source) left.honest (H.level right.source) right.honest false

let symmetric (#n:name) (left right:Log.entry n) : Lemma (crosses left right == crosses right left) = ()

let aliases (#n:name) (s:Log.log n) : prop =
  forall (e:Log.entry n). L.mem e s.entries /\ e.source <> e.target ==> L.mem e.value s.mapped

let crossings (#n:name) (s:Log.log n) : prop =
  forall (left right:Log.entry n).
    L.mem left s.entries /\ L.mem right s.entries /\ left.value == right.value /\ crosses left right ==>
    L.mem left.value s.mapped

let invariant (#n:name) (s:Log.log n) : prop = aliases s /\ crossings s

let rec find_complete (#n:name) (m:Log.mapping) (level:nat) (honest:bool)
  (key:secret) (used:bool) (entries:list (Log.entry n)) (old:Log.entry n)
  : Lemma
      (requires L.mem old entries /\ old.source == old.target /\ old.value == key /\
        Log.maps m level honest (H.level old.source) old.honest used)
      (ensures Some? (Log.find_mapping m level honest key used entries))
  = match entries with
    | [] -> ()
    | candidate::rest ->
      if candidate.value = key && candidate.source = candidate.target &&
         Log.maps m level honest (H.level candidate.source) candidate.honest used then ()
      else find_complete m level honest key used rest old

let put (#n:name) (s:Log.log n) (e:Log.entry n) (flags:list secret)
  : Lemma
      (requires invariant s /\
        (forall key. L.mem key s.mapped ==> L.mem key flags) /\
        (e.source <> e.target ==> L.mem e.value flags) /\
        (forall (old:Log.entry n).
          L.mem old s.entries /\ old.value == e.value /\ crosses e old ==> L.mem e.value flags))
      (ensures invariant {(Log.put e s) with mapped=flags})
  = let alias_entry (old:Log.entry n) : Lemma
      (L.mem old (Log.put e s).entries /\ old.source <> old.target ==> L.mem old.value flags)
      = Log.put_membership e old s in
    FStar.Classical.forall_intro alias_entry;
    let per_pair (left right:Log.entry n) : Lemma
      (L.mem left (Log.put e s).entries /\ L.mem right (Log.put e s).entries /\
        left.value == right.value /\ crosses left right ==> L.mem left.value flags)
      = Log.put_membership e left s;
        Log.put_membership e right s;
        symmetric left right in
    FStar.Classical.forall_intro (fun left -> FStar.Classical.forall_intro (per_pair left))

let no_unused_crossing (#n:name) (s:Log.log n) (h:Log.named_handle n)
  (honest:bool) (key:secret) (old:Log.entry n)
  : Lemma
      (requires aliases s /\ not (L.mem key s.mapped) /\
        Log.find_mapping Log.Once (H.level h) honest key false s.entries == None /\
        L.mem old s.entries /\ old.value == key)
      (ensures not (Log.maps Log.Once (H.level h) honest (H.level old.source) old.honest false))
  = if Log.maps Log.Once (H.level h) honest (H.level old.source) old.honest false then (
      assert (old.source == old.target);
      find_complete Log.Once (H.level h) honest key false s.entries old
    )

let unq (#n:name) (pattern:Log.pattern) (s:Log.log n) (h:Log.named_handle n)
  (honest:bool) (key:secret)
  : Lemma
      (requires invariant s)
      (ensures (match Log.unq pattern Log.Once h honest key s with
       | Log.Logged _ next -> invariant next
       | Log.Rejected | Log.Won -> True))
  = match Log.find_mapping Log.Once (H.level h) honest key (L.mem key s.mapped) s.entries with
    | Some old ->
      put s {Log.source=h; Log.target=old.target; Log.honest=honest; Log.value=key} (key::s.mapped)
    | None ->
      match Log.collision_action pattern (H.level h) honest key s.entries with
      | Log.Abort | Log.Win -> ()
      | Log.Allow ->
        let per_old (old:Log.entry n) : Lemma
          (L.mem old s.entries /\ old.value == key /\
            Log.maps Log.Once (H.level h) honest (H.level old.source) old.honest false ==>
            L.mem key s.mapped)
          = if L.mem old s.entries && old.value = key && not (L.mem key s.mapped) then
              no_unused_crossing s h honest key old in
        FStar.Classical.forall_intro per_old;
        put s {Log.source=h; Log.target=h; Log.honest=honest; Log.value=key} s.mapped

let commit (#n:name) (pattern:Log.pattern) (s:K.state n) (h:Log.named_handle n)
  (honest:bool) (key:secret)
  : Lemma
      (requires invariant s.log)
      (ensures D.supported (K.commit pattern Log.Once h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)))
  = unq pattern s.log h honest key;
    match Log.unq pattern Log.Once h honest key s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (pattern:Log.pattern) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires invariant s.log)
      (ensures D.supported (K.set ideal pattern Log.Once level h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          K.set_fresh ideal pattern Log.Once level h honest key s;
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit pattern Log.Once h honest fresh s)
              (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)))
            = commit pattern s h honest fresh in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit pattern Log.Once h honest fresh s)
              (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log)));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern Log.Once h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log))
        ) else commit pattern s h honest key.value
    )

let mapping_cannot_hide_root_collision (#n:name) (s:Log.log n) (h:Log.named_handle n)
  (key:secret) (old:Log.entry n)
  : Lemma
      (requires invariant s /\ H.level h == 0 /\ L.mem old s.entries /\
        H.level old.source == 0 /\ not old.honest /\ old.value == key)
      (ensures Log.find_mapping Log.Once 0 false key (L.mem key s.mapped) s.entries == None)
  = Log.mapping_witness Log.Once 0 false key (L.mem key s.mapped) s.entries;
    match Log.find_mapping Log.Once 0 false key (L.mem key s.mapped) s.entries with
    | None -> ()
    | Some candidate ->
      let rec eligible (entries:list (Log.entry n)) : Lemma
        (match Log.find_mapping Log.Once 0 false key (L.mem key s.mapped) entries with
         | None -> True
         | Some e -> Log.maps Log.Once 0 false (H.level e.source) e.honest (L.mem key s.mapped))
        = match entries with
          | [] -> ()
          | e::rest ->
            if e.value = key && e.source = e.target &&
               Log.maps Log.Once 0 false (H.level e.source) e.honest (L.mem key s.mapped)
            then () else eligible rest in
      eligible s.entries;
      assert (crosses candidate old);
      assert (L.mem key s.mapped)

let root_collision_aborts (#n:name) (s:Log.log n) (h:Log.named_handle n)
  (key:secret) (old:Log.entry n)
  : Lemma
      (requires invariant s /\ H.level h == 0 /\ L.mem old s.entries /\
        H.level old.source == 0 /\ not old.honest /\ old.value == key)
      (ensures Log.unq Log.A Log.Once h false key s == Log.Rejected)
  = mapping_cannot_hide_root_collision s h key old;
    Log.collision_action_complete Log.A 0 false key s.entries old;
    let rec no_win (entries:list (Log.entry n))
      : Lemma (Log.collision_action Log.A 0 false key entries <> Log.Win)
      = match entries with | [] -> () | _::rest -> no_win rest in
    no_win s.entries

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
          D.supported_mono d
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> invariant next.log))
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
      (requires state_invariant s /\ policy.mapping PSK == Log.Once)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> state_invariant next)))
  = match q with
    | B.Set n level h honest key ->
      set_state p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #H.handle (fun _ next -> state_invariant next))
        (Hoare.outcome #(B.response q) (fun _ next -> state_invariant next))
    | B.Unique n h honest key ->
      if n = PSK then (
        unq (policy.pattern n) (s.stores n).log h honest key;
        match Log.unq (policy.pattern n) (policy.mapping n) h honest key (s.stores n).log with
        | Log.Rejected | Log.Won -> ()
        | Log.Logged _ log -> replace s n {(s.stores n) with log=log}
      ) else (
        match Log.unq (policy.pattern n) (policy.mapping n) h honest key (s.stores n).log with
        | Log.Rejected | Log.Won -> ()
        | Log.Logged _ log -> replace s n {(s.stores n) with log=log}
      )
    | B.Get n h ->
      if H.name_of h <> n then ()
      else (match (s.stores n).keys h with | None | Some _ -> ())
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) &&
         C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.WriteExponent x e -> B.write_exponent_step p policy x e s
    | B.QueryLog _ _ | B.ReadExponent _ -> ()

let zero (#n:name) (s:Log.log n) : prop =
  forall (e:Log.entry n). L.mem e s.entries ==> e.source == e.target /\ H.level e.source == 0

let seed_zero (#n:name) (s:K.state n) (h:Log.named_handle n) (key:secret)
  : Lemma
      (requires zero s.log /\ H.level h == 0)
      (ensures zero (B.seed h key s).log)
  = let per_entry (e:Log.entry n) : Lemma
      (L.mem e (B.seed h key s).log.entries ==> e.source == e.target /\ H.level e.source == 0)
      = Log.put_membership {Log.source=h; Log.target=h; Log.honest=false; Log.value=key} e s.log in
    FStar.Classical.forall_intro per_entry

let zero_invariant (#n:name) (s:Log.log n)
  : Lemma (requires zero s) (ensures invariant s)
  = ()

let initial () : Lemma (state_invariant B.initial) =
  seed_zero (K.empty PSK) (H.NoPSK SHA512) (zeros 512);
  seed_zero (B.seed (H.NoPSK SHA512) (zeros 512) (K.empty PSK)) (H.NoPSK SHA384) (zeros 384);
  seed_zero (B.seed (H.NoPSK SHA384) (zeros 384)
    (B.seed (H.NoPSK SHA512) (zeros 512) (K.empty PSK))) (H.NoPSK SHA256) (zeros 256);
  zero_invariant (B.initial_store PSK).log

let run (#a:Type0) (p:C.primitives) (policy:B.policy) (program:O.code B.request B.response a)
  (s:B.state)
  : Lemma
      (requires state_invariant s /\ policy.mapping PSK == Log.Once)
      (ensures D.supported (E.run program (B.step p policy) s)
        (Hoare.outcome #a (fun _ next -> state_invariant next)))
  = Hoare.invariant program (B.step p policy) state_invariant
      (fun request state -> step p policy request state) s;
    Hoare.sound program (B.step p policy) (fun _ next -> state_invariant next) s

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh)
  (randomize_dh:bool) (limit:nat) (adversary:O.code Core.request Core.response a)
  : Lemma
      (requires policy.mapping PSK == Log.Once)
      (ensures D.supported
        (E.run (O.link adversary (Core.implementation dh randomize_dh limit)) (B.step p policy) B.initial)
        (Hoare.outcome #a (fun _ next -> state_invariant next)))
  = initial ();
    run p policy (O.link adversary (Core.implementation dh randomize_dh limit)) B.initial
