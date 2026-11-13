module TLS.RPatternIntroduction

open FStar.Real
open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Stop = SSProve.Stopping
module G = SSProve.Game
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let select (background:B.policy) (selected:name -> bool) : B.policy =
  {background with pattern=(fun n -> if selected n then Log.R else background.pattern n)}

let policy (background:B.policy) : B.policy = select background (fun n -> n = ESALT)

let rec action (#n:name) (level:nat) (honest:bool) (value:secret) (entries:list (Log.entry n))
  : Lemma
      (Log.collision_action Log.R level honest value entries == Log.Win \/
       Log.collision_action Log.D level honest value entries == Log.collision_action Log.R level honest value entries)
  = match entries with
    | [] -> ()
    | _::rest -> action level honest value rest

let unq (#n:name) (mapping:Log.mapping) (h:Log.named_handle n) (honest:bool) (value:secret) (s:Log.log n)
  : Lemma
      (Log.unq Log.R mapping h honest value s == Log.Won \/
       Log.unq Log.D mapping h honest value s == Log.unq Log.R mapping h honest value s)
  = match Log.find_mapping mapping (H.level h) honest value (L.mem value s.mapped) s.entries with
    | Some _ -> ()
    | None ->
      action (H.level h) honest value s.entries;
      (match Log.collision_action Log.R (H.level h) honest value s.entries with
       | Log.Allow | Log.Abort | Log.Win -> ())

let commit (#n:name) (mapping:Log.mapping) (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (Stop.stops (K.commit Log.D mapping h honest value s) (K.commit Log.R mapping h honest value s))
  = unq mapping h honest value s.log;
    match Log.unq Log.R mapping h honest value s.log with
    | Log.Won -> Stop.now (K.commit Log.D mapping h honest value s)
    | Log.Rejected | Log.Logged _ _ -> Stop.self (K.commit Log.D mapping h honest value s)

let set (#n:name) (ideal:bool) (mapping:Log.mapping) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (Stop.stops (K.set ideal Log.D mapping level h honest key s) (K.set ideal Log.R mapping level h honest key s))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then Stop.self #(H.handle & K.state n) D.Abort
    else match Log.query h s.log with
    | Some _ -> Stop.self (K.set ideal Log.D mapping level h honest key s)
    | None ->
      if ideal && honest then (
        K.set_fresh ideal Log.D mapping level h honest key s;
        K.set_fresh ideal Log.R mapping level h honest key s;
        FStar.Classical.forall_intro (fun fresh -> commit mapping h honest fresh s);
        Stop.shared_bind (uniform (L.length key.value))
          (fun fresh -> K.commit Log.D mapping h honest fresh s)
          (fun fresh -> K.commit Log.R mapping h honest fresh s)
      ) else commit mapping h honest key.value s

let selected_step (p:C.primitives) (background:B.policy) (selected:name -> bool) (q:B.request) (s:B.state)
  : Lemma
      (requires forall n. selected n ==> background.pattern n == Log.D \/ background.pattern n == Log.R)
      (ensures Stop.stops (B.step p background q s) (B.step p (select background selected) q s))
  = match q with
    | B.Set n level h honest key ->
      if selected n && background.pattern n <> Log.R then (
        let ideal = background.ideal n (H.level h) in
        let mapping = background.mapping n in
        set ideal mapping level h honest key (s.stores n);
        Stop.map (K.set ideal Log.D mapping level h honest key (s.stores n))
          (K.set ideal Log.R mapping level h honest key (s.stores n)) (B.lift_store s n);
        B.set_step p background n level h honest key s;
        B.set_step p (select background selected) n level h honest key s
      ) else Stop.self (B.step p background q s)
    | B.Unique n h honest value ->
      if selected n && background.pattern n <> Log.R then (
        unq (background.mapping n) h honest value (s.stores n).log;
        match Log.unq Log.R (background.mapping n) h honest value (s.stores n).log with
        | Log.Won -> Stop.now (B.step p background q s)
        | Log.Rejected | Log.Logged _ _ -> Stop.self (B.step p background q s)
      ) else Stop.self (B.step p background q s)
    | B.Get _ _ | B.QueryLog _ _ | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ ->
      Stop.self (B.step p background q s)

let step (p:C.primitives) (background:B.policy) (q:B.request) (s:B.state)
  : Lemma
      (requires background.pattern ESALT == Log.D)
      (ensures Stop.stops (B.step p background q s) (B.step p (policy background) q s))
  = selected_step p background (fun n -> n = ESALT) q s

let score_resolution (on_win:bool) (x:E.result (bool & B.state))
  : Lemma
      (Stop.resolve (fun y -> D.indicator (fun b -> b) (E.resolve on_win y)) 0.0R x ==
        D.indicator (fun b -> b) (E.resolve false x) /\
       Stop.resolve (fun y -> D.indicator (fun b -> b) (E.resolve on_win y)) 1.0R x ==
        D.indicator (fun b -> b) (E.resolve true x))
  = match x with | E.Win | E.Normal _ -> ()

let selected_probability (p:C.primitives) (background:B.policy) (selected:name -> bool)
  (adversary:O.code B.request B.response bool) (on_win:bool)
  : Lemma
      (requires forall n. selected n ==> background.pattern n == Log.D \/ background.pattern n == Log.R)
      (ensures
        D.probability (E.observe adversary (B.step p (select background selected)) (D.Return B.initial) false) (fun b -> b) <=.
          D.probability (E.observe adversary (B.step p background) (D.Return B.initial) on_win) (fun b -> b) /\
        D.probability (E.observe adversary (B.step p background) (D.Return B.initial) on_win) (fun b -> b) <=.
          D.probability (E.observe adversary (B.step p (select background selected)) (D.Return B.initial) true) (fun b -> b))
  = let original = E.run adversary (B.step p background) B.initial in
    let stopped = E.run adversary (B.step p (select background selected)) B.initial in
    let f:Stop.test (bool & B.state) = fun x -> D.indicator (fun b -> b) (E.resolve on_win x) in
    Stop.run adversary (B.step p background) (B.step p (select background selected))
      (fun q state -> selected_step p background selected q state) B.initial;
    Stop.at original stopped f;
    FStar.Classical.forall_intro (score_resolution on_win);
    D.expect_ext stopped (Stop.resolve f 0.0R) (fun x -> D.indicator (fun b -> b) (E.resolve false x));
    D.expect_ext stopped (Stop.resolve f 1.0R) (fun x -> D.indicator (fun b -> b) (E.resolve true x));
    E.observe_return adversary (B.step p background) B.initial on_win;
    E.observe_return adversary (B.step p (select background selected)) B.initial false;
    E.observe_return adversary (B.step p (select background selected)) B.initial true;
    D.expect_map original (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map stopped (E.resolve false) (D.indicator (fun b -> b));
    D.expect_map stopped (E.resolve true) (D.indicator (fun b -> b))

let probability (p:C.primitives) (background:B.policy)
  (adversary:O.code B.request B.response bool) (on_win:bool)
  : Lemma
      (requires background.pattern ESALT == Log.D)
      (ensures
        D.probability (E.observe adversary (B.step p (policy background)) (D.Return B.initial) false) (fun b -> b) <=.
          D.probability (E.observe adversary (B.step p background) (D.Return B.initial) on_win) (fun b -> b) /\
        D.probability (E.observe adversary (B.step p background) (D.Return B.initial) on_win) (fun b -> b) <=.
          D.probability (E.observe adversary (B.step p (policy background)) (D.Return B.initial) true) (fun b -> b))
  = selected_probability p background (fun n -> n = ESALT) adversary on_win

let selected_core_probability (p:C.primitives) (background:B.policy) (selected:name -> bool)
  (dh:Core.dh) (randomize:bool) (limit:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (requires forall n. selected n ==> background.pattern n == Log.D \/ background.pattern n == Log.R)
      (ensures
        D.probability (Core.observe p dh (select background selected) randomize limit adversary false) (fun b -> b) <=.
          D.probability (Core.observe p dh background randomize limit adversary on_win) (fun b -> b) /\
        D.probability (Core.observe p dh background randomize limit adversary on_win) (fun b -> b) <=.
          D.probability (Core.observe p dh (select background selected) randomize limit adversary true) (fun b -> b))
  = selected_probability p background selected (O.link adversary (Core.implementation dh randomize limit)) on_win

let core_probability (p:C.primitives) (background:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (requires background.pattern ESALT == Log.D)
      (ensures
        D.probability (Core.observe p dh (policy background) randomize limit adversary false) (fun b -> b) <=.
          D.probability (Core.observe p dh background randomize limit adversary on_win) (fun b -> b) /\
        D.probability (Core.observe p dh background randomize limit adversary on_win) (fun b -> b) <=.
          D.probability (Core.observe p dh (policy background) randomize limit adversary true) (fun b -> b))
  = probability p background (O.link adversary (Core.implementation dh randomize limit)) on_win

let mapped_probability (p:C.primitives) (background:B.policy) (parse:Check.transcript) (dh:Core.dh)
  (original_limit canonical_limit:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (requires background.pattern ESALT == Log.D)
      (ensures
        D.probability (Core.observe p dh (policy background) false canonical_limit
          (Map.adversary parse original_limit adversary on_win) false) (fun b -> b) <=.
          D.probability (Map.observe p parse dh background false original_limit canonical_limit adversary on_win) (fun b -> b) /\
        D.probability (Map.observe p parse dh background false original_limit canonical_limit adversary on_win) (fun b -> b) <=.
          D.probability (Core.observe p dh (policy background) false canonical_limit
            (Map.adversary parse original_limit adversary on_win) true) (fun b -> b))
  = Map.core_probability p parse dh background false original_limit canonical_limit adversary on_win;
    core_probability p background dh false canonical_limit (Map.adversary parse original_limit adversary on_win) on_win

let advantage (original ideal lower upper epsilon:real)
  : Lemma
      (requires lower <=. original /\ original <=. upper /\
        G.gap_le lower ideal epsilon /\ G.gap_le upper ideal epsilon)
      (ensures G.gap_le original ideal epsilon)
  = ()
