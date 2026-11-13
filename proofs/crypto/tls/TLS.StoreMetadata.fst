module TLS.StoreMetadata

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module I = TLS.StoreInvariant
module Shape = TLS.StoreShape
module Log = TLS.Log
module B = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let source_widths (#n:name) (log:Log.log n) : prop =
  forall (e:Log.entry n). L.mem e log.entries ==> Shape.key_width e.source e.value

let invariant (#n:name) (limit:nat) (s:K.state n) : prop =
  I.consistent s /\ Shape.bounded limit s /\ source_widths s.log /\ I.backed s /\ Log.functional s.log

let bounds (#n:name) (limit:nat) (s:K.state n)
  : Lemma
      (requires invariant limit s)
      (ensures Shape.bounded limit s /\ I.consistent s)
  = ()

let put_widths (#n:name) (log:Log.log n) (e:Log.entry n)
  : Lemma
      (requires source_widths log /\ Shape.key_width e.source e.value)
      (ensures source_widths (Log.put e log))
  = let per_entry (other:Log.entry n) : Lemma
      (L.mem other (Log.put e log).entries ==> Shape.key_width other.source other.value)
      = Log.put_membership e other log in
    FStar.Classical.forall_intro per_entry

let commit_widths (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires source_widths s.log /\ Shape.key_width h value)
      (ensures D.supported (K.commit p m h honest value s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log))
  = Log.unq_entry_update p m h honest value s.log;
    match Log.unq p m h honest value s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target _ ->
      put_widths s.log {Log.source=h; Log.target=target; Log.honest=honest; Log.value=value}

let set_widths (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires source_widths s.log)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      assert (Shape.key_width h key.value);
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          uniform_length (L.length key.value);
          let per_key (fresh:secret{L.length fresh == L.length key.value}) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log))
            = commit_widths p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_mono (uniform (L.length key.value))
            (fun fresh -> L.length fresh == L.length key.value)
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log)
        ) else commit_widths p m h honest key.value s
    )

let query_algorithm (#n:name) (limit:nat) (h target:H.handle) (s:K.state n)
  : Lemma
      (requires invariant limit s /\ Log.query h s.log == Some target)
      (ensures H.algorithm target == H.algorithm h)
  = Log.lookup_member h s.log.entries;
    match Log.lookup h s.log.entries with
    | None -> ()
    | Some entry ->
      assert (I.entry_consistent s entry);
      assert (Shape.key_width entry.source entry.value);
      assert (Shape.key_width entry.target entry.value);
      Shape.same_algorithm h target entry.value

let set_algorithm (#n:name) (limit:nat) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires invariant limit s /\ H.level h <= limit)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with
         | E.Win -> True | E.Normal (target,_) -> H.algorithm target == H.algorithm h))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      assert (Shape.key_width h key.value);
      match Log.query h s.log with
      | Some target -> query_algorithm limit h target s
      | None ->
        if ideal && honest then (
          uniform_length (L.length key.value);
          let per_key (fresh:secret{L.length fresh == L.length key.value}) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with
               | E.Win -> True | E.Normal (target,_) -> H.algorithm target == H.algorithm h))
            = Shape.commit_preserves_algorithm limit p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_mono (uniform (L.length key.value))
            (fun fresh -> L.length fresh == L.length key.value)
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with
               | E.Win -> True | E.Normal (target,_) -> H.algorithm target == H.algorithm h));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with
             | E.Win -> True | E.Normal (target,_) -> H.algorithm target == H.algorithm h)
        ) else Shape.commit_preserves_algorithm limit p m h honest key.value s
    )

let commit_functional (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires Log.functional s.log)
      (ensures D.supported (K.commit p m h honest value s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log))
  = Log.unq_entry_update p m h honest value s.log;
    match Log.unq p m h honest value s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target _ ->
      Log.put_functional {Log.source=h; Log.target=target; Log.honest=honest; Log.value=value} s.log

let set_functional (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires Log.functional s.log)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log))
            = commit_functional p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log)
        ) else commit_functional p m h honest key.value s
    )

let set_invariant (#n:name) (limit:nat) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires invariant limit s /\ H.level h <= limit)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with
         | E.Win -> True | E.Normal (_,next) -> invariant limit next))
  = I.set_consistent ideal p m level h honest key s;
    Shape.set_bounded limit ideal p m level h honest key s;
    set_widths ideal p m level h honest key s;
    I.set_backed ideal p m level h honest key s;
    set_functional ideal p m level h honest key s;
    D.supported_mono (K.set ideal p m level h honest key s)
      (fun outcome -> match outcome with
       | E.Win -> True | E.Normal (target,next) -> I.consistent next /\ I.stored_target target next)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> I.consistent next);
    D.supported_conj (K.set ideal p m level h honest key s)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> I.consistent next)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Shape.bounded limit next);
    D.supported_conj (K.set ideal p m level h honest key s)
      (fun outcome ->
        (match outcome with | E.Win -> True | E.Normal (_,next) -> I.consistent next) /\
        (match outcome with | E.Win -> True | E.Normal (_,next) -> Shape.bounded limit next))
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log);
    D.supported_mono (K.set ideal p m level h honest key s)
      (fun outcome ->
        ((match outcome with | E.Win -> True | E.Normal (_,next) -> I.consistent next) /\
         (match outcome with | E.Win -> True | E.Normal (_,next) -> Shape.bounded limit next)) /\
        (match outcome with | E.Win -> True | E.Normal (_,next) -> source_widths next.log))
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) ->
        I.consistent next /\ Shape.bounded limit next /\ source_widths next.log);
    D.supported_conj (K.set ideal p m level h honest key s)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) ->
        I.consistent next /\ Shape.bounded limit next /\ source_widths next.log)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> I.backed next);
    D.supported_mono (K.set ideal p m level h honest key s)
      (fun outcome ->
        (match outcome with | E.Win -> True | E.Normal (_,next) ->
          I.consistent next /\ Shape.bounded limit next /\ source_widths next.log) /\
        (match outcome with | E.Win -> True | E.Normal (_,next) -> I.backed next))
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) ->
        I.consistent next /\ Shape.bounded limit next /\ source_widths next.log /\ I.backed next);
    D.supported_conj (K.set ideal p m level h honest key s)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) ->
        I.consistent next /\ Shape.bounded limit next /\ source_widths next.log /\ I.backed next)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log);
    D.supported_mono (K.set ideal p m level h honest key s)
      (fun outcome ->
        (match outcome with | E.Win -> True | E.Normal (_,next) ->
          I.consistent next /\ Shape.bounded limit next /\ source_widths next.log /\ I.backed next) /\
        (match outcome with | E.Win -> True | E.Normal (_,next) -> Log.functional next.log))
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> invariant limit next)

let seed_widths (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma
      (requires source_widths s.log /\ Shape.key_width h value)
      (ensures source_widths (B.seed h value s).log)
  = put_widths s.log {Log.source=h; Log.target=h; Log.honest=false; Log.value=value}

let seed_three_widths (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma
      (requires Shape.key_width h1 v1 /\ Shape.key_width h2 v2 /\ Shape.key_width h3 v3)
      (ensures source_widths (B.seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))).log)
  = seed_widths h3 v3 (K.empty n);
    seed_widths h2 v2 (B.seed h3 v3 (K.empty n));
    seed_widths h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))

let initial_widths (n:name) : Lemma (source_widths (B.initial_store n).log) =
  match n with
  | PSK -> seed_three_widths #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | DH -> seed_three_widths #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_IKM -> seed_three_widths #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_SALT -> seed_widths H.ZeroSalt [false] (K.empty n)
  | _ -> ()

let seed_functional (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma
      (requires Log.functional s.log)
      (ensures Log.functional (B.seed h value s).log)
  = Log.put_functional {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log

let seed_three_functional (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma (Log.functional (B.seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))).log)
  = seed_functional h3 v3 (K.empty n);
    seed_functional h2 v2 (B.seed h3 v3 (K.empty n));
    seed_functional h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))

let initial_functional (n:name) : Lemma (Log.functional (B.initial_store n).log) =
  match n with
  | PSK -> seed_three_functional #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | DH -> seed_three_functional #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_IKM -> seed_three_functional #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_SALT -> seed_functional H.ZeroSalt [false] (K.empty n)
  | _ -> ()

let initial_invariant (limit:nat) (n:name) : Lemma (invariant limit (B.initial_store n)) =
  I.initial_consistent n;
  Shape.initial_bounded n;
  Shape.monotone 0 limit (B.initial_store n);
  I.initial_backed n;
  initial_widths n;
  initial_functional n
