module TLS.StoreInvariant

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Log = TLS.Log
module K = TLS.Store
module L = FStar.List.Tot
module D = SSProve.Distribution
module E = SSProve.Stopped
module B = TLS.Components

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let entry_consistent (#n:name) (s:K.state n) (e:Log.entry n) : prop =
  s.keys e.target == Some {K.value=e.value; K.honest=e.honest} /\
  (exists (canonical:Log.entry n).
    Log.lookup e.target s.log.entries == Some canonical /\
    canonical.source == e.target /\ canonical.target == e.target /\
    canonical.value == e.value /\ canonical.honest == e.honest)

unfold let consistent (#n:name) (s:K.state n) : prop =
  forall (e:Log.entry n). L.mem e s.log.entries ==> entry_consistent s e

let fresh_not_target (#n:name) (s:K.state n) (h:H.handle) (e:Log.entry n)
  : Lemma
      (requires Log.query h s.log == None /\ entry_consistent s e)
      (ensures e.target <> h)
  = Log.query_none h s.log

let install_old_entry (#n:name) (s:K.state n) (h target:Log.named_handle n)
  (honest:bool) (key:secret) (log:Log.log n) (e:Log.entry n)
  : Lemma
      (requires Log.query h s.log == None /\ entry_consistent s e /\
        log.entries == (Log.put {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} s.log).entries)
      (ensures entry_consistent (K.install s h target honest key log) e)
  = fresh_not_target s h e;
    Log.lookup_put_other
      {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} e.target s.log

unfold let available_target (#n:name) (s:K.state n) (h target:H.handle)
  (honest:bool) (key:secret) : prop =
  target == h \/
  (exists (e:Log.entry n). L.mem e s.log.entries /\ e.target == target /\ e.value == key /\ e.honest == honest)

let install_new_entry (#n:name) (s:K.state n) (h target:Log.named_handle n)
  (honest:bool) (key:secret) (log:Log.log n)
  : Lemma
      (requires consistent s /\ Log.query h s.log == None /\
        available_target s h target honest key /\
        log.entries == (Log.put {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} s.log).entries)
      (ensures entry_consistent (K.install s h target honest key log)
        {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key})
  = let e = {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} in
    if target = h then (
      Log.lookup_put e s.log;
      assert (Log.lookup target log.entries == Some e);
      assert (e.source == target /\ e.target == target /\ e.value == key /\ e.honest == honest)
    ) else (
      Log.lookup_put_other e target s.log;
      assert (exists (old:Log.entry n). L.mem old s.log.entries /\ old.target == target /\
        old.value == key /\ old.honest == honest /\ entry_consistent s old)
    )

let install_consistent (#n:name) (s:K.state n) (h target:Log.named_handle n)
  (honest:bool) (key:secret) (log:Log.log n)
  : Lemma
      (requires consistent s /\ Log.query h s.log == None /\
        available_target s h target honest key /\
        log.entries == (Log.put {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} s.log).entries)
      (ensures consistent (K.install s h target honest key log) /\
        K.get target (K.install s h target honest key log) ==
          D.Return ({K.algorithm=H.algorithm target; K.value=key},honest))
  = let new_entry = {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} in
    install_new_entry s h target honest key log;
    let per_entry (e:Log.entry n) : Lemma
      (L.mem e log.entries ==> entry_consistent (K.install s h target honest key log) e)
      = if L.mem e log.entries then (
          Log.put_membership new_entry e s.log;
          if e = new_entry then ()
          else install_old_entry s h target honest key log e
        ) in
    FStar.Classical.forall_intro per_entry

let commit_consistent (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (key:secret) (s:K.state n)
  : Lemma
      (requires consistent s /\ Log.query h s.log == None)
      (ensures D.supported (K.commit p m h honest key s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (target,next) ->
           consistent next /\ K.get target next ==
             D.Return ({K.algorithm=H.algorithm target; K.value=key},honest)))
  = Log.mapping_witness m (H.level h) honest key (L.mem key s.log.mapped) s.log.entries;
    match Log.find_mapping m (H.level h) honest key (L.mem key s.log.mapped) s.log.entries with
    | Some old ->
      let next = Log.put
        {Log.source=h; Log.target=old.target; Log.honest=honest; Log.value=key} s.log in
      assert (available_target s h old.target honest key);
      install_consistent s h old.target honest key {next with mapped=key::s.log.mapped}
    | None ->
      match Log.collision_action p (H.level h) honest key s.log.entries with
      | Log.Abort | Log.Win -> ()
      | Log.Allow ->
        install_consistent s h h honest key
          (Log.put {Log.source=h; Log.target=h; Log.honest=honest; Log.value=key} s.log)

unfold let stored_target (#n:name) (target:H.handle) (s:K.state n) : prop =
  exists (key:secret) (honest:bool).
    K.get target s == D.Return ({K.algorithm=H.algorithm target; K.value=key},honest)

let stored_target_present (#n:name) (target:H.handle) (s:K.state n)
  : Lemma
      (requires stored_target target s)
      (ensures H.name_of target == n /\ Some? (s.keys target))
  = if H.name_of target <> n then ()
    else match s.keys target with | None | Some _ -> ()

let set_consistent (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires consistent s)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (target,next) -> consistent next /\ stored_target target next))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      Log.lookup_member h s.log.entries;
      match Log.lookup h s.log.entries with
      | Some entry ->
        assert (entry_consistent s entry);
        assert (K.get entry.target s ==
          D.Return ({K.algorithm=H.algorithm entry.target; K.value=entry.value},entry.honest));
        assert (stored_target entry.target s)
      | None ->
        Log.query_none h s.log;
        if ideal && honest then (
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with
               | E.Win -> True
               | E.Normal (target,next) -> consistent next /\ stored_target target next))
            = commit_consistent p m h honest fresh s;
              D.supported_mono (K.commit p m h honest fresh s)
                (fun outcome -> match outcome with
                 | E.Win -> True
                 | E.Normal (target,next) -> consistent next /\
                     K.get target next == D.Return ({K.algorithm=H.algorithm target; K.value=fresh},honest))
                (fun outcome -> match outcome with
                 | E.Win -> True
                 | E.Normal (target,next) -> consistent next /\ stored_target target next) in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with
               | E.Win -> True
               | E.Normal (target,next) -> consistent next /\ stored_target target next));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with
             | E.Win -> True
             | E.Normal (target,next) -> consistent next /\ stored_target target next)
        ) else (
          commit_consistent p m h honest key.value s;
          D.supported_mono (K.commit p m h honest key.value s)
            (fun outcome -> match outcome with
             | E.Win -> True
             | E.Normal (target,next) -> consistent next /\
                 K.get target next == D.Return ({K.algorithm=H.algorithm target; K.value=key.value},honest))
            (fun outcome -> match outcome with
             | E.Win -> True
             | E.Normal (target,next) -> consistent next /\ stored_target target next)
        )
    )

let seed_consistent (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma
      (requires consistent s /\ Log.query h s.log == None)
      (ensures consistent (B.seed h value s))
  = install_consistent s h h false value
      (Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log);
    assert (B.seed h value s ==
      K.install s h h false value
        (Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log))
      by (FStar.Tactics.trefl ())

let seed_query_frame (#n:name) (h:Log.named_handle n) (other:H.handle)
  (value:secret) (s:K.state n)
  : Lemma
      (requires h <> other)
      (ensures Log.query other (B.seed h value s).log == Log.query other s.log)
  = Log.lookup_put_other {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} other s.log

let seed_three_consistent (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma
      (requires h1 <> h2 /\ h1 <> h3 /\ h2 <> h3)
      (ensures consistent (B.seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))))
  = seed_consistent h3 v3 (K.empty n);
    seed_query_frame h3 h2 v3 (K.empty n);
    seed_query_frame h3 h1 v3 (K.empty n);
    seed_consistent h2 v2 (B.seed h3 v3 (K.empty n));
    seed_query_frame h2 h1 v2 (B.seed h3 v3 (K.empty n));
    seed_consistent h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))

let initial_consistent (n:name) : Lemma (consistent (B.initial_store n)) =
  match n with
  | PSK -> seed_three_consistent #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | DH -> seed_three_consistent #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_IKM -> seed_three_consistent #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_SALT -> seed_consistent H.ZeroSalt [false] (K.empty n)
  | _ -> ()

unfold let backed (#n:name) (s:K.state n) : prop =
  forall (h:H.raw). match s.keys h with
  | None -> True
  | Some key ->
    exists (entry:Log.entry n).
      Log.lookup h s.log.entries == Some entry /\
      entry.source == h /\ entry.target == h /\
      entry.value == key.value /\ entry.honest == key.honest

let fresh_has_no_key (#n:name) (s:K.state n) (h:H.raw)
  : Lemma
      (requires backed s /\ Log.query h s.log == None)
      (ensures s.keys h == None)
  = match s.keys h with | None | Some _ -> ()

let install_backed (#n:name) (s:K.state n) (h target:Log.named_handle n)
  (honest:bool) (value:secret) (log:Log.log n)
  : Lemma
      (requires backed s /\ Log.query h s.log == None /\
        log.entries == (Log.put {Log.source=h; Log.target=target; Log.honest=honest; Log.value=value} s.log).entries)
      (ensures backed (K.install s h target honest value log))
  = fresh_has_no_key s h;
    let new_entry = {Log.source=h; Log.target=target; Log.honest=honest; Log.value=value} in
    let per_key (other:H.raw) : Lemma
      (match (K.install s h target honest value log).keys other with
       | None -> True
       | Some key ->
         exists (entry:Log.entry n).
           Log.lookup other log.entries == Some entry /\
           entry.source == other /\ entry.target == other /\
           entry.value == key.value /\ entry.honest == key.honest)
      = if other = h then (
          if target = h then (
            Log.lookup_put new_entry s.log;
            assert (new_entry.source == other /\ new_entry.target == other /\
              new_entry.value == value /\ new_entry.honest == honest)
          )
        ) else Log.lookup_put_other new_entry other s.log in
    FStar.Classical.forall_intro per_key

let commit_backed (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires backed s /\ Log.query h s.log == None)
      (ensures D.supported (K.commit p m h honest value s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> backed next))
  = Log.unq_entry_update p m h honest value s.log;
    match Log.unq p m h honest value s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log -> install_backed s h target honest value log

let set_backed (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires backed s)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> backed next))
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
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> backed next))
            = commit_backed p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> backed next));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> backed next)
        ) else commit_backed p m h honest key.value s
    )

let seed_backed (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma
      (requires backed s /\ Log.query h s.log == None)
      (ensures backed (B.seed h value s))
  = install_backed s h h false value
      (Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log);
    assert (B.seed h value s ==
      K.install s h h false value
        (Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log))
      by (FStar.Tactics.trefl ())

let seed_three_backed (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma
      (requires h1 <> h2 /\ h1 <> h3 /\ h2 <> h3)
      (ensures backed (B.seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))))
  = seed_backed h3 v3 (K.empty n);
    seed_query_frame h3 h2 v3 (K.empty n);
    seed_query_frame h3 h1 v3 (K.empty n);
    seed_backed h2 v2 (B.seed h3 v3 (K.empty n));
    seed_query_frame h2 h1 v2 (B.seed h3 v3 (K.empty n));
    seed_backed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))

let initial_backed (n:name) : Lemma (backed (B.initial_store n)) =
  match n with
  | PSK -> seed_three_backed #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | DH -> seed_three_backed #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_IKM -> seed_three_backed #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_SALT -> seed_backed H.ZeroSalt [false] (K.empty n)
  | _ -> ()

let dishonest_keys_unique (#n:name) (s:K.state n) (left right:H.raw) (value:secret)
  : Lemma
      (requires backed s /\ Log.dishonest_unique s.log /\
        s.keys left == Some {K.value=value; K.honest=false} /\
        s.keys right == Some {K.value=value; K.honest=false})
      (ensures left == right)
  = Log.lookup_member left s.log.entries;
    Log.lookup_member right s.log.entries;
    match Log.lookup left s.log.entries,Log.lookup right s.log.entries with
    | Some _,Some _ -> ()
    | _ -> ()
