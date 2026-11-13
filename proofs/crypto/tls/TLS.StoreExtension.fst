module TLS.StoreExtension

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module I = TLS.StoreInvariant
module Log = TLS.Log
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extends (#n:name) (before after:K.state n) : prop =
  forall h. match before.keys h with
  | None -> True
  | Some value -> after.keys h == Some value

let reflexive (#n:name) (s:K.state n) : Lemma (extends s s) = ()

let transitive (#n:name) (first middle last:K.state n)
  : Lemma
      (requires extends first middle /\ extends middle last)
      (ensures extends first last)
  = let per_key (h:H.raw) : Lemma
      (match first.keys h with | None -> True | Some value -> last.keys h == Some value)
      = match first.keys h with | None | Some _ -> () in
    FStar.Classical.forall_intro per_key

let lookup (#n:name) (before after:K.state n) (h:H.raw) (value:K.stored)
  : Lemma
      (requires extends before after /\ before.keys h == Some value)
      (ensures after.keys h == Some value)
  = ()

let install (#n:name) (s:K.state n) (h target:Log.named_handle n)
  (honest:bool) (value:secret) (log:Log.log n)
  : Lemma
      (requires s.keys h == None)
      (ensures extends s (K.install s h target honest value log))
  = let per_key (other:H.raw) : Lemma
      (match s.keys other with | None -> True
       | Some old -> (K.install s h target honest value log).keys other == Some old)
      = if other = h then () else () in
    FStar.Classical.forall_intro per_key

let commit (#n:name) (p:Log.pattern) (m:Log.mapping) (h:Log.named_handle n)
  (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires I.backed s /\ Log.query h s.log == None)
      (ensures D.supported (K.commit p m h honest value s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> extends s next))
  = I.fresh_has_no_key s h;
    match Log.unq p m h honest value s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log -> install s h target honest value log

let set (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires I.backed s)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> extends s next))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h s.log with
      | Some _ -> reflexive s
      | None ->
        if ideal && honest then (
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> extends s next))
            = commit p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> extends s next));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> extends s next)
        ) else commit p m h honest key.value s
    )

let log_extends (#n:name) (before after:K.state n) : prop =
  forall h (old:Log.entry n).
    Log.lookup h before.log.entries == Some old ==> Log.lookup h after.log.entries == Some old

let log_reflexive (#n:name) (s:K.state n) : Lemma (log_extends s s) = ()

let log_query (#n:name) (before after:K.state n) (h:H.raw) (target:H.handle)
  : Lemma
      (requires log_extends before after /\ Log.query h before.log == Some target)
      (ensures Log.query h after.log == Some target)
  = match Log.lookup h before.log.entries with | None | Some _ -> ()

let commit_log (#n:name) (p:Log.pattern) (m:Log.mapping) (h:Log.named_handle n)
  (honest:bool) (key:secret) (s:K.state n)
  : Lemma
      (requires Log.query h s.log == None)
      (ensures D.supported (K.commit p m h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> log_extends s next))
  = Log.query_none h s.log;
    Log.unq_entry_update p m h honest key s.log;
    match Log.unq p m h honest key s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      let per_lookup (other:H.raw) (old:Log.entry n) : Lemma
        (Log.lookup other s.log.entries == Some old ==>
          Log.lookup other (K.install s h target honest key log).log.entries == Some old)
        = if Log.lookup other s.log.entries = Some old then
            Log.lookup_put_other
              {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} other s.log in
      FStar.Classical.forall_intro (fun other -> FStar.Classical.forall_intro (per_lookup other))

let set_log (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> log_extends s next))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h s.log with
      | Some _ -> log_reflexive s
      | None ->
        if ideal && honest then (
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> log_extends s next))
            = commit_log p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> log_extends s next));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> log_extends s next)
        ) else commit_log p m h honest key.value s
    )

let query_update (#n:name) (h target:H.handle) (before after:K.state n) : prop =
  forall other. Log.query other after.log ==
    (if other = h then Some target else Log.query other before.log)

let commit_query (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (key:secret) (s:K.state n)
  : Lemma
      (D.supported (K.commit p m h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (target,next) -> query_update h target s next))
  = Log.unq_entry_update p m h honest key s.log;
    match Log.unq p m h honest key s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      let entry = {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key} in
      let per_other (other:H.raw) : Lemma
        (Log.query other (K.install s h target honest key log).log ==
          (if other = h then Some target else Log.query other s.log))
        = if other = h then Log.lookup_put entry s.log
          else Log.lookup_put_other entry other s.log in
      FStar.Classical.forall_intro per_other

let set_query (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (target,next) -> query_update h target s next))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          K.set_fresh ideal p m level h honest key s;
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (target,next) -> query_update h target s next))
            = commit_query p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (target,next) -> query_update h target s next));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (target,next) -> query_update h target s next)
        ) else commit_query p m h honest key.value s
    )

let set_frame (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n) (other:H.raw)
  : Lemma
      (requires other <> h)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.keys other == s.keys other))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          K.set_fresh ideal p m level h honest key s;
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.keys other == s.keys other))
            = K.commit_frame p m h honest fresh s other in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.keys other == s.keys other));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> next.keys other == s.keys other)
        ) else K.commit_frame p m h honest key.value s other
    )
