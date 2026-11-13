module TLS.KeyCode

open FStar.Real
open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module L = FStar.List.Tot
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type request (n:name) =
  | Read : H.handle -> request n
  | Write : H.handle -> K.stored -> request n
  | Query : H.handle -> request n
  | Unique : Log.named_handle n -> bool -> secret -> request n

unfold let response (#n:name) (q:request n) : Type0 =
  match q with
  | Read _ -> option K.stored
  | Write _ _ -> unit
  | Query _ -> option H.handle
  | Unique _ _ _ -> H.handle

let step (#n:name) (p:Log.pattern) (m:Log.mapping) (q:request n) (s:K.state n)
  : D.dist (E.result (response q & K.state n)) =
  match q as q' returns D.dist (E.result (response q' & K.state n)) with
  | Read h -> D.Return (E.Normal (s.keys h,s))
  | Write h key ->
    D.Return (E.Normal ((),{s with keys=(fun other -> if other = h then Some key else s.keys other)}))
  | Query h -> D.Return (E.Normal (Log.query h s.log,s))
  | Unique h honest key ->
    (match Log.unq p m h honest key s.log with
     | Log.Rejected -> D.Abort
     | Log.Won -> D.Return E.Win
     | Log.Logged target log -> D.Return (E.Normal (target,{s with log=log})))

let commit (#n:name) (h:Log.named_handle n) (honest:bool) (key:secret)
  : O.code (request n) response H.handle =
  O.Call (Unique h honest key) (fun target ->
    if target = h
    then O.Call (Write h {K.value=key; K.honest=honest}) (fun _ -> O.Ret h)
    else O.Ret target)

let set (#n:name) (ideal:bool) (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged)
  : O.code (request n) response H.handle =
  if H.name_of h <> n || not (K.acceptable h key) ||
     (match level with | None -> false | Some l -> H.level h <> l)
  then O.Fail
  else O.Call (Query h) (fun existing ->
    match existing with
    | Some target -> O.Ret target
    | None ->
      if ideal && honest
      then O.bind (O.sample (uniform (L.length key.value))) (fun fresh -> commit h honest fresh)
      else commit h honest key.value)

let get (#n:name) (h:H.handle) : O.code (request n) response (K.tagged & bool) =
  if H.name_of h <> n then O.Fail
  else O.Call (Read h) (fun stored ->
    match stored with
    | None -> O.Fail
    | Some key -> O.Ret ({K.algorithm=H.algorithm h; K.value=key.value},key.honest))

let get_sound (#n:name) (p:Log.pattern) (m:Log.mapping) (h:H.handle) (s:K.state n)
  : Lemma
      (E.run (get h) (step p m) s ==
       D.map (fun key -> E.Normal (key,s)) (K.get h s))
  = if H.name_of h <> n then ()
    else (
      E.call_normal #(request n) #(K.tagged & bool) #(K.state n) #response (Read h)
        (fun stored -> match stored with
         | None -> O.Fail
         | Some key -> O.Ret ({K.algorithm=H.algorithm h; K.value=key.value},key.honest))
        (step p m) s s (s.keys h);
      match s.keys h with | None | Some _ -> ()
    )

let commit_logged (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (key:secret) (s:K.state n)
  (target:Log.named_handle n) (log:Log.log n)
  : Lemma
      (requires Log.unq p m h honest key s.log == Log.Logged target log)
      (ensures E.run (commit h honest key) (step p m) s ==
        D.Return (E.Normal (target,K.install s h target honest key log)))
  = E.call_normal #(request n) #H.handle #(K.state n) #response (Unique h honest key)
      (fun target ->
        if target = h
        then O.Call (Write h {K.value=key; K.honest=honest}) (fun _ -> O.Ret h)
        else O.Ret target)
      (step p m) s {s with log=log} target;
    if target = h then (
      assert (step p m (Write h {K.value=key; K.honest=honest}) {s with log=log} ==
        D.Return (E.Normal ((),K.install s h h honest key log)))
        by (FStar.Tactics.trefl ());
      E.call_normal #(request n) #H.handle #(K.state n) #response
        (Write h {K.value=key; K.honest=honest}) (fun _ -> O.Ret h)
        (step p m) {s with log=log}
        (K.install s h target honest key log) ()
    )

let commit_sound (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (key:secret) (s:K.state n)
  : Lemma (E.run (commit h honest key) (step p m) s == K.commit p m h honest key s)
  = match Log.unq p m h honest key s.log with
    | Log.Rejected -> ()
    | Log.Won ->
      E.terminal_win #(request n) #H.handle #(K.state n) #response (Unique h honest key)
        (fun target ->
          if target = h
          then O.Call (Write h {K.value=key; K.honest=honest}) (fun _ -> O.Ret h)
          else O.Ret target)
        (step p m) s
    | Log.Logged target log -> commit_logged p m h honest key s target log

let set_sound (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  (test:E.result (H.handle & K.state n) -> Tot real)
  : Lemma
      (D.expect (E.run (set ideal level h honest key) (step p m) s) test ==
       D.expect (K.set ideal p m level h honest key s) test)
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      E.call_normal #(request n) #H.handle #(K.state n) #response (Query h)
        (fun existing -> match existing with
         | Some target -> O.Ret target
         | None ->
           if ideal && honest then
             O.bind (O.sample (uniform (L.length key.value))) (fun fresh -> commit h honest fresh)
           else commit h honest key.value)
        (step p m) s s (Log.query h s.log);
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          E.run_sample_bind #(request n) #secret #H.handle #(K.state n) #response
            (uniform (L.length key.value)) (fun fresh -> commit h honest fresh)
            (step p m) s test;
          D.expect_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s) test;
          let per_key (fresh:secret) : Lemma
            (D.expect (E.run (commit h honest fresh) (step p m) s) test ==
             D.expect (K.commit p m h honest fresh s) test)
            = commit_sound p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.expect_ext (uniform (L.length key.value))
            (fun fresh -> D.expect (E.run (commit h honest fresh) (step p m) s) test)
            (fun fresh -> D.expect (K.commit p m h honest fresh s) test)
        ) else commit_sound p m h honest key.value s
    )

let allowed (#n:name) (accessible:H.handle -> bool) (q:request n) : bool =
  match q with | Read h | Write h _ -> accessible h | Query _ | Unique _ _ _ -> true

let commit_access (#n:name) (accessible:H.handle -> bool)
  (h:Log.named_handle n) (honest:bool) (key:secret)
  : Lemma
      (requires accessible h)
      (ensures Access.uses (commit h honest key) (allowed accessible))
  = Access.call #(request n) #H.handle #response (Unique h honest key)
      (fun target -> if target = h
        then O.Call (Write h {K.value=key; K.honest=honest}) (fun _ -> O.Ret h)
        else O.Ret target)
      (allowed accessible)
      (fun target -> if target = h then
        Access.call #(request n) #H.handle #response
          (Write h {K.value=key; K.honest=honest}) (fun _ -> O.Ret h) (allowed accessible) (fun _ -> ()))

let set_access (#n:name) (accessible:H.handle -> bool)
  (ideal:bool) (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged)
  : Lemma
      (requires accessible h)
      (ensures Access.uses (set #n ideal level h honest key) (allowed #n accessible))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else
      Access.call #(request n) #H.handle #response (Query h)
        (fun existing -> match existing with
         | Some target -> O.Ret target
         | None ->
           if ideal && honest then
             O.bind (O.sample (uniform (L.length key.value))) (fun fresh -> commit h honest fresh)
           else commit h honest key.value)
        (allowed accessible)
        (fun existing -> match existing with
         | Some _ -> ()
         | None ->
           if ideal && honest then (
             Access.sample #(request n) #secret #response (uniform (L.length key.value)) (allowed accessible);
             FStar.Classical.forall_intro (commit_access #n accessible h honest);
             Access.bind #(request n) #secret #H.handle #response
               (O.sample (uniform (L.length key.value))) (fun fresh -> commit h honest fresh) (allowed accessible)
           ) else commit_access #n accessible h honest key.value)
