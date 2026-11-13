module TLS.StoreShape

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module I = TLS.StoreInvariant
module Log = TLS.Log
module B = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let key_width (h:H.raw) (key:secret) : prop =
  match H.algorithm h with | None -> True | Some a -> L.length key == width a

unfold let bounded (#n:name) (limit:nat) (s:K.state n) : prop =
  forall (h:H.raw).
    match s.keys h with
    | None -> True
    | Some key -> H.valid h /\ H.name_of h == n /\ H.level h <= limit /\ key_width h key.value

let monotone (#n:name) (lower upper:nat) (s:K.state n)
  : Lemma
      (requires bounded lower s /\ lower <= upper)
      (ensures bounded upper s)
  = ()

let same_algorithm (h target:H.handle) (value:secret)
  : Lemma
      (requires H.name_of h == H.name_of target /\ key_width h value /\ key_width target value)
      (ensures H.algorithm h == H.algorithm target)
  = H.algorithm_shape h;
    H.algorithm_shape target;
    match H.algorithm h,H.algorithm target with
    | Some a,Some b -> width_injective a b
    | _ -> ()

let install_bounded (#n:name) (limit:nat) (s:K.state n) (h target:Log.named_handle n)
  (honest:bool) (value:secret) (log:Log.log n)
  : Lemma
      (requires bounded limit s /\ H.level h <= limit /\ key_width h value)
      (ensures bounded limit (K.install s h target honest value log))
  = let per_key (other:H.raw) : Lemma
      (match (K.install s h target honest value log).keys other with
       | None -> True
       | Some key ->
         H.valid other /\ H.name_of other == n /\ H.level other <= limit /\ key_width other key.value)
      = if target = h && other = h then () else () in
    FStar.Classical.forall_intro per_key

let commit_bounded (#n:name) (limit:nat) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires bounded limit s /\ H.level h <= limit /\ key_width h value)
      (ensures D.supported (K.commit p m h honest value s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (_,next) -> bounded limit next))
  = match Log.unq p m h honest value s.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log -> install_bounded limit s h target honest value log

let set_bounded (#n:name) (limit:nat) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires bounded limit s /\ H.level h <= limit)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (_,next) -> bounded limit next))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      assert (key_width h key.value);
      match Log.query h s.log with
      | Some _ -> ()
      | None ->
        if ideal && honest then (
          uniform_length (L.length key.value);
          let per_key (fresh:secret{L.length fresh == L.length key.value}) : Lemma
            (D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with
               | E.Win -> True
               | E.Normal (_,next) -> bounded limit next))
            = commit_bounded limit p m h honest fresh s in
          FStar.Classical.forall_intro per_key;
          D.supported_mono (uniform (L.length key.value))
            (fun fresh -> L.length fresh == L.length key.value)
            (fun fresh -> D.supported (K.commit p m h honest fresh s)
              (fun outcome -> match outcome with
               | E.Win -> True
               | E.Normal (_,next) -> bounded limit next));
          D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit p m h honest fresh s)
            (fun outcome -> match outcome with
             | E.Win -> True
             | E.Normal (_,next) -> bounded limit next)
        ) else commit_bounded limit p m h honest key.value s
    )

let stored_target_bounded (#n:name) (limit:nat) (target:H.handle) (s:K.state n)
  : Lemma
      (requires bounded limit s /\ I.stored_target target s)
      (ensures H.level target <= limit)
  = match s.keys target with | None | Some _ -> ()

let get_shape (#n:name) (limit:nat) (h:H.handle) (value:secret) (honest:bool) (s:K.state n)
  : Lemma
      (requires bounded limit s /\
        K.get h s == D.Return ({K.algorithm=H.algorithm h; K.value=value},honest))
      (ensures H.name_of h == n /\ H.level h <= limit /\ key_width h value)
  = match s.keys h with | None | Some _ -> ()

let commit_preserves_algorithm (#n:name) (limit:nat) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires bounded limit s /\ I.consistent s /\ Log.query h s.log == None /\
        H.level h <= limit /\ key_width h value)
      (ensures D.supported (K.commit p m h honest value s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (target,_) -> H.algorithm target == H.algorithm h))
  = commit_bounded limit p m h honest value s;
    I.commit_consistent p m h honest value s;
    let per_result (outcome:E.result (H.handle & K.state n){
        (match outcome with | E.Win -> True | E.Normal (_,next) -> bounded limit next) /\
        (match outcome with
         | E.Win -> True
         | E.Normal (target,next) -> I.consistent next /\
           K.get target next == D.Return ({K.algorithm=H.algorithm target; K.value=value},honest))})
      : Lemma
          (match outcome with | E.Win -> True
           | E.Normal (target,_) -> H.algorithm target == H.algorithm h)
      = match outcome with
        | E.Win -> ()
        | E.Normal (target,next) ->
          get_shape limit target value honest next;
          same_algorithm h target value in
    FStar.Classical.forall_intro per_result;
    D.supported_conj (K.commit p m h honest value s)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> bounded limit next)
      (fun outcome -> match outcome with
       | E.Win -> True
       | E.Normal (target,next) -> I.consistent next /\
         K.get target next == D.Return ({K.algorithm=H.algorithm target; K.value=value},honest));
    D.supported_mono (K.commit p m h honest value s)
      (fun outcome ->
        (match outcome with | E.Win -> True | E.Normal (_,next) -> bounded limit next) /\
        (match outcome with
         | E.Win -> True
         | E.Normal (target,next) -> I.consistent next /\
           K.get target next == D.Return ({K.algorithm=H.algorithm target; K.value=value},honest)))
      (fun outcome -> match outcome with | E.Win -> True
       | E.Normal (target,_) -> H.algorithm target == H.algorithm h)

let set_returns_bounded (#n:name) (limit:nat) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires bounded limit s /\ I.consistent s /\ H.level h <= limit)
      (ensures D.supported (K.set ideal p m level h honest key s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (target,next) -> bounded limit next /\ H.level target <= limit))
  = set_bounded limit ideal p m level h honest key s;
    I.set_consistent ideal p m level h honest key s;
    let per_result (outcome:E.result (H.handle & K.state n){
       (match outcome with
        | E.Win -> True
        | E.Normal (_,next) -> bounded limit next) /\
       (match outcome with
        | E.Win -> True
        | E.Normal (target,next) -> I.consistent next /\ I.stored_target target next)})
      : Lemma
       (match outcome with
        | E.Win -> True
        | E.Normal (target,next) -> bounded limit next /\ H.level target <= limit)
      = match outcome with
        | E.Win -> ()
        | E.Normal (target,next) ->
          stored_target_bounded limit target next in
    FStar.Classical.forall_intro per_result;
    D.supported_conj (K.set ideal p m level h honest key s)
      (fun outcome -> match outcome with | E.Win -> True | E.Normal (_,next) -> bounded limit next)
      (fun outcome -> match outcome with
       | E.Win -> True | E.Normal (target,next) -> I.consistent next /\ I.stored_target target next);
    D.supported_mono (K.set ideal p m level h honest key s)
      (fun outcome ->
        (match outcome with | E.Win -> True | E.Normal (_,next) -> bounded limit next) /\
        (match outcome with
         | E.Win -> True | E.Normal (target,next) -> I.consistent next /\ I.stored_target target next))
      (fun outcome -> match outcome with
       | E.Win -> True | E.Normal (target,next) -> bounded limit next /\ H.level target <= limit)

let seed_bounded (#n:name) (limit:nat) (h:Log.named_handle n) (value:secret) (s:K.state n)
  : Lemma
      (requires bounded limit s /\ H.level h <= limit /\ key_width h value)
      (ensures bounded limit (B.seed h value s))
  = install_bounded limit s h h false value
      (Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log);
    assert (B.seed h value s ==
      K.install s h h false value
        (Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log))
      by (FStar.Tactics.trefl ())

let seed_three_bounded (#n:name) (h1 h2 h3:Log.named_handle n) (v1 v2 v3:secret)
  : Lemma
      (requires H.level h1 == 0 /\ H.level h2 == 0 /\ H.level h3 == 0 /\
        key_width h1 v1 /\ key_width h2 v2 /\ key_width h3 v3)
      (ensures bounded 0 (B.seed h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))))
  = seed_bounded 0 h3 v3 (K.empty n);
    seed_bounded 0 h2 v2 (B.seed h3 v3 (K.empty n));
    seed_bounded 0 h1 v1 (B.seed h2 v2 (B.seed h3 v3 (K.empty n)))

let initial_bounded (n:name) : Lemma (bounded 0 (B.initial_store n)) =
  match n with
  | PSK -> seed_three_bounded #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | DH -> seed_three_bounded #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_IKM -> seed_three_bounded #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
      (zeros 256) (zeros 384) (zeros 512)
  | ZERO_SALT -> seed_bounded 0 H.ZeroSalt [false] (K.empty n)
  | _ -> ()
