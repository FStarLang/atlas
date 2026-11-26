module Atlas.KeySchedule.ActiveAppCollisionFrame

module L = TLS.Log
module H = TLS.Handles
module S = TLS.Secrets
module K = TLS.Store
module D = SSProve.Distribution
module E = SSProve.Stopped

// Delete the nominated entry, not every entry carrying its value. All
// other collision checks, including chosen/chosen collisions, remain live.
let erase (#n:TLS.Types.name) (h:L.named_handle n) (db:L.log n) : L.log n =
  {db with entries=L.remove h db.entries}

private let rec absent (#n:TLS.Types.name) (h:L.named_handle n) (es:list (L.entry n)) :
  Lemma (requires L.lookup h es == None) (ensures L.remove h es == es) (decreases es) =
  match es with | [] -> () | _::tl -> absent h tl

private let rec twice (#n:TLS.Types.name) (h j:L.named_handle n) (es:list (L.entry n)) :
  Lemma (L.remove h (L.remove j es) == L.remove j (L.remove h es)) (decreases es) =
  match es with | [] -> () | _::tl -> twice h j tl

let inserted (#n:TLS.Types.name) (h:L.named_handle n) (db:L.log n) (q:L.entry n{q.source <> h}) :
  Lemma (erase h (L.put q db) == L.put q (erase h db)) = twice h q.source db.entries

let seeded (#n:TLS.Types.name) (h:L.named_handle n) (db:L.log n{L.query h db == None}) (v:S.secret) :
  Lemma (erase h (L.put {L.source=h;target=h;honest=true;value=v} db) == db) =
  L.query_none h db; absent h db.entries

let protected (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (db:L.log n) =
  forall (e:L.entry n). FStar.List.Tot.mem e db.entries /\ e.source == h ==> e.value == key

private let rec erase_collision (#n:TLS.Types.name) (h:L.named_handle n) (key v:S.secret)
  (level:nat) (hon:bool) (es:list (L.entry n)) :
  Lemma (requires forall (e:L.entry n). FStar.List.Tot.mem e es /\ e.source == h ==> e.value == key)
    (ensures (let actual = L.collision_action L.F level hon v es in
      let reference = L.collision_action L.F level hon v (L.remove h es) in
      (reference == L.Abort ==> actual == L.Abort) /\ (v <> key ==> actual == reference)))
    (decreases es) =
  match es with | [] -> () | e::tl ->
    erase_collision h key v level hon tl;
    if e.source = h then assert (e.value == key)

private let rec no_mapping (#n:TLS.Types.name) (es:list (L.entry n)) (level:nat) (hon:bool) (v:S.secret) (used:bool) :
  Lemma (L.find_mapping L.NoMap level hon v used es == None) (decreases es) =
  match es with | [] -> () | _::tl -> no_mapping tl level hon v used

private let unq (#n:TLS.Types.name) (h:L.named_handle n) (hon:bool) (v:S.secret) (db:L.log n) :
  Lemma (L.unq L.F L.NoMap h hon v db == L.check_collision L.F h hon v db) =
  no_mapping db.entries (H.level h) hon v (FStar.List.Tot.mem v db.mapped)

let slot (#n:TLS.Types.name) (h:L.named_handle n) (st:K.state n) : K.state n =
  {keys=(fun j -> if j = h then None else st.keys j);log=erase h st.log}

let commit (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (st:K.state n{protected h key st.log})
  (j:L.named_handle n{j <> h}) (hon:bool) (v:S.secret) :
  Lemma (let ref = K.commit L.F L.NoMap j hon v (slot h st) in let real = K.commit L.F L.NoMap j hon v st in
    (ref == D.Abort ==> real == D.Abort) /\
    (v <> key ==> (real == D.Abort <==> ref == D.Abort)) /\
    (v <> key /\ ~(ref == D.Abort) ==>
      (let e:L.entry n = {source=j;target=j;honest=hon;value=v} in
       let next = K.install st j j hon v (L.put e st.log) in
       let base = slot h st in let other = K.install base j j hon v (L.put e base.log) in
       real == D.Return (E.Normal (j,next)) /\ ref == D.Return (E.Normal (j,other)) /\
       (slot h next).log == other.log /\ (forall k. (slot h next).keys k == other.keys k)))) =
  erase_collision h key v (H.level j) hon st.log.entries;
  unq j hon v st.log; unq j hon v (erase h st.log);
  inserted h st.log {source=j;target=j;honest=hon;value=v};
  let rec never_win (es:list (L.entry n)) : Lemma (ensures L.collision_action L.F (H.level j) hon v es <> L.Win) (decreases es) =
    match es with | [] -> () | _::tl -> never_win tl in
  never_win st.log.entries; never_win (erase h st.log).entries

private let rec all_other (#n:TLS.Types.name) (h:L.named_handle n) (es:list (L.entry n)) :
  Lemma (ensures forall (e:L.entry n). FStar.List.Tot.mem e (L.remove h es) ==> e.source <> h)
    (decreases es) =
  match es with | [] -> () | _::tl -> all_other h tl

private let rec remove_subset (#n:TLS.Types.name) (j:L.named_handle n) (es:list (L.entry n)) :
  Lemma (ensures forall e. FStar.List.Tot.mem e (L.remove j es) ==> FStar.List.Tot.mem e es)
    (decreases es) =
  match es with | [] -> () | _::tl -> remove_subset j tl

let tagged_at_seed (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (db:L.log n) :
  Lemma (protected h key (L.put {L.source=h;target=h;honest=true;value=key} db)) =
  all_other h db.entries

let tagged_after (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (db:L.log n{protected h key db})
  (e:L.entry n{e.source <> h}) : Lemma (protected h key (L.put e db)) =
  remove_subset e.source db.entries

// On a previously unseen address, a successful reference insertion can be
// lost only if it proposed the hidden key. Reads and repeats use no guess.
let miss (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (st:K.state n{protected h key st.log})
  (j:L.named_handle n{j <> h}) (hon:bool) (v:S.secret) :
  Lemma (let ref = K.commit L.F L.NoMap j hon v (slot h st) in let real = K.commit L.F L.NoMap j hon v st in
    (real == D.Abort /\ ~(ref == D.Abort)) ==> v == key) =
  commit h key st j hon v

let related (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (real base:K.state n) =
  protected h key real.log /\ L.query h real.log == Some h /\
  real.keys h == Some {K.value=key;honest=true} /\
  base.log == (slot h real).log /\ (forall k. base.keys k == (slot h real).keys k)

let at_seed (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (base:K.state n)
  : Lemma (requires L.query h base.log == None /\ base.keys h == None)
    (ensures (let db = L.put {L.source=h;target=h;honest=true;value=key} base.log in
      related h key (K.install base h h true key db) base)) =
  seeded h base.log key; tagged_at_seed h key base.log;
  L.lookup_put {L.source=h;target=h;honest=true;value=key} base.log

let after_insert (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (real base:K.state n{related h key real base})
  (j:L.named_handle n{j <> h}) (hon:bool) (v:S.secret) :
  Lemma (let e:L.entry n = {source=j;target=j;honest=hon;value=v} in
    related h key (K.install real j j hon v (L.put e real.log)) (K.install base j j hon v (L.put e base.log))) =
  let e:L.entry n = {source=j;target=j;honest=hon;value=v} in
  inserted h real.log e; tagged_after h key real.log e; L.lookup_put_other e h real.log

let clean (#n:TLS.Types.name) (key:S.secret) (st:K.state n) = None? (L.find_collision key false st.log.entries)

let clean_insert (#n:TLS.Types.name) (key:S.secret) (base:K.state n) (j:L.named_handle n{L.query j base.log == None})
  (hon:bool) (v:S.secret) :
  Lemma (let e:L.entry n = {source=j;target=j;honest=hon;value=v} in
    clean key (K.install base j j hon v (L.put e base.log)) == (v <> key && clean key base)) =
  L.query_none j base.log; absent j base.log.entries

let queries (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (real base:K.state n{related h key real base})
  (j:L.named_handle n{j <> h}) : Lemma (L.query j real.log == L.query j base.log) =
  L.lookup_remove_other h j real.log.entries

open FStar.Real

private let rec present (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret) (es:list (L.entry n))
  (e:L.entry n{L.lookup h es == Some e /\ e.value == key}) (j:L.named_handle n) (hon:bool) :
  Lemma (ensures L.collision_action L.F (H.level j) hon key es == L.Abort) (decreases es) =
  match es with | q::tl -> if q.value <> key then present h key tl e j hon

// No probability loss on this step: the delayed-key execution accounts
// for the extra abort by scoring the new reference state only if clean.
let guarded_commit (#n:TLS.Types.name) (h:L.named_handle n) (key:S.secret)
  (real base:K.state n{related h key real base /\ clean key base})
  (j:L.named_handle n{j <> h /\ L.query j base.log == None}) (hon:bool) (v:S.secret)
  (f g:E.result (H.handle & K.state n) -> Tot FStar.Real.real) :
  Lemma (requires forall a r b. related h key r b /\ clean key b ==> f (E.Normal (a,r)) == g (E.Normal (a,b)))
    (ensures D.expect (K.commit L.F L.NoMap j hon v real) f ==
      D.expect (K.commit L.F L.NoMap j hon v base)
        (fun out -> match out with | E.Win -> 0.0R | E.Normal (_,st) -> if clean key st then g out else 0.0R)) =
  let e:L.entry n = {source=j;target=j;honest=hon;value=v} in
  commit h key real j hon v; unq j hon v base.log; unq j hon v real.log;
  after_insert h key real base j hon v; clean_insert key base j hon v;
  let rec not_win es : Lemma (ensures L.collision_action L.F (H.level j) hon v es <> L.Win) (decreases es) =
    match es with | [] -> () | _::tl -> not_win tl in
  not_win base.log.entries; not_win real.log.entries;
  if v = key then (
    let Some old = L.lookup h real.log.entries in
    L.lookup_member h real.log.entries;
    assert (old.source == h /\ old.value == key);
    present h key real.log.entries old j hon)
  else erase_collision h key v (H.level j) hon real.log.entries;
  match L.collision_action L.F (H.level j) hon v base.log.entries with
  | L.Abort -> ()
  | L.Allow ->
    let r = K.install real j j hon v (L.put e real.log) in
    let b = K.install base j j hon v (L.put e base.log) in
    if v <> key then assert (f (E.Normal (j,r)) == g (E.Normal (j,b)))
