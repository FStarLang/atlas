module Atlas.KeySchedule.ActiveAppSealedCoupling

// Erasing deferred application keys. The stream execution draws each
// honest 256-bit CAT/SAT key at a vacant address from a stream fixed in
// advance. The erased execution only remembers which addresses were
// hidden, in order, and never looks at the stream. For a fixed stream the
// two executions agree on every outcome whose deferred values are clean,
// and an erased execution that becomes dirty stays dirty. Programs that do
// not read sealed addresses cannot tell the difference.

open TLS.Types
open FStar.Real
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module T = Atlas.KeySchedule.ActiveAppSealedTable
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module F = TLS.OutputFunctionality
module K = TLS.Store
module H = TLS.Handles
module L = TLS.Log
module S = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Ho = SSProve.Hoare
module Q = SSProve.QueryBound
module N = TLS.Dependencies
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

type zstate = F.state & list H.output_handle

let zkeep (#r:Type0) (hid:list H.output_handle) (z:E.result (r & F.state)) : E.result (r & zstate) =
  match z with | E.Win -> E.Win | E.Normal (v,b) -> E.Normal (v,(b,hid))

let zcarry (#r:Type0) (hid:list H.output_handle) (d:D.dist (E.result (r & F.state))) : D.dist (E.result (r & zstate)) =
  D.map (zkeep hid) d

let zcarried (#r:Type0) (hid:list H.output_handle) (d:D.dist (E.result (r & F.state))) (g:E.result (r & zstate) -> Tot real) :
  Lemma (D.expect (zcarry hid d) g == D.expect d (fun z -> g (zkeep hid z))) =
  D.expect_map d (zkeep hid) g

let zstep (q:F.request) (z:zstate) : D.dist (E.result (F.response q & zstate)) =
  let base = fst z in let hid = snd z in
  match q as q' returns D.dist (E.result (F.response q' & zstate)) with
  | F.Fresh h ->
    if List.mem h hid then D.Return (E.Normal ((),z))
    else if KS.sealed h && KS.vacant h base then D.Return (E.Normal ((),(base,hid @ [h])))
    else zcarry hid (F.step (F.Fresh h) base)
  | F.Chosen h v ->
    if List.mem h hid then
      (if K.acceptable h {K.algorithm=H.algorithm h;K.value=v} then D.Return (E.Normal ((),z)) else D.Abort)
    else zcarry hid (F.step (F.Chosen h v) base)
  | F.Read h -> if List.mem h hid then D.Abort else zcarry hid (F.step (F.Read h) base)

let rec assign (hid:list H.output_handle) (l:list S.secret) : T.assignment =
  match hid with
  | [] -> []
  | h::hs -> (match l with | [] -> [] | v::vs -> (h,v) :: assign hs vs)

let rec drop (k:nat) (l:list S.secret) : list S.secret =
  if k = 0 then l else match l with | [] -> [] | _::t -> drop (k-1) t

let rec assign_next (hid:list H.output_handle) (l:list S.secret) (h:H.output_handle) (v:S.secret) (rest:list S.secret) :
  Lemma (requires drop (List.length hid) l == v::rest)
    (ensures List.length hid < List.length l /\ assign (hid @ [h]) l == assign hid l @ [(h,v)] /\
      drop (List.length (hid @ [h])) l == rest) (decreases hid) =
  List.append_length hid [h];
  match hid with
  | [] -> ()
  | _::hs -> (match l with | [] -> () | _::vs -> assign_next hs vs h v rest)

let rec assign_any (hid:list H.output_handle) (l:list S.secret) (h:H.output_handle) :
  Lemma (ensures assign (hid @ [h]) l == assign hid l \/ (exists v. assign (hid @ [h]) l == assign hid l @ [(h,v)])) (decreases hid) =
  match hid with
  | [] -> (match l with | [] -> () | v::_ -> assert (assign [h] l == assign [] l @ [(h,v)]))
  | _::hs -> (match l with | [] -> () | _::vs -> assign_any hs vs h)

let rec hides_assign (hid:list H.output_handle) (l:list S.secret) (j:H.output_handle) :
  Lemma (requires List.length hid <= List.length l) (ensures T.hides (assign hid l) j == List.mem j hid) (decreases hid) =
  match hid with | [] -> () | _::hs -> (match l with | _::vs -> hides_assign hs vs j)

let rec assign_mem (hid:list H.output_handle) (l:list S.secret) (p:H.output_handle & S.secret) :
  Lemma (ensures List.mem p (assign hid l) ==> List.mem (fst p) hid) (decreases hid) =
  match hid with | [] -> () | _::hs -> (match l with | [] -> () | _::vs -> assign_mem hs vs p)

// No honest key sits at a sealed address of the erased store.
let lonely (base:F.state) : prop =
  forall (h:H.output_handle). KS.sealed h ==>
    (match (base (H.name_of h)).K.keys h with | Some k -> k.K.honest == false | None -> True)

let rel (l0:list S.secret) (s:KS.sstate) (z:zstate) : prop =
  List.length (snd z) <= List.length l0 /\ snd s == drop (List.length (snd z)) l0 /\
  T.table (assign (snd z) l0) (fst s) (fst z) /\ (forall h. List.mem h (snd z) ==> KS.sealed h) /\ lonely (fst z)

let clean (l0:list S.secret) (z:zstate) : bool = T.clean (assign (snd z) l0) (fst z)

let rec strip_none (#n:name) (es:list (L.entry n)) : Lemma (ensures T.strip [] es == es) (decreases es) =
  match es with | [] -> () | _::t -> strip_none t

let initial (l0:list S.secret) (db:F.state) :
  Lemma (requires lonely db) (ensures rel l0 (db,l0) (db,[]) /\ clean l0 (db,[])) =
  let each (n:N.output_name) : Lemma (T.row [] n (db n) (db n)) =
    if n = CAT || n = SAT then strip_none (db n).K.log.L.entries in
  FStar.Classical.forall_intro each

type ztest (a:Type0) = Slots.test a zstate

let agrees (#a:Type0) (l0:list S.secret) (k:nat) (f:Slots.test a KS.sstate) (g:ztest a) =
  forall (v:a) s z. rel l0 s z /\ clean l0 z /\ k <= List.length (snd s) ==> f (E.Normal (v,s)) == g (E.Normal (v,z))

let guard (#a:Type0) (l0:list S.secret) (g:ztest a) (v:E.result (a & zstate)) : real =
  match v with | E.Win -> 0.0R | E.Normal (_,z) -> if clean l0 z then g v else 0.0R

let allowed (q:F.request) : bool = match q with | F.Read h -> not (KS.sealed h) | _ -> true

let rec unread (#a:Type0) (code:KS.program a) : Tot prop (decreases code) =
  match code with | O.Ret _ | O.Fail -> True
  | O.Flip l r | O.Choose _ l r -> unread l /\ unread r
  | O.Call q k -> allowed q /\ (forall v. unread (k v))

let rel_ext (l0:list S.secret) (s s':KS.sstate) (z z':zstate) :
  Lemma (requires rel l0 s z /\ (forall m. fst s' m == fst s m) /\ snd s' == snd s /\
      (forall m. fst z' m == fst z m) /\ snd z' == snd z)
    (ensures rel l0 s' z' /\ clean l0 z' == clean l0 z) =
  T.unused_ext (assign (snd z) l0) (fst z) (fst z')

let hidden_query (l0:list S.secret) (s:KS.sstate) (z:zstate) (h:H.output_handle) :
  Lemma (requires rel l0 s z /\ List.mem h (snd z))
    (ensures L.query h ((fst s) (H.name_of h)).K.log == Some h) =
  let asg = assign (snd z) l0 in let n = H.name_of h in
  hides_assign (snd z) l0 h; T.hides_mem asg h;
  assert (T.row asg n (fst s n) (fst z n))

let hidden_repeat (l0:list S.secret) (s:KS.sstate) (z:zstate) (h:H.output_handle) (hon:bool) (v:S.secret)
  (b:nat) (f:Slots.test unit KS.sstate) (g:ztest unit) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ List.mem h (snd z) /\ agrees l0 b f g /\ b <= List.length (snd s))
    (ensures D.expect (KS.carry (snd s) (F.issue h hon v (fst s))) f ==
      (if K.acceptable h {K.algorithm=H.algorithm h;K.value=v} then guard l0 g (E.Normal ((),z)) else 0.0R)) =
  let db = fst s in let n = H.name_of h in let tag = {K.algorithm=H.algorithm h;K.value=v} in
  hidden_query l0 s z h;
  Slots.issue_at db n h hon v;
  KS.carried (snd s) (F.issue h hon v db) f;
  let d = K.set true L.F L.NoMap (Some (H.level h)) h hon tag (db n) in
  D.expect_map d (F.finish db n) (fun x -> f (KS.keep (snd s) x));
  if K.acceptable h tag then (
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag (db n) h;
    rel_ext l0 s (F.put db n (db n), snd s) z z)

let popped (l0:list S.secret) (s:KS.sstate) (z:zstate) (h:H.output_handle) (b:nat)
  (f:Slots.test unit KS.sstate) (g:ztest unit) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ not (List.mem h (snd z)) /\ KS.sealed h /\ KS.vacant h (fst z) /\
      b + 1 <= List.length (snd s) /\ agrees l0 b f g /\ f E.Win == 0.0R)
    (ensures KS.vacant h (fst s) /\
      D.expect (KS.carry (List.tl (snd s)) (KS.place h (List.hd (snd s)) (fst s))) f ==
      guard l0 g (E.Normal ((),(fst z,snd z @ [h])))) =
  let db = fst s in let base = fst z in let hid = snd z in let n = H.name_of h in
  let v = List.hd (snd s) in let rest = List.tl (snd s) in
  let asg = assign hid l0 in
  hides_assign hid l0 h;
  T.queries asg n (db n) (base n) h;
  assign_next hid l0 h v rest;
  let asg' = assign (hid @ [h]) l0 in
  T.distinct_snoc asg (h,v); T.unused_snoc asg (h,v) base;
  T.partition asg n (db n) (base n) v;
  T.commit_shape h true v (db n);
  KS.carried rest (KS.place h v db) f;
  D.expect_map (K.commit L.F L.NoMap h true v (db n)) (F.finish db n) (fun x -> f (KS.keep rest x));
  if not (T.has v (db n).K.log.L.entries) then (
    let st' = T.inserted (db n) h true v in
    let db' = F.put db n st' in
    let each (m:N.output_name) : Lemma (T.row asg' m (db' m) (base m)) =
      T.deferred_row asg m (db m) (base m) h v (db' m) in
    FStar.Classical.forall_intro each;
    FStar.Classical.forall_intro (assign_mem (hid @ [h]) l0);
    List.append_mem_forall hid [h];
    List.append_length hid [h];
    assert (rel l0 (db',rest) (base,hid @ [h])))

let lscore (rest:list S.secret) (db:F.state) (n:N.output_name) (f:Slots.test unit KS.sstate)
  (x:E.result (H.handle & K.state n)) : real = f (KS.keep rest (F.finish db n x))

let rscore (l0:list S.secret) (hid:list H.output_handle) (base:F.state) (n:N.output_name) (g:ztest unit)
  (x:E.result (H.handle & K.state n)) : real = guard l0 g (zkeep hid (F.finish base n x))

let commit_couple (l0:list S.secret) (s:KS.sstate) (z:zstate) (n:N.output_name)
  (h:H.output_handle{H.name_of h == n}) (hon:bool) (k:S.secret) (b:nat)
  (f:Slots.test unit KS.sstate) (g:ztest unit) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ not (List.mem h (snd z)) /\ L.query h ((fst z) n).K.log == None /\
      (hon ==> not (KS.sealed h)) /\ agrees l0 b f g /\ b <= List.length (snd s) /\ f E.Win == 0.0R)
    (ensures D.expect (K.commit L.F L.NoMap h hon k ((fst s) n)) (lscore (snd s) (fst s) n f) ==
      D.expect (K.commit L.F L.NoMap h hon k ((fst z) n)) (rscore l0 (snd z) (fst z) n g)) =
  let db = fst s in let base = fst z in let hid = snd z in let rest = snd s in
  let asg = assign hid l0 in
  hides_assign hid l0 h;
  T.commit_shape h hon k (db n); T.commit_shape h hon k (base n);
  T.commit_cases asg n (db n) (base n) h hon k;
  if T.has k (base n).K.log.L.entries then ()
  else (
    let bst = T.inserted (base n) h hon k in
    let base' = F.put base n bst in
    T.fresh_entries (base n) h hon k;
    T.unused_insert asg base base' n (T.entry h hon k);
    if T.has k (db n).K.log.L.entries then ()
    else (
      let st' = T.inserted (db n) h hon k in
      let db' = F.put db n st' in
      T.commit_row asg n (db n) (base n) h hon k;
      (if not (n = CAT || n = SAT) then (T.sealed_names asg n; T.hidden_value_names n asg k));
      let each (m:N.output_name) : Lemma (T.row asg m (db' m) (base' m)) =
        if m = n then () else assert (T.row asg m (db m) (base m)) in
      FStar.Classical.forall_intro each;
      assert (rel l0 (db',rest) (base',hid))))

private let add (#n:name) (h:L.named_handle n) (hon:bool) (st:K.state n) (k:S.secret) =
  K.commit L.F L.NoMap h hon k st

private let drawn (#n:name) (h:L.named_handle n) (st:K.state n) (tag:K.tagged{K.acceptable h tag /\ L.query h st.K.log == None}) :
  Lemma (K.set true L.F L.NoMap (Some (H.level h)) h true tag st ==
    D.bind (S.uniform (List.length tag.K.value)) (add h true st)) =
  K.set_fresh true L.F L.NoMap (Some (H.level h)) h true tag st;
  assert (D.bind (S.uniform (List.length tag.K.value)) (add h true st) ==
    D.bind (S.uniform (List.length tag.K.value)) (fun k -> K.commit L.F L.NoMap h true k st)) by (FStar.Tactics.trefl ())

let issue_couple (l0:list S.secret) (s:KS.sstate) (z:zstate) (h:H.output_handle) (hon:bool) (v:S.secret)
  (b:nat) (f:Slots.test unit KS.sstate) (g:ztest unit) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ not (List.mem h (snd z)) /\
      (hon /\ KS.sealed h ==> not (KS.vacant h (fst z))) /\ agrees l0 b f g /\ b <= List.length (snd s) /\ f E.Win == 0.0R)
    (ensures D.expect (KS.carry (snd s) (F.issue h hon v (fst s))) f ==
      D.expect (zcarry (snd z) (F.issue h hon v (fst z))) (guard l0 g)) =
  let db = fst s in let base = fst z in let hid = snd z in let rest = snd s in
  let n = H.name_of h in let tag = {K.algorithm=H.algorithm h;K.value=v} in
  let asg = assign hid l0 in
  hides_assign hid l0 h;
  T.queries asg n (db n) (base n) h;
  let raw (u:F.state) = K.set true L.F L.NoMap (Some (H.level h)) h hon tag (u n) in
  Slots.issue_at db n h hon v; Slots.issue_at base n h hon v;
  KS.carried rest (F.issue h hon v db) f;
  zcarried hid (F.issue h hon v base) (guard l0 g);
  D.expect_map_as (raw db) (F.finish db n) (fun x -> f (KS.keep rest x)) (lscore rest db n f);
  D.expect_map_as (raw base) (F.finish base n) (fun x -> guard l0 g (zkeep hid x)) (rscore l0 hid base n g);
  assert (D.expect (KS.carry rest (F.issue h hon v db)) f == D.expect (raw db) (lscore rest db n f));
  assert (D.expect (zcarry hid (F.issue h hon v base)) (guard l0 g) == D.expect (raw base) (rscore l0 hid base n g));
  if not (K.acceptable h tag) then ()
  else match L.query h (base n).K.log with
  | Some j ->
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag (db n) j;
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag (base n) j;
    rel_ext l0 s (F.put db n (db n),rest) z (F.put base n (base n),hid)
  | None ->
    if hon then (
      let draws = S.uniform (List.length v) in
      drawn h (db n) tag; drawn h (base n) tag;
      D.expect_bind draws (add h true (db n)) (lscore rest db n f);
      D.expect_bind draws (add h true (base n)) (rscore l0 hid base n g);
      FStar.Classical.forall_intro (fun k -> commit_couple l0 s z n h true k b f g);
      D.expect_ext draws (fun k -> D.expect (add h true (db n) k) (lscore rest db n f))
        (fun k -> D.expect (add h true (base n) k) (rscore l0 hid base n g));
      assert (raw db == D.bind draws (add h true (db n)));
      assert (raw base == D.bind draws (add h true (base n)));
      assert (D.expect (raw db) (lscore rest db n f) == D.expect (raw base) (rscore l0 hid base n g)))
    else commit_couple l0 s z n h false v b f g

let read_couple (l0:list S.secret) (s:KS.sstate) (z:zstate) (h:H.output_handle) (b:nat)
  (f:Slots.test (K.tagged & bool) KS.sstate) (g:ztest (K.tagged & bool)) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ not (KS.sealed h) /\ agrees l0 b f g /\ b <= List.length (snd s))
    (ensures D.expect (KS.carry (snd s) (F.step (F.Read h) (fst s))) f ==
      D.expect (zcarry (snd z) (F.step (F.Read h) (fst z))) (guard l0 g)) =
  let n = H.name_of h in let db = fst s in let base = fst z in let hid = snd z in let rest = snd s in
  hides_assign hid l0 h;
  T.queries (assign hid l0) n (db n) (base n) h;
  let d = K.get h (db n) in
  assert (K.get h (db n) == K.get h (base n));
  KS.carried rest (F.step (F.Read h) db) f;
  zcarried hid (F.step (F.Read h) base) (guard l0 g);
  D.expect_map d (fun value -> E.Normal (value,db)) (fun x -> f (KS.keep rest x));
  D.expect_map d (fun value -> E.Normal (value,base)) (fun x -> guard l0 g (zkeep hid x));
  D.expect_ext d (fun value -> f (KS.keep rest (E.Normal (value,db))))
    (fun value -> guard l0 g (zkeep hid (E.Normal (value,base))))

let single (l0:list S.secret) (s:KS.sstate) (z:zstate) (q:F.request{allowed q}) (b:nat)
  (f:Slots.test (F.response q) KS.sstate) (g:ztest (F.response q)) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ b + 1 <= List.length (snd s) /\ agrees l0 b f g /\ f E.Win == 0.0R)
    (ensures D.expect (KS.step q s) f == D.expect (zstep q z) (guard l0 g)) =
  let db = fst s in let base = fst z in let hid = snd z in
  match q with
  | F.Fresh h ->
    let n = H.name_of h in
    hides_assign hid l0 h;
    if List.mem h hid then (
      hidden_query l0 s z h;
      assert (KS.step q s == KS.carry (snd s) (F.step q db));
      hidden_repeat l0 s z h true (S.zeros (S.width SHA256)) b f g)
    else if KS.sealed h && KS.vacant h base then (
      popped l0 s z h b f g;
      assert (KS.step q s == KS.carry (List.tl (snd s)) (KS.place h (List.hd (snd s)) db)))
    else (
      T.queries (assign hid l0) n (db n) (base n) h;
      assert (KS.step q s == KS.carry (snd s) (F.step q db));
      match H.algorithm h with | None -> () | Some a -> issue_couple l0 s z h true (S.zeros (S.width a)) b f g)
  | F.Chosen h v ->
    assert (KS.step q s == KS.carry (snd s) (F.step q db));
    if List.mem h hid then hidden_repeat l0 s z h false v b f g
    else issue_couple l0 s z h false v b f g
  | F.Read h ->
    assert (KS.step q s == KS.carry (snd s) (F.step q db));
    read_couple l0 s z h b f g

let dirty (l0:list S.secret) (z:zstate) : prop = clean l0 z == false

let spoiled (asg:T.assignment) (b:F.state) : prop = T.clean asg b == false

private let zcarry_dirty (#r:Type0) (l0:list S.secret) (hid:list H.output_handle) (d:D.dist (E.result (r & F.state))) :
  Lemma (requires D.supported d (Ho.outcome #r (fun _ st -> spoiled (assign hid l0) st)))
    (ensures D.supported (zcarry hid d) (Ho.outcome #r (fun _ z -> dirty l0 z))) =
  let post = Ho.outcome #r (fun _ z -> dirty l0 z) in
  D.supported_mono d (Ho.outcome #r (fun _ st -> spoiled (assign hid l0) st)) (fun x -> post (zkeep hid x));
  D.supported_map d (zkeep hid) post

private let persists (l0:list S.secret) (hid:list H.output_handle) (base:F.state) (h:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (requires dirty l0 (base,hid))
    (ensures D.supported (zcarry hid (F.issue h hon v base)) (Ho.outcome #unit (fun _ z -> dirty l0 z))) =
  let asg = assign hid l0 in
  let n = H.name_of h in let st = base n in
  let put (key:S.secret) : Lemma (requires L.query h st.K.log == None)
    (ensures (let e:L.entry n = {source=h;target=h;honest=hon;value=key} in
      T.clean asg (F.put base n (K.install st h h hon key (L.put e st.K.log))) == false)) =
    let e:L.entry n = {source=h;target=h;honest=hon;value=key} in
    L.query_none h st.K.log; T.absent h st.K.log.L.entries;
    T.unused_insert asg base (F.put base n (K.install st h h hon key (L.put e st.K.log))) n e in
  introduce forall key. L.query h st.K.log == None ==>
    (let e:L.entry n = {source=h;target=h;honest=hon;value=key} in
     T.clean asg (F.put base n (K.install st h h hon key (L.put e st.K.log))) == false)
    with introduce _ ==> _ with (put key);
  T.unused_ext asg base (F.put base n st);
  Ref.issue_rule base h hon v (spoiled (assign hid l0));
  zcarry_dirty l0 hid (F.issue h hon v base)

private let remains (l0:list S.secret) (q:F.request) (z:zstate{dirty l0 z}) :
  Lemma (D.supported (zstep q z) (Ho.outcome #(F.response q) (fun _ z' -> dirty l0 z'))) =
  let base = fst z in let hid = snd z in let asg = assign hid l0 in
  match q as op returns squash (D.supported (zstep op z) (Ho.outcome #(F.response op) (fun _ z' -> dirty l0 z'))) with
  | F.Fresh h ->
    if List.mem h hid then ()
    else if KS.sealed h && KS.vacant h base then (
      assign_any hid l0 h;
      FStar.Classical.forall_intro (fun v -> T.distinct_snoc asg (h,v));
      FStar.Classical.forall_intro (fun v -> T.unused_snoc asg (h,v) base))
    else (match H.algorithm h with | None -> ()
      | Some a -> persists l0 hid base h true (S.zeros (S.width a)))
  | F.Chosen h v ->
    if List.mem h hid then ()
    else persists l0 hid base h false v
  | F.Read h ->
    if List.mem h hid then ()
    else (
      let d = K.get h (base (H.name_of h)) in
      let wrap (v:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (v,base) in
      let post = Ho.outcome #(K.tagged & bool) (fun _ st -> spoiled (assign hid l0) st) in
      D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post;
      zcarry_dirty l0 hid (F.step (F.Read h) base))

let dead (#a:Type0) (l0:list S.secret) (code:KS.program a) (z:zstate{dirty l0 z}) (g:ztest a) :
  Lemma (D.expect (E.run code zstep z) (guard l0 g) == 0.0R) =
  let d = E.run code zstep z in
  Ho.invariant code zstep (dirty l0) (remains l0) z;
  Ho.sound code zstep (fun _ u -> dirty l0 u) z;
  let ok = Ho.outcome #a (fun _ u -> dirty l0 u) in
  let each (v:E.result (a & zstate){ok v}) : Lemma (guard l0 g v == 0.0R) = match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each; D.supported_mono d ok (fun v -> guard l0 g v == 0.0R);
  D.expect_supported_ext d (guard l0 g) (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant d 0.0R

let rec run (#a:Type0) (l0:list S.secret) (code:KS.program a{unread code}) (b:nat{Q.bounded code b})
  (s:KS.sstate) (z:zstate) (f:Slots.test a KS.sstate) (g:ztest a) :
  Lemma (requires rel l0 s z /\ clean l0 z /\ b <= List.length (snd s) /\ agrees l0 0 f g /\ f E.Win == 0.0R)
    (ensures D.expect (E.run code KS.step s) f == D.expect (E.run code zstep z) (guard l0 g)) (decreases code) =
  match code with | O.Fail | O.Ret _ -> ()
  | O.Flip l r | O.Choose _ l r -> run l0 l b s z f g; run l0 r b s z f g
  | O.Call q k ->
    assert (unread (O.Call q k) == (allowed q /\ (forall v. unread (k v)))) by (FStar.Tactics.trefl ());
    assert (Q.bounded (O.Call q k) b == (if b = 0 then False else forall v. Q.bounded (k v) (b-1))) by (FStar.Tactics.trefl ());
    let left = Slots.tail_score KS.step q k f in
    let right = Slots.tail_score zstep q k (guard l0 g) in
    let equal (v:F.response q) (x:KS.sstate) (y:zstate) :
      Lemma (requires rel l0 x y /\ clean l0 y /\ b - 1 <= List.length (snd x))
        (ensures left (E.Normal (v,x)) == right (E.Normal (v,y))) = run l0 (k v) (b-1) x y f g in
    FStar.Classical.forall_intro (fun v -> FStar.Classical.forall_intro (fun x ->
      FStar.Classical.forall_intro (FStar.Classical.move_requires (equal v x))));
    single l0 s z q (b-1) left right;
    let each (v:E.result (F.response q & zstate)) : Lemma (guard l0 right v == right v) =
      match v with | E.Win -> () | E.Normal (w,y) -> if not (clean l0 y) then dead l0 (k w) y g in
    FStar.Classical.forall_intro each;
    D.expect_ext (zstep q z) (guard l0 right) right;
    Slots.call KS.step q k f s; Slots.call zstep q k (guard l0 g) z
