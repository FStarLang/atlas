module Atlas.KeySchedule.ActiveAppCollisionCoupling

open TLS.Types
open FStar.Real
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module G = Atlas.KeySchedule.ActiveAppCollisionFrame
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Risk = Atlas.KeySchedule.ActiveAppCollisionBudget
module App = Atlas.KeySchedule.ActiveAppInstall
module A = Atlas.KeySchedule.ActiveAppFreshPair
module F = TLS.OutputFunctionality
module K = TLS.Store
module H = TLS.Handles
module L = TLS.Log
module S = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module N = TLS.Dependencies

let row (p:P.pair) (n:N.output_name) (st t:K.state n) = if n = CAT then G.related p.c p.ck st t
  else if n = SAT then G.related p.s p.sk st t else st == t

let related (p:P.pair) (st t:F.state) = forall (n:N.output_name). row p n (st n) (t n)
let clean (p:P.pair) (t:F.state) = not (Risk.hit CAT t p.ck || Risk.hit SAT t p.sk)
let local_clean (p:P.pair) (n:N.output_name) (t:K.state n) =
  if n = CAT then G.clean p.ck t else if n = SAT then G.clean p.sk t else true

let install (p:P.pair) (t:F.state) = App.install p.s (App.install p.c t p.ck) p.sk

let initialized (p:P.pair) (t:F.state{Slots.coherent t /\ L.query p.c (t CAT).log == None /\ L.query p.s (t SAT).log == None}) :
  Lemma (related p (install p t) t) =
  G.at_seed p.c p.ck (t CAT); G.at_seed p.s p.sk (t SAT);
  let each (n:N.output_name) : Lemma (row p n (install p t n) (t n)) =
    if n = CAT then () else if n = SAT then () in
  FStar.Classical.forall_intro each

let updated (p:P.pair) (st t:F.state{related p st t}) (n:N.output_name) (u v:K.state n{row p n u v}) :
  Lemma (related p (F.put st n u) (F.put t n v)) =
  let each (m:N.output_name) : Lemma (row p m (F.put st n u m) (F.put t n v m)) =
    if m <> n then assert (row p m (st m) (t m)) in
  FStar.Classical.forall_intro each

let fresh_row (p:P.pair) (t:F.state{clean p t}) (n:N.output_name) (u:K.state n) :
  Lemma (clean p (F.put t n u) == local_clean p n u) =
  if n = CAT then () else if n = SAT then ()

type test (a:Type0) = Slots.test a F.state
let agrees (#a:Type0) (p:P.pair) (f g:test a) = forall (v:a) st t.
  related p st t /\ clean p t ==> f (E.Normal (v,st)) == g (E.Normal (v,t))
let guard (#a:Type0) (p:P.pair) (g:test a) (v:E.result (a & F.state)) =
  match v with | E.Win -> 0.0R | E.Normal (_,t) -> if clean p t then g v else 0.0R

private let finish (db:F.state) (n:N.output_name) (f:test unit) (v:E.result (H.handle & K.state n)) =
  f (F.finish db n v)

private let masked (p:P.pair) (n:N.output_name) (g:E.result (H.handle & K.state n) -> Tot real) (v:E.result (H.handle & K.state n)) =
  match v with | E.Win -> 0.0R | E.Normal (_,t) -> if local_clean p n t then g v else 0.0R

private let commit (p:P.pair) (st t:F.state{related p st t /\ clean p t})
  (n:N.output_name) (j:H.output_handle{H.name_of j == n /\ j <> p.c /\ j <> p.s /\ L.query j (t n).log == None})
  (hon:bool) (key:S.secret) (f g:test unit{agrees p f g /\ f E.Win == 0.0R}) :
  Lemma (D.expect (K.commit L.F L.NoMap j hon key (st n)) (finish st n f) ==
    D.expect (K.commit L.F L.NoMap j hon key (t n)) (finish t n (guard p g))) =
  let left = finish st n f in let right = finish t n g in
  let one (v:H.handle) (u w:K.state n{row p n u w /\ local_clean p n w}) :
    Lemma (left (E.Normal (v,u)) == right (E.Normal (v,w))) =
    updated p st t n u w; fresh_row p t n w in
  FStar.Classical.forall_intro (fun v -> FStar.Classical.forall_intro (fun u -> FStar.Classical.forall_intro (one v u)));
  let d = K.commit L.F L.NoMap j hon key (t n) in
  let ends (v:E.result (H.handle & K.state n)) :
    Lemma (finish t n (guard p g) v == masked p n right v) =
    match v with | E.Win -> () | E.Normal (_,w) -> fresh_row p t n w in
  FStar.Classical.forall_intro ends; D.expect_ext d (finish t n (guard p g)) (masked p n right);
  if n = CAT then (
    G.guarded_commit p.c p.ck (st n) (t n) j hon key left right;
    D.expect_ext d (masked p n right) (fun v -> match v with | E.Win -> 0.0R | E.Normal (_,w) -> if G.clean p.ck w then right v else 0.0R))
  else if n = SAT then (
    G.guarded_commit p.s p.sk (st n) (t n) j hon key left right;
    D.expect_ext d (masked p n right) (fun v -> match v with | E.Win -> 0.0R | E.Normal (_,w) -> if G.clean p.sk w then right v else 0.0R))
  else (
    let same (v:E.result (H.handle & K.state n)) : Lemma (left v == masked p n right v) =
      match v with | E.Win -> () | E.Normal (x,u) -> one x u u in
    FStar.Classical.forall_intro same; D.expect_ext d left (masked p n right))

private let add (#n:name) (h:L.named_handle n) (st:K.state n) (k:S.secret) = K.commit L.F L.NoMap h true k st
private let sampled (#n:name) (h:L.named_handle n) (st:K.state n) (tag:K.tagged{K.acceptable h tag /\ L.query h st.log == None}) :
  Lemma (K.set true L.F L.NoMap (Some (H.level h)) h true tag st ==
    D.bind (S.uniform (FStar.List.Tot.length tag.value)) (add h st)) =
  K.set_fresh true L.F L.NoMap (Some (H.level h)) h true tag st;
  assert (D.bind (S.uniform (FStar.List.Tot.length tag.value)) (add h st) ==
    D.bind (S.uniform (FStar.List.Tot.length tag.value)) (fun k -> K.commit L.F L.NoMap h true k st)) by (FStar.Tactics.trefl ())

private let issue (p:P.pair) (st t:F.state{related p st t /\ clean p t})
  (h:H.output_handle{h <> p.c /\ h <> p.s}) (hon:bool) (v:S.secret)
  (f g:test unit{agrees p f g /\ f E.Win == 0.0R}) :
  Lemma (D.expect (F.issue h hon v st) f == D.expect (F.issue h hon v t) (guard p g)) =
  let n = H.name_of h in let tag = {K.algorithm=H.algorithm h;value=v} in
  let raw (u:F.state) = K.set true L.F L.NoMap (Some (H.level h)) h hon tag (u n) in
  let mapped (u:F.state) (score:test unit) :
    Lemma (D.expect (F.issue h hon v u) score == D.expect (raw u) (finish u n score)) =
    Slots.issue_at u n h hon v; D.expect_map_as (raw u) (F.finish u n) score (finish u n score) in
  mapped st f; mapped t (guard p g);
  assert (row p n (st n) (t n));
  (if n = CAT then G.queries p.c p.ck (st n) (t n) h
   else if n = SAT then G.queries p.s p.sk (st n) (t n) h);
  assert (L.query h (st n).log == L.query h (t n).log);
  if not (K.acceptable h tag) then assert (raw st == D.Abort /\ raw t == D.Abort)
  else match L.query h (t n).log with
  | Some j ->
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag (st n) j;
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag (t n) j;
    updated p st t n (st n) (t n); fresh_row p t n (t n)
  | None ->
    if hon then (
      let draws = S.uniform (FStar.List.Tot.length v) in
      sampled h (st n) tag; sampled h (t n) tag;
      D.expect_bind draws (add h (st n)) (finish st n f); D.expect_bind draws (add h (t n)) (finish t n (guard p g));
      FStar.Classical.forall_intro (fun k -> commit p st t n h true k f g);
      D.expect_ext draws (fun k -> D.expect (add h (st n) k) (finish st n f)) (fun k -> D.expect (add h (t n) k) (finish t n (guard p g))))
    else commit p st t n h hon v f g

private let repeat (p:P.pair) (st t:F.state{related p st t /\ clean p t})
  (h:H.output_handle{h == p.c \/ h == p.s}) (hon:bool) (v:S.secret)
  (f g:test unit{agrees p f g}) :
  Lemma (D.expect (F.issue h hon v st) f ==
    (if K.acceptable h {K.algorithm=H.algorithm h;value=v} then g (E.Normal ((),t)) else 0.0R)) =
  let n = H.name_of h in let tag = {K.algorithm=H.algorithm h;value=v} in
  if h = p.c then assert (G.related p.c p.ck (st CAT) (t CAT)) else assert (G.related p.s p.sk (st SAT) (t SAT));
  let d = K.set true L.F L.NoMap (Some (H.level h)) h hon tag (st n) in
  Slots.issue_at st n h hon v; D.expect_map_as d (F.finish st n) f (finish st n f);
  if K.acceptable h tag then (
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag (st n) h;
    let each (m:N.output_name) : Lemma (row p m (F.put st n (st n) m) (t m)) =
      if m = n then () else assert (row p m (st m) (t m)) in
    FStar.Classical.forall_intro each; assert (related p (F.put st n (st n)) t))

let single (p:P.pair) (st t:F.state{related p st t /\ clean p t}) (q:F.request{P.allowed p q})
  (f g:test (F.response q){agrees p f g /\ f E.Win == 0.0R}) :
  Lemma (D.expect (F.step q st) f == D.expect (Ref.step p.c p.s q t) (guard p g)) =
  match q with
  | F.Fresh h -> (match H.algorithm h with | None -> () | Some a ->
    if h = p.c || h = p.s then repeat p st t h true (S.zeros (S.width a)) f g
    else issue p st t h true (S.zeros (S.width a)) f g)
  | F.Chosen h v -> if h = p.c || h = p.s then repeat p st t h false v f g else issue p st t h false v f g
  | F.Read h ->
    let n = H.name_of h in assert (row p n (st n) (t n));
    if n = CAT then assert ((st n).keys h == (t n).keys h) else if n = SAT then assert ((st n).keys h == (t n).keys h);
    match (t n).keys h with | None | Some _ -> ()

module Ho = SSProve.Hoare
module O = SSProve.Oracle

let dirty (p:P.pair) (st:F.state) : prop = not (clean p st)

private let persists (p:P.pair) (db:F.state{dirty p db}) (h:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (D.supported (F.issue h hon v db) (Ho.outcome #unit (fun _ t -> dirty p t))) =
  let n = H.name_of h in let st = db n in
  let put (k:S.secret) : Lemma (requires L.query h st.log == None)
    (ensures (let e:L.entry n = {source=h;target=h;honest=hon;value=k} in
      dirty p (F.put db n (K.install st h h hon k (L.put e st.log))))) =
    if n = CAT then G.clean_insert p.ck st h hon k
    else if n = SAT then G.clean_insert p.sk st h hon k in
  introduce forall k. L.query h st.log == None ==>
    (let e:L.entry n = {source=h;target=h;honest=hon;value=k} in
     dirty p (F.put db n (K.install st h h hon k (L.put e st.log))))
    with introduce _ ==> _ with (put k);
  assert (dirty p (F.put db n st));
  Ref.issue_rule db h hon v (dirty p)

private let remains (p:P.pair) (q:F.request) (db:F.state{dirty p db}) :
  Lemma (D.supported (Ref.step p.c p.s q db) (Ho.outcome #(F.response q) (fun _ st -> dirty p st))) =
  match q as op returns squash (D.supported (Ref.step p.c p.s op db) (Ho.outcome #(F.response op) (fun _ st -> dirty p st))) with
  | F.Fresh h -> if h <> p.c && h <> p.s then
    (match H.algorithm h with | None -> () | Some a -> persists p db h true (S.zeros (S.width a)))
  | F.Chosen h v -> if h <> p.c && h <> p.s then persists p db h false v else if K.acceptable h {K.algorithm=H.algorithm h;value=v} then ()
  | F.Read h -> if h <> p.c && h <> p.s then (
    let d = K.get h (db (H.name_of h)) in let wrap (v:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (v,db) in
    let post = Ho.outcome #(K.tagged & bool) (fun _ st -> dirty p st) in
    D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post)

let dead (#a:Type0) (p:P.pair) (code:P.program a) (t:F.state{dirty p t}) (g:test a) :
  Lemma (D.expect (E.run code (Ref.step p.c p.s) t) (guard p g) == 0.0R) =
  let step = Ref.step p.c p.s in let d = E.run code step t in
  Ho.invariant code step (dirty p) (remains p) t;
  Ho.sound code step (fun _ u -> dirty p u) t;
  let ok = Ho.outcome #a (fun _ u -> dirty p u) in
  let each (v:E.result (a & F.state){ok v}) : Lemma (guard p g v == 0.0R) = match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each; D.supported_mono d ok (fun v -> guard p g v == 0.0R);
  D.expect_supported_ext d (guard p g) (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant d 0.0R

let rec run (#a:Type0) (p:P.pair) (code:P.program a{P.unread p code}) (st t:F.state{related p st t /\ clean p t})
  (f g:test a{agrees p f g /\ f E.Win == 0.0R}) :
  Lemma (D.expect (E.run code F.step st) f == D.expect (E.run code (Ref.step p.c p.s) t) (guard p g)) (decreases code) =
  match code with | O.Fail | O.Ret _ -> ()
  | O.Flip l r | O.Choose _ l r -> run p l st t f g; run p r st t f g
  | O.Call q k ->
    assert (P.unread p (O.Call q k) == (P.allowed p q /\ (forall v. P.unread p (k v)))) by (FStar.Tactics.trefl ());
    let step = Ref.step p.c p.s in let left = Slots.tail_score F.step q k f in
    let right = Slots.tail_score step q k (guard p g) in
    let equal (v:F.response q) (x y:F.state{related p x y /\ clean p y}) :
      Lemma (left (E.Normal (v,x)) == right (E.Normal (v,y))) = run p (k v) x y f g in
    FStar.Classical.forall_intro (fun v -> FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (equal v x)));
    single p st t q left right;
    let each (v:E.result (F.response q & F.state)) : Lemma (guard p right v == right v) =
      match v with | E.Win -> () | E.Normal (w,y) -> if not (clean p y) then dead p (k w) y g in
    FStar.Classical.forall_intro each;
    D.expect_ext (step q t) (guard p right) right;
    Slots.call F.step q k f st; Slots.call step q k (guard p g) t
