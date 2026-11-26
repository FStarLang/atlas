module Atlas.KeySchedule.ActiveAppChosenOrigin

module K = TLS.Store
module F = TLS.OutputFunctionality
module Log = TLS.Log
module H = TLS.Handles
module S = TLS.Secrets
module App = Atlas.KeySchedule.ActiveAppInstall
module A = Atlas.KeySchedule.ActiveAppFreshPair
module T = Atlas.KeySchedule.ActiveAppSuffixLoss
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module E = SSProve.Stopped
module D = SSProve.Distribution
module Ho = SSProve.Hoare
module O = SSProve.Oracle
module First = Atlas.KeySchedule.ActiveAppFirstIssue
open FStar.Real

let chosen (h:App.app_handle) (u:F.state) =
  let st = u (H.name_of h) in Some? (Log.query h st.log) /\
    (match st.keys h with | Some k -> not k.K.honest | None -> False)

let issued (h:App.app_handle) (v:S.secret) (db:F.state{Log.query h (db (H.name_of h)).log == None}) :
  Lemma (D.supported (F.step (F.Chosen h v) db) (Ho.outcome #unit (fun _ u -> chosen h u))) =
  // The generic issue rule includes a repeat branch. Here absence rules
  // that branch out; only normal returns from the first commit matter.
  let n = H.name_of h in let st = db n in let tag:K.tagged = {algorithm=H.algorithm h;value=v} in
  let d = K.set true Log.F Log.NoMap (Some (H.level h)) h false tag st in
  let post = Ho.outcome #unit (fun _ u -> chosen h u) in
  Atlas.KeySchedule.ActiveOutputSlots.issue_at db n h false v;
  if not (K.acceptable h tag) then assert (d == D.Abort) else (
    assert (d == K.commit Log.F Log.NoMap h false v st);
    let e:Log.entry n = {source=h;target=h;honest=false;value=v} in
    Log.lookup_put e st.log;
    Ref.no_mapping st.log.entries h false v (FStar.List.Tot.mem v st.log.mapped);
    match Log.collision_action Log.F (H.level h) false v st.log.entries with
    | Log.Allow | Log.Abort | Log.Win -> ());
  D.supported_map d (F.finish db n) post

private let insert (h:App.app_handle) (u:F.state{chosen h u}) (j:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (requires Log.query j (u (H.name_of j)).log == None)
    (ensures (let n = H.name_of j in let st = u n in let e:Log.entry n = {source=j;target=j;honest=hon;value=v} in
      chosen h (F.put u n (K.install st j j hon v (Log.put e st.log))))) =
  assert (j <> h);
  let n = H.name_of j in let e:Log.entry n = {source=j;target=j;honest=hon;value=v} in
  Log.lookup_put_other e h (u n).log

private let issue (h:App.app_handle) (u:F.state{chosen h u}) (j:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (D.supported (F.issue j hon v u) (Ho.outcome #unit (fun _ db -> chosen h db))) =
  let one v' : Lemma (Log.query j (u (H.name_of j)).log == None ==>
    (let n = H.name_of j in let st = u n in let e:Log.entry n = {source=j;target=j;honest=hon;value=v'} in
      chosen h (F.put u n (K.install st j j hon v' (Log.put e st.log))))) =
    if Log.query j (u (H.name_of j)).log = None then insert h u j hon v' in
  FStar.Classical.forall_intro one; Ref.issue_rule u j hon v (chosen h)

let step (h:App.app_handle) (q:F.request) (u:F.state{chosen h u}) :
  Lemma (D.supported (F.step q u) (Ho.outcome #(F.response q) (fun _ db -> chosen h db))) =
  match q as op returns squash (D.supported (F.step op u) (Ho.outcome #(F.response op) (fun _ db -> chosen h db))) with
  | F.Fresh j -> (match H.algorithm j with | None -> () | Some a -> issue h u j true (S.zeros (S.width a)))
  | F.Chosen j v -> issue h u j false v
  | F.Read j ->
    let d = K.get j (u (H.name_of j)) in let wrap (x:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (x,u) in
    let post = Ho.outcome #(K.tagged & bool) (fun _ db -> chosen h db) in
    D.supported_all d (fun x -> post (wrap x)); D.supported_map d wrap post

private let zero (#a:Type0) (d:D.dist a) (ok:a -> prop) (f:a -> Tot real) :
  Lemma (requires D.supported d ok /\ (forall x. ok x ==> f x == 0.0R))
    (ensures D.expect d f == 0.0R) =
  D.supported_mono d ok (fun x -> f x <=. 0.0R); D.expect_mono d f (fun _ -> 0.0R);
  D.supported_mono d ok (fun x -> 0.0R <=. f x); D.expect_mono d (fun _ -> 0.0R) f;
  Atlas.KeySchedule.EntropyFactor.constant d 0.0R

let suffix (#a:Type0) (c:A.client) (s:A.server) (h:App.app_handle{h == c \/ h == s})
  (db:F.state{chosen h db}) (p:First.program a) (test:a -> A.test) :
  Lemma (T.game c s test p db == 0.0R) =
  let ok = Ho.outcome #a (fun _ u -> chosen h u) in
  Ho.invariant p F.step (chosen h) (step h) db; Ho.sound p F.step (fun _ u -> chosen h u) db;
  let each (v:E.result (a & F.state){ok v}) : Lemma (T.stored test c s v == 0.0R) =
    match v with | E.Win -> () | E.Normal (_,u) ->
      assert (A.read h u == None); if h = c then () else
        (match A.read c u with | None | Some _ -> ()) in
  FStar.Classical.forall_intro each; zero (E.run p F.step db) ok (T.stored test c s)

let first (#a:Type0) (c:A.client) (s:A.server) (h:App.app_handle{h == c \/ h == s})
  (db:F.state{Log.query h (db (H.name_of h)).log == None}) (v:S.secret) (k:unit -> First.program a) (test:a -> A.test) :
  Lemma (T.game c s test (O.Call (F.Chosen h v) k) db == 0.0R) =
  let q = F.Chosen h v in let f = T.stored test c s in
  let obs = Atlas.KeySchedule.ActiveOutputSlots.tail_score F.step q k f in
  let d = F.step q db in let ok = Ho.outcome #unit (fun _ u -> chosen h u) in
  issued h v db;
  let each (z:E.result (unit & F.state){ok z}) : Lemma (obs z == 0.0R) =
    match z with | E.Win -> () | E.Normal ((),u) -> suffix c s h u (k ()) test in
  FStar.Classical.forall_intro each; zero d ok obs;
  Atlas.KeySchedule.ActiveOutputSlots.call F.step q k f db

let honest_score (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test)
  (z:E.result (First.cut c s a & F.state)) =
  match z with
  | E.Normal (First.First (F.Fresh h) k,db) -> T.game c s test (O.Call (F.Fresh h) k) db
  | _ -> 0.0R

let origin (#a:Type0) (c:A.client) (s:A.server) (p:First.program a) (test:a -> A.test)
  (db:F.state{Atlas.KeySchedule.ActiveAppGuardedTest.vacant c s db}) :
  Lemma (T.game c s test p db == D.expect (E.run (First.prefix c s p) F.step db) (honest_score c s test)) =
  let d = E.run (First.prefix c s p) F.step db in let f = T.stored test c s in
  let g z = D.expect (First.continue_at #a #c #s z) f in let j = honest_score c s test in
  First.vacant c s p db; First.exact c s p db; D.expect_bind d First.continue_at f;
  let ok = Ho.outcome #(First.cut c s a) (fun _ u -> Atlas.KeySchedule.ActiveAppGuardedTest.vacant c s u) in
  let one (z:E.result (First.cut c s a & F.state){ok z}) : Lemma (g z == j z) =
    match z with
    | E.Win -> ()
    | E.Normal (First.Done x,u) -> assert (A.read c u == None)
    | E.Normal (First.First q k,u) ->
      (match q with | F.Fresh _ -> ()
       | F.Chosen h v -> assert (h == c \/ h == s); first c s h u v k test
       | F.Read _ -> false_elim ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono d ok (fun z -> g z <=. j z); D.expect_mono d g j;
  D.supported_mono d ok (fun z -> j z <=. g z); D.expect_mono d j g
