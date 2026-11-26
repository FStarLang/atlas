module Atlas.KeySchedule.ActiveAppPlanBind

open FStar.Real
module A = Atlas.KeySchedule.ActiveAppFreshPair
module T = Atlas.KeySchedule.ActiveAppSuffixLoss
module O = SSProve.Oracle
module CT = SSProve.Context
module E = SSProve.Stopped
module D = SSProve.Distribution
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Iss = Atlas.KeySchedule.ActivePairSimulatorIssuance
module Ho = SSProve.Hoare

type result (a:Type0) = E.result (a & Sim.state)
type nested (a:Type0) = E.result (result a & F.state)
type both = Sim.state & F.state
type impl = Iss.handler
type test (a:Type0) = f:(result a -> A.test){forall ks. f E.Win ks == 0.0R}

let game (#a:Type0) (c:A.client) (s:A.server) (f:test a) (p:Iss.code a) (i:impl) (u:Sim.state) (db:F.state) =
  T.game c s f (CT.reduce p i u) db

let final (#a:Type0) (c:A.client) (s:A.server) (f:test a) (z:E.result (a & both)) =
  match z with | E.Win -> 0.0R | E.Normal (v,(u,db)) -> A.observation c s (f (E.Normal (v,u))) db

let together (#a:Type0) (c:A.client) (s:A.server) (f:test a) (p:Iss.code a) (i:impl) (u:Sim.state) (db:F.state) :
  Lemma (game c s f p i u db == D.expect (E.run p (CT.interpret i F.step) (u,db)) (final c s f)) =
  let obs = final c s f in CT.sound p i F.step u db obs;
  let one (z:nested a) : Lemma (T.stored f c s z == obs (CT.merge z)) =
    match z with | E.Win | E.Normal (E.Normal _,_) -> ()
    | E.Normal (E.Win,t) -> (match A.read c t,A.read s t with | Some _,Some _ | _,_ -> ()) in
  FStar.Classical.forall_intro one;
  D.expect_ext (E.run (CT.reduce p i u) F.step db) (T.stored f c s) (fun z -> obs (CT.merge z))

let tail (#a #b:Type0) (c:A.client) (s:A.server) (f:test b) (k:a -> Iss.code b) (i:impl) (z:E.result (a & both)) =
  match z with | E.Win -> 0.0R | E.Normal (v,(u,db)) -> game c s f (k v) i u db

let score (#a #b:Type0) (c:A.client) (s:A.server) (f:test b) (k:a -> Iss.code b) (i:impl) (z:nested a) =
  tail c s f k i (CT.merge z)

let next (#q #a #b #s:Type0) (#r:q -> Type0) (k:a -> O.code q r b) (step:E.handler q r s) (vs:a & s) =
  E.run (k (fst vs)) step (snd vs)
let scored (#q #a #b #s:Type0) (#r:q -> Type0) (k:a -> O.code q r b) (step:E.handler q r s)
  (obs:E.result (b & s) -> Tot real) (z:E.result (a & s)) =
  match z with | E.Win -> obs E.Win | E.Normal vs -> D.expect (next k step vs) obs

let bound_run (#q #a #b #s:Type0) (#r:q -> Type0) (p:O.code q r a) (k:a -> O.code q r b) (step:E.handler q r s)
  (w:s) (obs:E.result (b & s) -> Tot real) :
  Lemma (D.expect (E.run (O.bind p k) step w) obs == D.expect (E.run p step w) (scored k step obs)) =
  E.run_bind p k step w obs;
  let tr = E.run p step w in
  assert (E.bind tr (fun vs -> E.run (k (fst vs)) step (snd vs)) == E.bind tr (next k step)) by (FStar.Tactics.trefl ());
  E.expect_bind tr (next k step) obs;
  D.expect_ext tr (fun z -> match z with | E.Win -> obs E.Win | E.Normal vs -> D.expect (next k step vs) obs) (scored k step obs)

let split (#a #b:Type0) (c:A.client) (s:A.server) (f:test b) (p:Iss.code a) (k:a -> Iss.code b) (i:impl) (u:Sim.state) (db:F.state) :
  Lemma (game c s f (O.bind p k) i u db == D.expect (E.run (CT.reduce p i u) F.step db) (score c s f k i)) =
  let step = CT.interpret i F.step in let obs = final c s f in let w:both = u,db in
  together c s f (O.bind p k) i u db;
  assert (game c s f (O.bind p k) i u db == D.expect (E.run (O.bind p k) step w) obs);
  bound_run p k step w obs;
  let tr = E.run p step w in let g = scored k step obs in
  let one (z:E.result (a & both)) : Lemma (g z == tail c s f k i z) =
    match z with | E.Win -> () | E.Normal (v,(t,b)) -> together c s f (k v) i t b in
  FStar.Classical.forall_intro one;
  D.expect_ext tr g (tail c s f k i);
  assert (D.expect (E.run (O.bind p k) step w) obs == D.expect tr g);
  CT.sound p i F.step u db (tail c s f k i);
  D.expect_ext (E.run (CT.reduce p i u) F.step db) (fun z -> tail c s f k i (CT.merge z)) (score c s f k i)

let gap (x y cost:real) = x <=. y +. cost /\ y <=. x +. cost

let lift (#a #b:Type0) (c:A.client) (s:A.server) (f g:test b) (p:Iss.code a) (k:a -> Iss.code b) (i:impl)
  (u:Sim.state) (db:F.state) (cost:real{0.0R <=. cost}) (ok:result a -> F.state -> prop)
  (pointwise:(v:a -> t:Sim.state -> b:F.state{ok (E.Normal (v,t)) b} ->
    Lemma (gap (game c s f (k v) i t b) (game c s g (k v) i t b) cost))) :
  Lemma (requires D.supported (E.run (CT.reduce p i u) F.step db) (Ho.outcome ok))
    (ensures gap (game c s f (O.bind p k) i u db) (game c s g (O.bind p k) i u db) cost) =
  let d = E.run (CT.reduce p i u) F.step db in let x = score c s f k i in let y = score c s g k i in
  let one (z:nested a{Ho.outcome ok z}) : Lemma (gap (x z) (y z) cost) =
    match z with | E.Win | E.Normal (E.Win,_) -> () | E.Normal (E.Normal (v,t),b) -> pointwise v t b in
  FStar.Classical.forall_intro one;
  D.supported_mono d (Ho.outcome ok) (fun z -> x z <=. y z +. cost); D.expect_mono d x (fun z -> y z +. cost);
  D.supported_mono d (Ho.outcome ok) (fun z -> y z <=. x z +. cost); D.expect_mono d y (fun z -> x z +. cost);
  D.expect_add d x (fun _ -> cost); D.expect_add d y (fun _ -> cost);
  Atlas.KeySchedule.EntropyFactor.constant d cost; D.expect_bounds d (fun _ -> 1.0R);
  assert (D.expect d (fun _ -> cost) <=. cost);
  assert (gap (D.expect d x) (D.expect d y) cost);
  split c s f p k i u db; split c s g p k i u db
