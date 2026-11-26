module Atlas.KeySchedule.ActiveAppGuardedTest

open FStar.Real
module A = Atlas.KeySchedule.ActiveAppFreshPair
module App = Atlas.KeySchedule.ActiveAppInstall
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module G = Atlas.KeySchedule.ActiveAppCollisionCoupling
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Risk = Atlas.KeySchedule.ActiveAppCollisionBudget
module Slot = Atlas.KeySchedule.ActiveOutputSlots
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module Test = Atlas.KeySchedule.ActiveAppSuffixLoss
module N = Atlas.KeySchedule.ActiveHandshake
module X = Atlas.KeySchedule.Encoding
module U = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec
module H = TLS.Handles
module F = TLS.OutputFunctionality
module L = TLS.Log
module D = SSProve.Distribution
module E = SSProve.Stopped
module W = SSProve.Word
module Swap = Atlas.KeySchedule.EntropyFactor
module S = TLS.Secrets
open TLS.Types

let vacant (c:A.client) (s:A.server) (db:F.state) =
  Slot.coherent db /\ L.query c (db CAT).log == None /\ L.query s (db SAT).log == None

let fixed (#a:Type0) (test:a -> A.test) (ck sk:C.secret) (v:E.result (a & F.state)) =
  match v with | E.Win -> 0.0R | E.Normal (x,_) -> test x {N.client_app=ck;server_app=sk}

let learn (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (ck sk:C.secret) =
  G.guard (P.keys c s ck sk) (fixed test ck sk)

let masked (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (code:P.program a) (db:F.state) (ck sk:C.secret) =
  D.expect (E.run code (Ref.step c s) db) (learn c s test ck sk)

private let comparison (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (code:P.program a)
  (db:F.state{vacant c s db}) (ck sk:C.secret) :
  Lemma (requires P.unread (P.keys c s ck sk) code)
    (ensures (let p = P.keys c s ck sk in masked c s test code db ck sk ==
      (if G.clean p db then Test.checked_suffix code test c s (G.install p db) else 0.0R))) =
  let p = P.keys c s ck sk in let f = Test.stored test c s in let g = fixed test ck sk in
  assert (masked c s test code db ck sk == D.expect (E.run code (Ref.step p.c p.s) db) (G.guard p (fixed test ck sk)))
    by (FStar.Tactics.norm [delta_only [`%masked; `%learn; `%P.keys]; iota; zeta]; FStar.Tactics.smt ());
  assert (Test.checked_suffix code test c s (G.install p db) == D.expect (E.run code F.step (G.install p db)) f);
  G.initialized p db;
  if not (G.clean p db) then G.dead p code db g else (
    X.decode_encode ck; X.decode_encode sk;
    let one (x:a) (u w:F.state{G.related p u w /\ G.clean p w}) :
      Lemma (f (E.Normal (x,u)) == g (E.Normal (x,w))) =
      assert (G.row p CAT (u CAT) (w CAT) /\ G.row p SAT (u SAT) (w SAT));
      assert (App.stored c p.ck u /\ App.stored s p.sk u) in
    FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (fun u -> FStar.Classical.forall_intro (one x u)));
    G.run p code (G.install p db) db f g)

private let rec verdict (#n:name) (es:list (L.entry n)) (v:S.secret) :
  Lemma (ensures L.collision_action L.F 0 true v es ==
    (if Some? (L.find_collision v false es) then L.Abort else L.Allow)) (decreases es) =
  match es with | [] -> () | e::tl -> if e.value <> v then verdict tl v

let paid (h:App.app_handle) (db:F.state) (test:F.state -> Tot real) (v:S.secret) =
  if Risk.hit (H.name_of h) db v then 0.0R else test (App.install h db v)

private let issuance (h:App.app_handle) (db:F.state{L.query h (db (H.name_of h)).log == None}) (test:F.state -> Tot real) :
  Lemma (Loss.real_install h test db == D.expect (S.uniform 256) (paid h db test)) =
  Loss.law h db;
  let draw = S.uniform 256 in let k = Loss.outcome h db in let f = Loss.observe test in
  let one v : Lemma (D.expect (k v) f == paid h db test v) = verdict (db (H.name_of h)).log.entries v in
  FStar.Classical.forall_intro one; D.expect_bind draw k f; D.expect_ext draw (fun v -> D.expect (k v) f) (paid h db test)

let inner (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (code:P.program a) (db:F.state) (ck:C.secret) =
  D.expect (U.sample 32) (masked c s test code db ck)

let exact (#a:Type0) (c:A.client) (s:A.server) (db:F.state{vacant c s db})
  (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code}) (test:a -> A.test) :
  Lemma (Loss.real_install c (Loss.real_install s (Test.checked_suffix code test c s)) db ==
    D.expect (U.sample 32) (inner c s test code db)) =
  let f = Test.checked_suffix code test c s in let draw = U.sample 32 in
  issuance c db (Loss.real_install s f);
  let outer (wc:W.word 256) : Lemma (paid c db (Loss.real_install s f) wc == inner c s test code db (X.decode wc)) =
    let ck = X.decode wc in let once = App.install c db wc in
    X.encode_decode wc;
    if Risk.hit CAT db wc then (
      let one (sk:C.secret) : Lemma (masked c s test code db ck sk == 0.0R) = comparison c s test code db ck sk in
      FStar.Classical.forall_intro one;
      D.expect_ext draw (masked c s test code db ck) (fun _ -> 0.0R); Swap.constant draw 0.0R)
    else (
      issuance s once f;
      let one (ws:W.word 256) : Lemma (paid s once f ws == masked c s test code db ck (X.decode ws)) =
        X.encode_decode ws; comparison c s test code db ck (X.decode ws);
        assert (once SAT == db SAT) in
      FStar.Classical.forall_intro one;
      A.decoded (paid s once f) (masked c s test code db ck)) in
  FStar.Classical.forall_intro outer; A.decoded (paid c db (Loss.real_install s f)) (inner c s test code db)

type pair = C.secret & C.secret
let draws = U.independent 32 32

private let joint_expect (f:C.secret -> C.secret -> Tot real) (g:pair -> Tot real) (outer:C.secret -> Tot real) :
  Lemma (requires (forall ck sk. g (ck,sk) == f ck sk) /\ (forall ck. outer ck == D.expect (U.sample 32) (f ck)))
    (ensures D.expect draws g == D.expect (U.sample 32) outer) =
  U.independent_joint_expectation 32 32 f;
  D.expect_ext draws g (fun (ck,sk) -> f ck sk);
  D.expect_ext (U.sample 32) (fun ck -> D.expect (U.sample 32) (f ck)) outer

let scored (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (ks:pair) (v:E.result (a & F.state)) =
  learn c s test (fst ks) (snd ks) v
let average (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (v:E.result (a & F.state)) =
  D.expect draws (fun ks -> scored c s test ks v)

let play (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (code:P.program a) (db:F.state) =
  Loss.real_install c (Loss.real_install s (Test.checked_suffix code test c s)) db

let defer (#a:Type0) (c:A.client) (s:A.server) (db:F.state{vacant c s db})
  (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code}) (test:a -> A.test) :
  Lemma (play c s test code db == D.expect (E.run code (Ref.step c s) db) (average c s test)) =
  let tr = E.run code (Ref.step c s) db in
  exact c s db code test;
  let both (ks:pair) = D.expect tr (scored c s test ks) in
  let one ck sk : Lemma (both (ck,sk) == masked c s test code db ck sk) =
    D.expect_ext tr (scored c s test (ck,sk)) (learn c s test ck sk) in
  FStar.Classical.forall_intro_2 one;
  joint_expect (masked c s test code db) both (inner c s test code db);
  Swap.exchange draws tr (scored c s test);
  D.expect_ext draws both (fun ks -> D.expect tr (scored c s test ks));
  D.expect_ext tr (fun v -> D.expect draws (fun ks -> scored c s test ks v)) (average c s test)

private let sum (l r:C.secret -> Tot real) (ks:pair) = l (fst ks) +. r (snd ks)
private let marginals (l r:C.secret -> Tot real) :
  Lemma (D.expect draws (sum l r) == D.expect (U.sample 32) l +. D.expect (U.sample 32) r) =
  let d = U.sample 32 in U.normalized 32;
  let f ck sk = l ck +. r sk in
  let outer ck = l ck +. D.expect d r in
  let one ck : Lemma (outer ck == D.expect d (f ck)) =
    Swap.constant d (l ck); D.expect_add d (fun _ -> l ck) r;
    D.expect_ext d (f ck) (fun sk -> l ck +. r sk) in
  FStar.Classical.forall_intro one; joint_expect f (sum l r) outer;
  Swap.constant d (D.expect d r); D.expect_add d l (fun _ -> D.expect d r);
  D.expect_ext d outer (fun ck -> l ck +. D.expect d r)

let collision (n:TLS.Dependencies.output_name) (st:F.state) (k:C.secret) =
  Risk.event n (X.encode k) st

private let hits (n:TLS.Dependencies.output_name) (st:F.state) :
  Lemma (D.expect (U.sample 32) (collision n st) <=. Risk.direction n st) =
  let obs k = Risk.event n k st in
  let one (k:W.word 256) : Lemma (obs k == collision n st (X.decode k)) = X.encode_decode k in
  FStar.Classical.forall_intro one; A.decoded obs (collision n st);
  Risk.fixed n st; D.expect_ext (S.uniform 256) obs (D.indicator (Risk.hit n st))

let terminal (#a:Type0) (test:a -> A.test) (v:E.result (a & F.state)) =
  match v with | E.Win -> 0.0R | E.Normal (x,_) -> A.uniform (test x)

let leaf (#a:Type0) (c:A.client) (s:A.server) (x:a) (st:F.state) (test:a -> A.test) :
  Lemma (let v = E.Normal (x,st) in let real = average c s test v in let independent = terminal test v in
    real <=. independent /\ independent <=. real +. Risk.direction CAT st +. Risk.direction SAT st) =
  let v:E.result (a & F.state) = E.Normal (x,st) in
  let g ks = scored c s test ks v in let f (ks:pair) = A.right (test x) (fst ks) (snd ks) in
  let l = collision CAT st in let r = collision SAT st in let alarm = sum l r in
  joint_expect (A.right (test x)) f (A.outer (test x));
  let one (ks:pair) : Lemma (g ks <=. f ks /\ f ks <=. g ks +. alarm ks) =
    let ck,sk = ks in
    assert (let keys = {N.client_app=ck;server_app=sk} in 0.0R <=. test x keys /\ test x keys <=. 1.0R);
    if Risk.hit CAT st (X.encode ck) then () else if Risk.hit SAT st (X.encode sk) then () in
  FStar.Classical.forall_intro one;
  D.supported_all draws (fun ks -> g ks <=. f ks); D.expect_mono draws g f;
  D.supported_all draws (fun ks -> f ks <=. g ks +. alarm ks); D.expect_mono draws f (fun ks -> g ks +. alarm ks);
  D.expect_add draws g alarm; marginals l r; hits CAT st; hits SAT st;
  D.expect_ext draws g (fun ks -> scored c s test ks v)

module Q = SSProve.QueryBound
module Ho = SSProve.Hoare

let cost (db:F.state) (fuel:nat) = of_int (Ref.size db + fuel) *. W.point_mass 256

private let win (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) :
  Lemma (average c s test E.Win == 0.0R) =
  let v:E.result (a & F.state) = E.Win in
  D.expect_ext draws (fun ks -> scored c s test ks v) (fun _ -> 0.0R);
  Swap.constant draws 0.0R

let joint (#a:Type0) (c:A.client) (s:A.server) (db:F.state{vacant c s db})
  (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code}) (fuel:nat{Q.bounded code fuel}) (test:a -> A.test) :
  Lemma (let real = play c s test code db in let independent = play c s (Test.random test) code db in
    real <=. independent +. cost db fuel /\ independent <=. real +. cost db fuel) =
  let step = Ref.step c s in let tr = E.run code step db in let limit = Ref.size db + fuel in
  let real = average c s test in let indep = average c s (Test.random test) in let charge = cost db fuel in
  Ref.bounded c s code fuel limit db; Ho.sound code step (Ref.below limit) db;
  let ok = Ho.outcome #a (Ref.below limit) in W.point_mass_bounds 256;
  assert (0.0R <=. of_int limit); assert (0.0R <=. charge);
  let one (v:E.result (a & F.state){ok v}) :
    Lemma (real v <=. indep v +. charge /\ indep v <=. real v +. charge) =
    match v with | E.Win ->
      win c s test; win c s (Test.random test)
    | E.Normal (x,st) ->
      leaf c s x st test; leaf c s x st (Test.random test); Test.uniform_random test x;
      assert (Risk.direction CAT st +. Risk.direction SAT st == of_int (Ref.size st) *. W.point_mass 256) in
  FStar.Classical.forall_intro one;
  D.supported_mono tr ok (fun v -> real v <=. indep v +. charge); D.expect_mono tr real (fun v -> indep v +. charge);
  D.supported_mono tr ok (fun v -> indep v <=. real v +. charge); D.expect_mono tr indep (fun v -> real v +. charge);
  D.expect_add tr real (fun _ -> charge); D.expect_add tr indep (fun _ -> charge);
  Swap.constant tr charge; D.expect_bounds tr (fun _ -> 1.0R);
  assert (D.expect tr (fun _ -> charge) <=. charge);
  defer c s db code test; defer c s db code (Test.random test)

module Iss = Atlas.KeySchedule.ActivePairSimulatorIssuance
module Exp = Atlas.KeySchedule.ActivePairSimulatorExpand
module Frame = Atlas.KeySchedule.ActiveAppSimulatorFrame
module Plan = Atlas.KeySchedule.Plan
module Sch = Atlas.KeySchedule.NoPSKExecution
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module K = TLS.Store
module CT = SSProve.Context
module O = SSProve.Oracle
module QC = Atlas.KeySchedule.ActiveAppQueryCost

private let nonnegative (db:F.state) (fuel:nat) : Lemma (0.0R <=. cost db fuel) =
  W.point_mass_bounds 256; assert (0.0R <=. of_int (Ref.size db + fuel))

private let fail (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (db:F.state) :
  Lemma (Test.game c s test O.Fail db == 0.0R) = ()

let application (#a:Type0) (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (parse:TLS.Check.transcript) (limit:nat)
  (x y:nat) (hello fin:bytes) (r:Sch.nodes{Sch.layout x y hello fin r})
  (canon:H.handle{H.name_of canon == AS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:Map.table) (st:TLS.Components.state) (key:S.secret)
  (c:A.client{c == Plan.address r.client_application}) (s:A.server{s == Plan.address r.server_application})
  (db:F.state{vacant c s db}) (k:unit -> Iss.code a) (fuel:nat{Q.bounded (k ()) fuel}) (test:E.result (a & Sim.state) -> A.test) :
  Lemma (requires Sch.compatible parse x y hello fin /\ m (Plan.address r.master) == Some canon /\
      (st.stores AS).keys canon == Some {K.value=key;honest=true} /\
      (forall ck sk. Frame.unread (P.keys c s ck sk) (k ())))
    (ensures (let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
      let code = CT.reduce (O.bind (Plan.program [r.client_application;r.server_application]) k) impl (m,st) in
      let real = Test.game c s test code db in let independent = Test.game c s (Test.random test) code db in
      real <=. independent +. cost db (QC.output_budget fuel) /\ independent <=. real +. cost db (QC.output_budget fuel))) =
  let p = Plan.address r.master in let left = Iss.address CAT fin p canon in let right = Iss.address SAT fin p canon in
  let sim = Sim.simulate pr dh 0 limit parse in let impl = F.implementation sim in
  nonnegative db (QC.output_budget fuel);
  Iss.application pr dh parse limit x y hello fin r canon m st key k;
  match Exp.evaluated pr limit SHA256 fin left.label key st with
  | None -> fail c s test db; fail c s (Test.random test) db
  | Some sc ->
  match Exp.evaluated pr limit SHA256 fin right.label key sc with
  | None -> Test.issuance_score c s test None db; Test.issuance_score c s (Test.random test) None db
  | Some sh ->
    let u = Map.put (Map.put m left.src left.dst) right.src right.dst,sh in
    let rest = CT.reduce (k ()) impl u in
    FStar.Classical.forall_intro_2 (fun ck sk -> Frame.reduce (P.keys c s ck sk) sim (k ()) u);
    QC.reduce pr dh 0 limit parse (k ()) fuel u;
    joint c s db rest (QC.output_budget fuel) test;
    Test.issuance_score c s test (Some rest) db; Test.issuance_score c s (Test.random test) (Some rest) db
