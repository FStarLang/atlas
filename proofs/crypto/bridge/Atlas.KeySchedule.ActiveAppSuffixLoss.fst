module Atlas.KeySchedule.ActiveAppSuffixLoss

open FStar.Real
module S = Atlas.KeySchedule.ActiveOutputSlots
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module F = TLS.OutputFunctionality
module D = SSProve.Distribution
module E = SSProve.Stopped

let one (#a:Type0) (_:a) = 1.0R
let complement (#a:Type0) (f:a -> Tot real) (x:a) = 1.0R -. f x
let bounded (#a:Type0) (f:a -> Tot real) = forall x. 0.0R <=. f x /\ f x <=. 1.0R

private let split (#a:Type0) (d:D.dist a) (f:a -> Tot real) :
  Lemma (D.expect d one == D.expect d f +. D.expect d (complement f)) =
  D.expect_add d f (complement f);
  D.expect_ext d (fun x -> f x +. complement f x) one

let missing (#a:Type0) (code:P.program a) (s:F.state) (t:S.slots) =
  D.expect (E.run code S.step t) one -. D.expect (E.run code F.step s) one

// The two handlers agree on surviving executions. Applying domination to
// both outcomes of the tester charges only the extra mass lost to aborts.
let compare (#a:Type0) (code:P.program a) (s:F.state) (t:S.slots{S.agrees s t})
  (f:S.test a F.state{bounded f}) (g:S.test a S.slots{bounded g /\
    f E.Win == g E.Win /\ (forall v u w. S.agrees u w ==> f (E.Normal (v,u)) == g (E.Normal (v,w)))}) :
  Lemma (let x = D.expect (E.run code F.step s) f in let y = D.expect (E.run code S.step t) g in
    x <=. y /\ y <=. x +. missing code s t) =
  S.simulate code s t f g;
  S.simulate code s t (complement f) (complement g);
  split (E.run code F.step s) f; split (E.run code S.step t) g

module A = Atlas.KeySchedule.ActiveAppFreshPair
module I = Atlas.KeySchedule.ActiveAppIssueContinuation
module L = Atlas.KeySchedule.ActiveInstallLoss
module H = SSProve.Hoare
module K = TLS.Store

let stored (#a:Type0) (test:a -> A.test) (c:A.client) (s:A.server) (v:E.result (a & F.state)) =
  match v with | E.Win -> 0.0R | E.Normal (x,db) -> A.observation c s (test x) db

private let terminal (#a:Type0) (test:a -> A.test) (c:A.client) (s:A.server) (x:a)
  (db:F.state) (t:S.slots{S.agrees db t}) :
  Lemma (stored test c s (E.Normal (x,db)) == P.actual test c s (E.Normal (x,t))) =
  match t c,t s with
  | Some ck,Some sk ->
    if ck.K.honest && sk.K.honest && FStar.List.Tot.length ck.K.value = 256 && FStar.List.Tot.length sk.K.value = 256
    then ()
  | _ -> ()

private let slot_range (#a:Type0) (test:a -> A.test) (c:A.client) (s:A.server) (v:E.result (a & S.slots)) :
  Lemma (0.0R <=. P.actual test c s v /\ P.actual test c s v <=. 1.0R) =
  match v with | E.Win -> () | E.Normal (x,t) ->
    match t c,t s with | Some ck,Some sk ->
      if ck.K.honest && sk.K.honest && FStar.List.Tot.length ck.K.value = 256 && FStar.List.Tot.length sk.K.value = 256 then
        let ks = {Atlas.KeySchedule.ActiveHandshake.client_app=Atlas.KeySchedule.Encoding.decode ck.K.value;
          server_app=Atlas.KeySchedule.Encoding.decode sk.K.value} in
        assert (0.0R <=. test x ks /\ test x ks <=. 1.0R)
    | _ -> ()

let checked_suffix (#a:Type0) (code:P.program a) (test:a -> A.test) (c:A.client) (s:A.server) (db:F.state) =
  D.expect (E.run code F.step db) (stored test c s)

private let suffix (#a:Type0) (code:P.program a) (test:a -> A.test) (c:A.client) (s:A.server) (db:F.state{S.coherent db}) :
  Lemma (let x = checked_suffix code test c s db in let y = I.suffix code test c s db in
    x <=. y /\ y <=. x +. missing code db (S.contents db)) =
  let range (v:E.result (a & F.state)) : Lemma (0.0R <=. stored test c s v /\ stored test c s v <=. 1.0R) =
    match v with | E.Win -> () | E.Normal (x,u) ->
    match A.read c u,A.read s u with | Some ck,Some sk ->
      let ks = {Atlas.KeySchedule.ActiveHandshake.client_app=ck;server_app=sk} in
      assert (0.0R <=. test x ks /\ test x ks <=. 1.0R) | _ -> () in
  FStar.Classical.forall_intro range;
  FStar.Classical.forall_intro (slot_range test c s);
  FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (fun u -> FStar.Classical.forall_intro (terminal test c s x u)));
  compare code db (S.contents db) (stored test c s) (P.actual test c s)

private let lift (h:Atlas.KeySchedule.ActiveAppInstall.app_handle) (db:F.state{S.coherent db})
  (f g z:F.state -> Tot real) :
  Lemma (requires forall u. S.coherent u ==> f u <=. g u /\ g u <=. f u +. z u)
    (ensures L.real_install h f db <=. L.real_install h g db /\
      L.real_install h g db <=. L.real_install h f db +. L.real_install h z db) =
  let d = F.step (F.Fresh h) db in
  let inv = H.outcome #unit (fun _ u -> S.coherent u) in
  let lo = L.observe f in let hi = L.observe g in let cost = L.observe z in
  let one (v:E.result (unit & F.state)) : Lemma (inv v ==> lo v <=. hi v /\ hi v <=. lo v +. cost v) =
    match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one; S.step_coherent (F.Fresh h) db;
  D.supported_mono d inv (fun v -> lo v <=. hi v);
  D.supported_mono d inv (fun v -> hi v <=. lo v +. cost v);
  D.expect_mono d lo hi; D.expect_mono d hi (fun v -> lo v +. cost v);
  D.expect_add d lo cost

let loss (#a:Type0) (code:P.program a) (db:F.state) = missing code db (S.contents db)

let challenge (#a:Type0) (c:A.client) (s:A.server)
  (db:F.state{S.coherent db /\ TLS.Log.query c (db TLS.Types.CAT).log == None /\ TLS.Log.query s (db TLS.Types.SAT).log == None})
  (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code}) (test:a -> A.test) :
  Lemma (let x = L.real_install c (L.real_install s (checked_suffix code test c s)) db in
    let y = D.expect (E.run code S.step (I.placeholder c s db)) (P.later test) in
    x <=. y /\ y <=. x +. L.cost c db +. L.cost s db +. L.real_install c (L.real_install s (loss code)) db) =
  let f = checked_suffix code test c s in let g = I.suffix code test c s in let z = loss code in
  introduce forall (u:F.state{S.coherent u}). f u <=. g u /\ g u <=. f u +. z u with (suffix code test c s u);
  introduce forall (u:F.state{S.coherent u}). L.real_install s f u <=. L.real_install s g u /\
    L.real_install s g u <=. L.real_install s f u +. L.real_install s z u with (lift s u f g z);
  lift c db (L.real_install s f) (L.real_install s g) (L.real_install s z);
  I.challenge c s db code test

module Frame = Atlas.KeySchedule.ActiveAppSimulatorFrame
module Addr = Atlas.KeySchedule.ActiveAppAddressTest
module CT = SSProve.Context
module O = SSProve.Oracle
module Core = TLS.Core
module N = Atlas.KeySchedule.ActiveHandshake

let nominated (#t #local:Type0) (a:N.adversary) (c:A.client) (s:A.server)
  (v:E.result (Addr.choice t & local)) : A.test =
  match v with | E.Win -> fun _ -> 0.0R | E.Normal (x,_) -> Addr.test a c s x

let core (#t #local:Type0) (a:N.adversary) (c:A.client) (s:A.server)
  (db:F.state{S.coherent db /\ TLS.Log.query c (db TLS.Types.CAT).log == None /\ TLS.Log.query s (db TLS.Types.SAT).log == None})
  (sim:F.simulator local) (st:local)
  (prog:O.code Core.request Core.response (Addr.choice t){forall ck sk. Frame.unread (P.keys c s ck sk) prog}) :
  Lemma (let code = CT.reduce prog (F.implementation sim) st in let test = nominated #t #local a c s in
    let x = L.real_install c (L.real_install s (checked_suffix code test c s)) db in
    let y = D.expect (E.run code S.step (I.placeholder c s db)) (P.later test) in
    x <=. y /\ y <=. x +. L.cost c db +. L.cost s db +. L.real_install c (L.real_install s (loss code)) db) =
  FStar.Classical.forall_intro_2 (fun ck sk -> Frame.reduce (P.keys c s ck sk) sim prog st);
  challenge c s db (CT.reduce prog (F.implementation sim) st) (nominated #t #local a c s)

private let uniform_range (f:A.test) : Lemma (0.0R <=. A.uniform f /\ A.uniform f <=. 1.0R) =
  let d = Atlas.KeySchedule.Entropy.sample 32 in
  let inner ck : Lemma (0.0R <=. A.outer f ck /\ A.outer f ck <=. 1.0R) =
    introduce forall sk. 0.0R <=. A.right f ck sk /\ A.right f ck sk <=. 1.0R with
      (assert (let ks = {N.client_app=ck;server_app=sk} in 0.0R <=. f ks /\ f ks <=. 1.0R));
    D.expect_bounds d (A.right f ck) in
  FStar.Classical.forall_intro inner; D.expect_bounds d (A.outer f)

let random (#a:Type0) (test:a -> A.test) (x:a) : A.test =
  uniform_range (test x); fun _ -> A.uniform (test x)

private let constant (v:real{0.0R <=. v /\ v <=. 1.0R}) :
  Lemma (A.uniform (fun _ -> v) == v) =
  let d = Atlas.KeySchedule.Entropy.sample 32 in
  Atlas.KeySchedule.Entropy.normalized 32;
  Atlas.KeySchedule.EntropyFactor.constant d v;
  let inner ck : Lemma (A.outer (fun _ -> v) ck == v) =
    D.expect_ext d (A.right (fun _ -> v) ck) (fun _ -> v) in
  FStar.Classical.forall_intro inner; D.expect_ext d (A.outer (fun _ -> v)) (fun _ -> v)

let uniform_random (#a:Type0) (test:a -> A.test) (x:a) :
  Lemma (A.uniform (random test x) == A.uniform (test x)) =
  uniform_range (test x); constant (A.uniform (test x))

let joint (#a:Type0) (c:A.client) (s:A.server)
  (db:F.state{S.coherent db /\ TLS.Log.query c (db TLS.Types.CAT).log == None /\ TLS.Log.query s (db TLS.Types.SAT).log == None})
  (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code}) (test:a -> A.test) :
  Lemma (let play t = L.real_install c (L.real_install s (checked_suffix code t c s)) db in
    let cost = L.cost c db +. L.cost s db +. L.real_install c (L.real_install s (loss code)) db in
    play test <=. play (random test) +. cost /\ play (random test) <=. play test +. cost) =
  challenge c s db code test; challenge c s db code (random test);
  let leaf (v:E.result (a & S.slots)) : Lemma (P.later test v == P.later (random test) v) =
    match v with | E.Win -> () | E.Normal (x,_) -> uniform_range (test x); constant (A.uniform (test x)) in
  FStar.Classical.forall_intro leaf;
  D.expect_ext (E.run code S.step (I.placeholder c s db)) (P.later test) (P.later (random test))

module Iss = Atlas.KeySchedule.ActivePairSimulatorIssuance
module Exp = Atlas.KeySchedule.ActivePairSimulatorExpand
module Plan = Atlas.KeySchedule.Plan
module Sch = Atlas.KeySchedule.NoPSKExecution
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module Handles = TLS.Handles
open TLS.Types

private let ignore_unit (#a:Type0) (p:P.program a) (_:unit) = p

private let fresh_run (#a:Type0) (h:Atlas.KeySchedule.ActiveAppInstall.app_handle) (p:P.program a)
  (test:S.test a F.state{test E.Win == 0.0R}) (score:F.state -> Tot real) (db:F.state) :
  Lemma (requires forall u. score u == D.expect (E.run p F.step u) test)
    (ensures D.expect (E.run (Iss.fresh h p) F.step db) test == L.real_install h score db) =
  assert (Iss.fresh h p == O.Call #F.request #F.response (F.Fresh h) (ignore_unit p)) by (FStar.Tactics.trefl ());
  assert (L.real_install h score db == D.expect (F.step (F.Fresh h) db) (L.observe score)) by (FStar.Tactics.trefl ());
  S.call F.step (F.Fresh h) (ignore_unit p) test db;
  D.expect_ext (F.step (F.Fresh h) db) (S.tail_score F.step (F.Fresh h) (ignore_unit p) test)
    (L.observe score)

private let played (#a:Type0) (c:A.client) (s:A.server) (p:P.program a) (test:a -> A.test) (db:F.state) :
  Lemma (D.expect (E.run (Iss.fresh c (Iss.fresh s p)) F.step db) (stored test c s) ==
    L.real_install c (L.real_install s (checked_suffix p test c s)) db) =
  let f = stored test c s in
  let eq (u:F.state) : Lemma (D.expect (E.run (Iss.fresh s p) F.step u) f ==
    L.real_install s (checked_suffix p test c s) u) =
    fresh_run s p f (checked_suffix p test c s) u in
  FStar.Classical.forall_intro eq;
  fresh_run c (Iss.fresh s p) f (L.real_install s (checked_suffix p test c s)) db

let game (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (p:P.program a) (db:F.state) =
  D.expect (E.run p F.step db) (stored test c s)

let issuance_score (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test)
  (suffix:option (P.program a)) (db:F.state) :
  Lemma (match suffix with
    | None -> game c s test (Iss.fresh c O.Fail) db == 0.0R
    | Some p -> game c s test (Iss.fresh c (Iss.fresh s p)) db ==
      L.real_install c (L.real_install s (checked_suffix p test c s)) db) =
  match suffix with
  | None -> fresh_run c (O.Fail <: P.program a) (stored test c s) (fun _ -> 0.0R) db;
    Atlas.KeySchedule.EntropyFactor.constant (F.step (F.Fresh c) db) 0.0R;
    D.expect_ext (F.step (F.Fresh c) db) (L.observe (fun _ -> 0.0R)) (fun _ -> 0.0R)
  | Some p -> played c s p test db

let application (#a:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit:nat)
  (x y:nat) (hello fin:bytes) (r:Sch.nodes{Sch.layout x y hello fin r})
  (canon:Handles.handle{Handles.name_of canon == AS /\ Handles.algorithm canon == Some SHA256 /\ Handles.level canon <= limit})
  (m:Map.table) (st:TLS.Components.state) (key:TLS.Secrets.secret)
  (c:A.client{c == Plan.address r.client_application}) (s:A.server{s == Plan.address r.server_application})
  (db:F.state{S.coherent db /\ TLS.Log.query c (db CAT).log == None /\ TLS.Log.query s (db SAT).log == None})
  (k:unit -> Iss.code a) (test:E.result (a & Sim.state) -> A.test) :
  Lemma (requires Sch.compatible parse x y hello fin /\ m (Plan.address r.master) == Some canon /\
      (st.stores AS).keys canon == Some {K.value=key;honest=true} /\
      (forall ck sk. Frame.unread (P.keys c s ck sk) (k ())))
    (ensures (let p = Plan.address r.master in let left = Iss.address CAT fin p canon in let right = Iss.address SAT fin p canon in
      let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
      let code = CT.reduce (O.bind (Plan.program [r.client_application;r.server_application]) k) impl (m,st) in
      let cost = match Exp.evaluated pr limit SHA256 fin left.label key st with | None -> 0.0R | Some sc ->
        match Exp.evaluated pr limit SHA256 fin right.label key sc with | None -> 0.0R | Some sh ->
        let rest = CT.reduce (k ()) impl (Map.put (Map.put m left.src left.dst) right.src right.dst,sh) in
        L.cost c db +. L.cost s db +. L.real_install c (L.real_install s (loss rest)) db in
      game c s test code db <=. game c s (random test) code db +. cost /\
      game c s (random test) code db <=. game c s test code db +. cost)) =
  let p = Plan.address r.master in let left = Iss.address CAT fin p canon in let right = Iss.address SAT fin p canon in
  let sim = Sim.simulate pr dh 0 limit parse in let impl = F.implementation sim in
  Iss.application pr dh parse limit x y hello fin r canon m st key k;
  match Exp.evaluated pr limit SHA256 fin left.label key st with | None -> () | Some sc ->
  match Exp.evaluated pr limit SHA256 fin right.label key sc with
  | None ->
    fresh_run c (O.Fail <: P.program (E.result (a & Sim.state))) (stored test c s) (fun _ -> 0.0R) db;
    fresh_run c (O.Fail <: P.program (E.result (a & Sim.state))) (stored (random test) c s) (fun _ -> 0.0R) db
  | Some sh ->
    let u = Map.put (Map.put m left.src left.dst) right.src right.dst,sh in
    let rest = CT.reduce (k ()) impl u in
    FStar.Classical.forall_intro_2 (fun ck sk -> Frame.reduce (P.keys c s ck sk) sim (k ()) u);
    joint c s db rest test;
    played c s rest test db; played c s rest (random test) db
