module Atlas.KeySchedule.ActiveAppFreshPair

open FStar.Real
module D = SSProve.Distribution
module W = SSProve.Word
module S = TLS.Secrets
module H = TLS.Handles
module F = TLS.OutputFunctionality
module K = TLS.Store
module Log = TLS.Log
module A = Atlas.KeySchedule.ActiveAppInstall
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module X = Atlas.KeySchedule.Encoding
module U = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec
module N = Atlas.KeySchedule.ActiveHandshake
module L = FStar.List.Tot

type client = h:A.app_handle{H.name_of h == TLS.Types.CAT}
type server = h:A.app_handle{H.name_of h == TLS.Types.SAT}
type test = f:(N.app_keys -> Tot real){forall ks. 0.0R <=. f ks /\ f ks <=. 1.0R}

let read (h:A.app_handle) (s:F.state) : option C.secret =
  let slot = s (H.name_of h) in
  match Log.query h slot.log,slot.keys h with
  | Some src, Some key -> if src = h && key.K.honest && L.length key.K.value = 256
    then Some (X.decode key.K.value) else None
  | _ -> None

let observation (c:client) (s:server) (f:test) (db:F.state) =
  match read c db,read s db with
  | Some ck,Some sk -> f {N.client_app=ck;server_app=sk}
  | _ -> 0.0R

let right (f:test) (ck sk:C.secret) = f {N.client_app=ck;server_app=sk}
let outer (f:test) (ck:C.secret) = D.expect (U.sample 32) (right f ck)
let uniform (f:test) = D.expect (U.sample 32) (outer f)

let decoded (obs:S.secret -> Tot real) (test:C.secret -> Tot real) :
  Lemma (requires forall (k:W.word 256). obs k == test (X.decode k))
    (ensures D.expect (S.uniform 256) obs == D.expect (U.sample 32) test) =
  let bits (k:W.word 256) = test (X.decode k) in
  D.expect_map_as #(W.word 256) #S.secret (W.uniform 256) (fun k -> k) obs bits;
  D.expect_map_as #(W.word 256) #C.secret (W.uniform 256) (fun k -> X.decode k) test bits;
  assert (S.uniform 256 == D.map #(W.word 256) #S.secret (fun k -> k) (W.uniform 256)) by (FStar.Tactics.trefl ());
  assert (U.sample 32 == D.map #(W.word 256) #C.secret (fun k -> X.decode k) (W.uniform 256)) by (FStar.Tactics.trefl ())

private let both (c:client) (s:server) (db:F.state) (ck sk:W.word 256) (f:test) :
  Lemma (observation c s f (A.install s (A.install c db ck) sk) == f {N.client_app=X.decode ck;server_app=X.decode sk}) =
  let once = A.install c db ck in let twice = A.install s once sk in
  A.installed c db ck; A.installed s once sk;
  assert (twice TLS.Types.CAT == once TLS.Types.CAT);
  assert (A.stored c ck twice)

let fresh (c:client) (s:server) (db:F.state) (f:test) :
  Lemma (requires Log.query c (db TLS.Types.CAT).log == None /\ Log.query s (db TLS.Types.SAT).log == None)
    (ensures (let score = Loss.real_install c (Loss.real_install s (observation c s f)) db in
      score <=. uniform f /\ uniform f <=. score +. Loss.cost c db +. Loss.cost s db)) =
  let obs = observation c s f in
  let range (st:F.state) : Lemma (0.0R <=. obs st /\ obs st <=. 1.0R) =
    match read c st,read s st with | Some _,Some _ | _,_ -> () in
  FStar.Classical.forall_intro range; Loss.joint c s db obs;
  let one (ck:W.word 256) : Lemma (Loss.installed c db (Loss.independent s obs) ck == outer f (X.decode ck)) =
    let once = A.install c db ck in
    FStar.Classical.forall_intro (fun sk -> both c s db ck sk f);
    decoded (Loss.installed s once obs) (right f (X.decode ck)) in
  FStar.Classical.forall_intro one;
  decoded (Loss.installed c db (Loss.independent s obs)) (outer f);
  assert (Loss.independent c (Loss.independent s obs) db == D.expect (S.uniform 256) (Loss.installed c db (Loss.independent s obs))) by (FStar.Tactics.trefl ());
  assert (Loss.independent c (Loss.independent s obs) db == uniform f)

module Filter = Atlas.KeySchedule.TerminalFilter
module Nom = Atlas.KeySchedule.ActiveAppNomination

let observe (a:N.adversary) (history:N.history) (i:N.sid) (rv:N.reveals) (ks:N.app_keys) :
  r:real{0.0R <=. r /\ r <=. 1.0R} =
  let d = a.distinguish history i rv (Some ks) in
  D.probability_bounds d Filter.accepts; Filter.win d

private let wins (#t:Type0) (d:D.dist t) (k:t -> D.dist bool) (score:t -> Tot real)
  (out:D.dist bool{out == D.bind d k}) :
  Lemma (requires forall x. Filter.win (k x) == score x)
    (ensures Filter.win out == D.expect d score) =
  D.expect_bind d k (D.indicator Filter.accepts);
  D.expect_ext d (fun x -> D.expect (k x) (D.indicator Filter.accepts)) score

private let inner (a:N.adversary) (h:N.history) (i:N.sid) (rv:N.reveals) (ck:C.secret) :
  Lemma (Filter.win (N.random_server a.distinguish h i rv ck) == outer (observe a h i rv) ck) =
  wins (U.sample 32) (N.supplied_pair a.distinguish h i rv ck) (right (observe a h i rv) ck) (N.random_server a.distinguish h i rv ck)

let random_test (a:N.adversary) (h:N.history) (i:N.sid) (rv:N.reveals) :
  Lemma (Filter.win (N.random_pair a.distinguish h i rv) == uniform (observe a h i rv)) =
  FStar.Classical.forall_intro (inner a h i rv);
  wins (U.sample 32) (N.random_server a.distinguish h i rv) (outer (observe a h i rv)) (N.random_pair a.distinguish h i rv)

let random_answer (#t:Type0) (a:N.adversary) (w:N.world t) (i:N.sid{Some? (N.nominated_keys w i)}) :
  Lemma (Filter.win (Nom.selected a true w i) == uniform (observe a w.public_log i (N.revealed w i))) =
  N.answer_ideal a.distinguish w i;
  assert (Nom.selected a true w i == N.answer a.distinguish true w i);
  random_test a w.public_log i (N.revealed w i)

// Reissuing an existing address is not a new draw, even if a different
// session is the one that nominates it.
private let repeat (h:A.app_handle) (k:W.word 256) (db:F.state{A.stored h k db}) :
  Lemma (F.step (F.Fresh h) db == D.Return (SSProve.Stopped.Normal ((),F.put db (H.name_of h) (db (H.name_of h))))) =
  let tag = {K.algorithm=Some TLS.Types.SHA256;value=S.zeros 256} in
  K.repeat_set true Log.F Log.NoMap (Some 0) h true tag (db (H.name_of h)) h

let repeated (c:client) (s:server) (ck sk:W.word 256) (db:F.state{A.stored c ck db /\ A.stored s sk db}) (f:test) :
  Lemma (Loss.real_install c (Loss.real_install s (observation c s f)) db ==
    f {N.client_app=X.decode ck;server_app=X.decode sk}) =
  repeat c ck db; let once = F.put db TLS.Types.CAT (db TLS.Types.CAT) in
  assert (A.stored s sk once /\ A.stored c ck once);
  repeat s sk once; let twice = F.put once TLS.Types.SAT (once TLS.Types.SAT) in
  assert (A.stored c ck twice /\ A.stored s sk twice)
