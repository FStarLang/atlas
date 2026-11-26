module Atlas.KeySchedule.ActiveAppIdealInstall

open TLS.Types
module App = Atlas.KeySchedule.ActiveAppInstall
module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module Guard = Atlas.KeySchedule.ActiveAppGuardedTest
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module G = Atlas.KeySchedule.ActiveAppPlanGame
module M = Atlas.KeySchedule.ActiveAppMasterPrefix
module J = Atlas.KeySchedule.ActivePairSimulatorIssuance
module T = Atlas.KeySchedule.ActivePairSimulatorExpand
module P = Atlas.KeySchedule.Plan
module Sup = Atlas.KeySchedule.StoppedSupport
module CT = SSProve.Context
module H = SSProve.Hoare
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module W = SSProve.Word
module S = TLS.Secrets
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Log = TLS.Log
module L = FStar.List.Tot

let resident (c:Pair.client) (s:Pair.server) (db:F.state) =
  exists (ck sk:W.word 256). App.stored c ck db /\ App.stored s sk db

private let survive (#a:Type0) (c:Pair.client) (s:Pair.server) (p:J.output a) (db:F.state)
  (post:a -> F.state -> prop) (ck sk:W.word 256) :
  Lemma (requires App.stored c ck db /\ App.stored s sk db /\ (forall v u. resident c s u ==> post v u))
    (ensures H.wp p F.step post db) =
  App.persistent c ck db p; App.persistent s sk db p;
  let keep (_:a) (u:F.state) = App.stored c ck u /\ App.stored s sk u in
  H.join (E.run p F.step db) (fun _ u -> App.stored c ck u) (fun _ u -> App.stored s sk u) keep;
  let one (v:a) (u:F.state) : Lemma (keep v u ==> post v u) =
    if keep v u then introduce exists (x y:W.word 256). App.stored c x u /\ App.stored s y u with ck sk and () in
  FStar.Classical.forall_intro_2 one;
  Sup.complete p F.step keep db;
  H.consequence p F.step keep post db

private let uniform_bind (#a:Type0) (law:S.secret -> D.dist a) (ok:a -> prop) :
  Lemma (requires forall (v:W.word 256). D.supported (law v) ok)
    (ensures D.supported (D.bind (S.uniform 256) law) ok) =
  let p (v:S.secret) = D.supported (law v) ok in
  D.supported_all (W.uniform 256) (fun v -> p v);
  D.supported_map #(W.word 256) #S.secret (W.uniform 256) (fun v -> v) p;
  assert (S.uniform 256 == D.map #(W.word 256) #S.secret (fun v -> v) (W.uniform 256)) by (FStar.Tactics.trefl ());
  D.supported_bind (S.uniform 256) law ok

private let fresh_step (h:App.app_handle) (db:F.state) (after:E.result (unit & F.state) -> prop) :
  Lemma (requires Log.query h (db (TLS.Handles.name_of h)).log == None /\ after E.Win /\
      (forall (key:W.word 256). after (E.Normal ((),App.install h db key))))
    (ensures D.supported (F.step (F.Fresh h) db) after) =
  Loss.law h db;
  let law = Loss.outcome h db in
  let each (k:W.word 256) : Lemma (D.supported (law k) after) =
    match Log.collision_action Log.F 0 true k (db (TLS.Handles.name_of h)).log.entries with
      | Log.Allow | Log.Abort | Log.Win -> () in
  FStar.Classical.forall_intro each; uniform_bind law after

private let fresh (#a:Type0) (h:App.app_handle) (db:F.state) (p:J.output a) (post:a -> F.state -> prop) :
  Lemma (requires Log.query h (db (TLS.Handles.name_of h)).log == None /\
      (forall (key:W.word 256). H.wp p F.step post (App.install h db key)))
    (ensures H.wp (J.fresh h p) F.step post db) =
  let after = H.outcome #unit (fun _ u -> H.wp p F.step post u) in
  fresh_step h db after;
  assert (H.wp (J.fresh h p) F.step post db == D.supported (F.step (F.Fresh h) db)
    (H.outcome #unit (fun _ u -> H.wp p F.step post u))) by (FStar.Tactics.trefl ())

private let paired (#a:Type0) (c:Pair.client) (s:Pair.server) (p:J.output a) (db:F.state{Guard.vacant c s db})
  (post:a -> F.state -> prop{forall v u. resident c s u ==> post v u}) :
  Lemma (H.wp (J.fresh c (J.fresh s p)) F.step post db) =
  let one (ck:W.word 256) : Lemma (H.wp (J.fresh s p) F.step post (App.install c db ck)) =
    let once = App.install c db ck in App.installed c db ck;
    assert (once SAT == db SAT);
    let two (sk:W.word 256) : Lemma (H.wp p F.step post (App.install s once sk)) =
      let twice = App.install s once sk in App.installed s once sk;
      assert (twice CAT == once CAT); survive c s p twice post ck sk in
    FStar.Classical.forall_intro two; fresh s once p post in
  FStar.Classical.forall_intro one; fresh c db (J.fresh s p) post

let has_rows (#a:Type0) (e:G.context) (_:a) (state:Sim.state & F.state) =
  resident (G.c e) (G.s e) (snd state)

let installed (#a:Type0) (e:G.context) (k:unit -> J.code a) (u:Sim.state{M.master e.r u})
  (db:F.state{Guard.vacant (G.c e) (G.s e) db}) :
  Lemma (let prog = G.app e k () in let handler = CT.interpret (G.impl e) F.step in
    D.supported (E.run prog handler (u,db)) (H.outcome #a (has_rows e))) =
  let r = e.r in let h = P.address r.master in let m,st = u in
  let Some key = (st.stores AS).keys h in
  M.master_mapping r u;
  J.application e.pr e.dh e.parse e.limit e.x e.y e.hello e.fin r h m st key.value k;
  let left = J.address CAT e.fin h h in let right = J.address SAT e.fin h h in
  let c = G.c e in let s = G.s e in
  [@@FStar.Attributes.inline_let_vc] let post = has_rows #a e in
  let ok = Sup.nested post in
  [@@FStar.Attributes.inline_let_vc] let prog = G.app e k () in
  [@@FStar.Attributes.inline_let_vc] let impl = G.impl e in let code = CT.reduce prog impl u in
  (match T.evaluated e.pr e.limit SHA256 e.fin left.label key.value st with
   | None -> assert (code == O.Fail)
   | Some sc -> match T.evaluated e.pr e.limit SHA256 e.fin right.label key.value sc with
     | None -> assert (code == J.fresh c O.Fail); fresh c db O.Fail ok
     | Some sh ->
       let t = TLS.Mapping.put (TLS.Mapping.put m left.src left.dst) right.src right.dst,sh in
       let tail = CT.reduce (k ()) impl t in
       assert (code == J.fresh c (J.fresh s tail));
       introduce forall z b. resident c s b ==> ok z b with (match z with | E.Win | E.Normal _ -> ());
       paired c s tail db ok);
  Sup.interpreted prog impl F.step post u db;
  H.sound prog (CT.interpret impl F.step) post (u,db)

module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Frame = Atlas.KeySchedule.ActiveAppSimulatorFrame
module Hidden = Atlas.KeySchedule.ActiveAppHiddenPair
module QC = Atlas.KeySchedule.ActiveAppQueryCost
module Ordered = Atlas.KeySchedule.ActiveAppOrderedIssue
module Q = SSProve.QueryBound
module Core = TLS.Core
module First = Atlas.KeySchedule.ActiveAppFirstIssue
module Bind = Atlas.KeySchedule.ActiveAppPlanBind

private let certify (impl:Bind.impl) (p:Test.prefix) (c:Pair.client) (s:Pair.server) (fuel:nat) (u:Sim.state) (db:F.state) :
  Lemma (requires Guard.vacant c s db /\ Ordered.ordered c s (CT.reduce p impl u) /\
    Q.bounded (CT.reduce p impl u) fuel /\ (forall ck sk. Hidden.unread (Hidden.keys c s ck sk) (CT.reduce p impl u)) /\
    D.supported (E.run p (CT.interpret impl F.step) (u,db)) (Test.selected_pair c s))
    (ensures Test.branch_ok impl p c s fuel u db) =
  assert (First.usable c s (CT.reduce p impl u) fuel)

let selects (c:Pair.client) (s:Pair.server) (v:option Test.target) =
  match v with | None -> True | Some (_,_,x,y) -> x == c /\ y == s

let retain (c:Pair.client) (s:Pair.server) (v:option Test.target) : Test.prefix =
  match v with | Some (_,_,x,y) -> if x = c && y = s then O.Ret v else O.Ret None
  | None -> O.Ret None

let continuation (e:G.context) (p:Test.prefix) (_:unit) = O.bind p (retain (G.c e) (G.s e))

private let rec filtered_reads (pair:Hidden.pair) (p:Test.prefix{Frame.unread pair p}) :
  Lemma (Frame.unread pair (O.bind p (retain pair.c pair.s))) (decreases p) =
  match p with | O.Fail -> () | O.Ret v -> (match v with | None | Some _ -> ())
  | O.Flip l r | O.Choose _ l r -> filtered_reads pair l; filtered_reads pair r
  | O.Call q k ->
    assert (Frame.unread pair (O.Call q k) == (Frame.allowed pair q /\ (forall v. Frame.unread pair (k v))))
      by (FStar.Tactics.trefl ());
    FStar.Classical.forall_intro (fun v -> filtered_reads pair (k v));
    assert (Frame.unread pair (O.bind (O.Call q k) (retain pair.c pair.s)) ==
      (Frame.allowed pair q /\ (forall v. Frame.unread pair (O.bind (k v) (retain pair.c pair.s)))))
      by (FStar.Tactics.trefl ())

private let cons (#a:Type0) (pair:Hidden.pair) (q:Core.request{Frame.allowed pair q}) (tail:J.code a) :
  Lemma (requires Frame.unread pair tail) (ensures Frame.unread pair (O.Call q (fun _ -> tail))) =
  assert (Frame.unread pair (O.Call q (fun _ -> tail)) ==
    (Frame.allowed pair q /\ (forall (_:Core.response q). Frame.unread pair tail))) by (FStar.Tactics.trefl ())

private let rec prepend (#a:Type0) (pair:Hidden.pair) (ops:list P.legal_operation)
  (k:unit -> J.code a) : Lemma (requires Frame.unread pair (k ()))
    (ensures Frame.unread pair (O.bind (P.program ops) k)) (decreases ops) =
  match ops with | [] -> () | op::rest ->
    prepend pair rest k;
    (match op with | P.ExtractNode n l r ->
      cons pair (Core.Extract n l r) (O.bind (P.program rest) k);
      assert (O.bind (P.program (P.ExtractNode n l r::rest)) k ==
        O.Call (Core.Extract n l r) (fun _ -> O.bind (P.program rest) k)) by (FStar.Tactics.trefl ())
    | P.ExpandNode n h args ->
      cons pair (Core.Expand n h false args) (O.bind (P.program rest) k);
      assert (O.bind (P.program (P.ExpandNode n h args::rest)) k ==
        O.Call (Core.Expand n h false args) (fun _ -> O.bind (P.program rest) k)) by (FStar.Tactics.trefl ()))

private let select_wp (#t:Type0) (c:Pair.client) (s:Pair.server) (p:Test.prefix)
  (step:E.handler Core.request Core.response t) (start:t) :
  Lemma (H.wp (O.bind p (retain c s)) step (fun v _ -> selects c s v) start) =
  let middle (_:option Test.target) (_:t) = True in
  D.supported_all (E.run p step start) (H.outcome middle);
  Sup.complete p step middle start;
  let one (v:option Test.target) (u:t) : Lemma (H.wp (retain c s v) step (fun v _ -> selects c s v) u) =
    match v with | None | Some _ -> () in
  H.bind_rule p (retain c s) step middle (fun v _ -> selects c s v) one start

let branch (e:G.context) (p:Test.prefix) (fuel:nat{Q.bounded p fuel}) (u:Sim.state{M.master e.r u})
  (db:F.state{Guard.vacant (G.c e) (G.s e) db}) :
  Lemma (requires G.unread e (fun _ -> p))
    (ensures Test.branch_ok (G.impl e) (G.app e (continuation e p) ()) (G.c e) (G.s e)
      (QC.output_budget (fuel+2)) u db) =
  let c = G.c e in let s = G.s e in let k = continuation e p in
  let prog = G.app e k () in let step = CT.interpret (G.impl e) F.step in
  let ops = [e.r.client_application;e.r.server_application] in let pre = P.program ops in
  let post v (_:Sim.state & F.state) = selects c s v in
  let middle (_:unit) (_:Sim.state & F.state) = True in
  D.supported_all (E.run pre step (u,db)) (H.outcome middle);
  Sup.complete pre step middle (u,db);
  H.bind_rule pre k step middle post (fun _ t -> select_wp c s p step t) (u,db);
  H.sound prog step post (u,db); installed e k u db;
  let d = E.run prog step (u,db) in let tagged = H.outcome post in
  let rows = H.outcome (has_rows #(option Test.target) e) in
  let one (z:Test.outcome) : Lemma (tagged z /\ rows z ==> Test.selected_pair c s z) =
    match z with | E.Win | E.Normal (None,_) | E.Normal (Some _,_) -> () in
  FStar.Classical.forall_intro one; D.supported_conj d tagged rows;
  D.supported_mono d (fun z -> tagged z /\ rows z) (Test.selected_pair c s);
  let ret (v:option Test.target) : Lemma (Q.bounded (retain c s v) 0) = match v with | Some _ | None -> () in
  FStar.Classical.forall_intro ret; Q.bind p (retain c s) fuel 0;
  P.bounded ops; Q.bind pre k 2 fuel;
  QC.reduce e.pr e.dh 0 e.limit e.parse prog (fuel+2) u;
  let unread (ck sk:TLS13.Crypto.Spec.secret) : Lemma
      (Hidden.unread (Hidden.keys c s ck sk) (CT.reduce prog (G.impl e) u)) =
    let pair = Hidden.keys c s ck sk in
    filtered_reads pair p; prepend pair ops k;
    Frame.reduce pair (Sim.simulate e.pr e.dh 0 e.limit e.parse) prog u in
  FStar.Classical.forall_intro_2 unread;
  let h = P.address e.r.master in let m,st = u in let Some row = (st.stores AS).keys h in
  M.master_mapping e.r u; Ordered.paired_layout e.x e.y e.hello e.fin e.r;
  Ordered.application e.pr e.dh e.parse e.limit e.x e.y e.hello e.fin e.r h m st row.value c s true k;
  assert (Ordered.ordered c s (CT.reduce prog (G.impl e) u));
  certify (G.impl e) prog c s (QC.output_budget (fuel+2)) u db

module Ad = Atlas.KeySchedule.Adaptive
module N = Atlas.KeySchedule.NoPSKExecution
module Slot = Atlas.KeySchedule.ActiveOutputSlots

type checkpoint (e:G.context) = b:bytes{N.compatible e.parse e.x e.y e.hello b}

let at_finished (e:G.context) (fin:checkpoint e) : G.context =
  {e with fin=fin; r=N.make_nodes e.x e.y e.hello fin}

let issued (e:G.context) (p:checkpoint e -> Test.prefix) (fin:checkpoint e) : Test.prefix =
  let f = at_finished e fin in G.app f (continuation f (p fin)) ()

let pair_at (e:G.context) (fin:checkpoint e) : Pair.client & Pair.server =
  let f = at_finished e fin in G.c f,G.s f

let budget_at (e:G.context) (fuel:checkpoint e -> nat) (fin:checkpoint e) = QC.output_budget (fuel fin + 2)

let cut_post (e:G.context) (p:checkpoint e -> Test.prefix) (fuel:checkpoint e -> nat)
  (fin:checkpoint e) (t:Bind.both) =
  let c,s = pair_at e fin in Test.branch_ok (G.impl e) (issued e p fin) c s (budget_at e fuel fin) (fst t) (snd t)

let available (e:G.context) (db:F.state) (fin:checkpoint e) =
  let c,s = pair_at e fin in Guard.vacant c s db

let populated_cut (e:G.context) (db:F.state) (p:checkpoint e -> Test.prefix)
  (fuel:(fin:checkpoint e -> n:nat{Q.bounded (p fin) n}))
  (d:D.dist (checkpoint e)) (t:Bind.both{G.reads_ready e db () t}) :
  Lemma (requires D.supported d (fun fin -> available e db fin /\ G.unread (at_finished e fin) (fun _ -> p fin)))
    (ensures H.wp (O.sample #Core.request #Core.response d) (CT.interpret (G.impl e) F.step) (cut_post e p fuel) t) =
  [@@FStar.Attributes.inline_let_vc] let ok fin = available e db fin /\ G.unread (at_finished e fin) (fun _ -> p fin) in
  [@@FStar.Attributes.inline_let_vc] let post = cut_post e p fuel in
  let each (fin:checkpoint e) : Lemma (ok fin ==> post fin t) =
    if ok fin then (
      let ctx = at_finished e fin in
      assert (ctx.r.master == e.r.master);
      assert (M.master ctx.r (fst t) /\ Guard.vacant (G.c ctx) (G.s ctx) (snd t));
      branch ctx (p fin) (fuel fin) (fst t) (snd t)) in
  FStar.Classical.forall_intro each;
  D.supported_mono d ok (fun fin -> post fin t);
  H.sample d (CT.interpret (G.impl e) F.step) post t

let fresh_cut (e:G.context) (p:checkpoint e -> Test.prefix)
  (fuel:(fin:checkpoint e -> n:nat{Q.bounded (p fin) n}))
  (fin:checkpoint e) (t:Bind.both{G.reads_ready e F.initial () t}) :
  Lemma (requires G.unread (at_finished e fin) (fun _ -> p fin)) (ensures cut_post e p fuel fin t) =
  let f = at_finished e fin in let u,db = t in
  assert (f.r.master == e.r.master);
  assert (M.master f.r u /\ Guard.vacant (G.c f) (G.s f) db);
  branch f (p fin) (fuel fin) u db

let sampled_cut (e:G.context) (draw:Ad.answer -> Ad.answer -> D.dist (checkpoint e))
  (p:checkpoint e -> Test.prefix) (fuel:(fin:checkpoint e -> n:nat{Q.bounded (p fin) n}))
  (kc ks:Ad.answer) (t:Bind.both{G.reads_ready e F.initial () t}) :
  Lemma (requires forall fin. G.unread (at_finished e fin) (fun _ -> p fin))
    (ensures H.wp (O.sample #Core.request #Core.response (draw kc ks)) (CT.interpret (G.impl e) F.step)
      (cut_post e p fuel) t) =
  let d = draw kc ks in let post = cut_post e p fuel in
  FStar.Classical.forall_intro (fun fin -> fresh_cut e p fuel fin t);
  D.supported_all d (fun fin -> post fin t);
  H.sample d (CT.interpret (G.impl e) F.step) post t

module DH = Atlas.KeySchedule.DH
module DHX = Atlas.KeySchedule.DHExecution
module X = Atlas.KeySchedule.X25519
module PrivateDH = Atlas.KeySchedule.ActivePairPrivateDH

let sample_after (e:G.context) (draw:Ad.answer -> Ad.answer -> D.dist (checkpoint e)) (kc ks:Ad.answer) :
  J.code (checkpoint e) = O.sample (draw kc ks)

let before_issue (e:G.context) (draw:Ad.answer -> Ad.answer -> D.dist (checkpoint e)) =
  O.Call (Core.Combine e.x e.y) (G.combined_tail e (sample_after e draw))

let cut_sound (#a:Type0) (prog:J.code a) (step:E.handler Core.request Core.response Bind.both)
  (t:Bind.both) (post:a -> Bind.both -> prop) (target:E.result (a & Bind.both) -> prop) :
  Lemma (requires H.wp prog step post t /\ (forall z. H.outcome post z ==> target z))
    (ensures D.supported (E.run prog step t) target) =
  H.sound prog step post t;
  D.supported_mono (E.run prog step t) (H.outcome post) target

let after_combine_cut (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript)
  (f:X.functions{X.realizes f}) (client server:PrivateDH.seed)
  (hello:bytes{N.compatible parse (DH.encode (f.public client)) (DH.encode (f.public server)) hello hello})
  (e:G.context{e == G.hello_context pr limit parse (DH.completion f) (DH.encode (f.public client)) (DH.encode (f.public server)) hello})
  (draw:Ad.answer -> Ad.answer -> D.dist (checkpoint e)) (p:checkpoint e -> Test.prefix)
  (fuel:(fin:checkpoint e -> n:nat{Q.bounded (p fin) n})) :
  Lemma (requires forall fin. G.unread (at_finished e fin) (fun _ -> p fin))
    (ensures (let u = TLS.Mapping.initial,DHX.written f server (DHX.written f client TLS.Components.initial) in
      D.supported (E.run (before_issue e draw) (CT.interpret (G.impl e) F.step) (u,F.initial))
        (Test.at_cut (G.impl e) (issued e p) (pair_at e) (budget_at e fuel)))) =
  [@@FStar.Attributes.inline_let_vc] let k = sample_after e draw in
  [@@FStar.Attributes.inline_let_vc] let post = cut_post e p fuel in
  [@@FStar.Attributes.inline_let_vc] let step = CT.interpret (G.impl e) F.step in
  let u = TLS.Mapping.initial,DHX.written f server (DHX.written f client TLS.Components.initial) in
  Slot.coherent_initial ();
  let use (kc ks:Ad.answer) (t:Bind.both) : Lemma (G.reads_ready e F.initial () t ==> H.wp (k kc ks) step post t) =
    if G.reads_ready e F.initial () t then sampled_cut e draw p fuel kc ks t in
  FStar.Classical.forall_intro_3 use;
  G.combined_wp pr limit parse f client server e F.initial k post;
  [@@FStar.Attributes.inline_let_vc] let prog = before_issue e draw in
  let target = Test.at_cut (G.impl e) (issued e p) (pair_at e) (budget_at e fuel) in
  let one (z:Test.split_result (checkpoint e)) : Lemma (H.outcome post z ==> target z) =
    match z with | E.Win | E.Normal (_,(_,_)) -> () in
  FStar.Classical.forall_intro one;
  cut_sound prog step (u,F.initial) post target

// Another session may write both application tables without occupying
// either protected address. Its own writes need not be first issuances.
private let fresh_other (#a:Type0) (c:Pair.client) (s:Pair.server)
  (h:TLS.Handles.output_handle{First.other c s h}) (tail:J.output a) (post:a -> F.state -> prop)
  (db:F.state{Guard.vacant c s db}) :
  Lemma (requires forall t. Guard.vacant c s t ==> H.wp tail F.step post t)
    (ensures H.wp (J.fresh h tail) F.step post db) =
  [@@FStar.Attributes.inline_let_vc] let d = F.step (F.Fresh h) db in
  [@@FStar.Attributes.inline_let_vc] let before = H.outcome #unit (fun _ t -> Guard.vacant c s t) in
  [@@FStar.Attributes.inline_let_vc] let after = H.outcome #unit (fun _ t -> H.wp tail F.step post t) in
  First.step c s (F.Fresh h) db;
  let one (z:E.result (unit & F.state)) : Lemma (before z ==> after z) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one; D.supported_mono d before after;
  assert (H.wp (J.fresh h tail) F.step post db == D.supported (F.step (F.Fresh h) db)
    (H.outcome #unit (fun _ t -> H.wp tail F.step post t))) by (FStar.Tactics.trefl ())

let protected (e:G.context) (_:unit) (t:Bind.both) =
  M.master e.r (fst t) /\ Guard.vacant (G.c e) (G.s e) (snd t)

private let kept_return (e:G.context) (t:Sim.state{M.master e.r t}) (v:F.state{Guard.vacant (G.c e) (G.s e) v}) :
  Lemma (H.wp (O.Ret (E.Normal ((),t)) <: J.output (Bind.result unit)) F.step (Sup.nested (protected e)) v) = ()

let interleaved_pair (e other:G.context) (u:Sim.state{M.master other.r u /\ M.master e.r u})
  (db:F.state{Guard.vacant (G.c e) (G.s e) db}) :
  Lemma (requires First.other (G.c e) (G.s e) (G.c other) /\ First.other (G.c e) (G.s e) (G.s other))
    (ensures H.wp (G.app other (fun _ -> O.Ret ()) ()) (CT.interpret (G.impl other) F.step) (protected e) (u,db)) =
  let c = G.c e in let s = G.s e in let m,st = u in let h = P.address other.r.master in
  let Some row = (st.stores AS).keys h in
  let done_ (_:unit) : J.code unit = O.Ret () in
  [@@FStar.Attributes.inline_let_vc] let prog = G.app other done_ () in
  [@@FStar.Attributes.inline_let_vc] let code = CT.reduce prog (G.impl other) u in
  [@@FStar.Attributes.inline_let_vc] let post = Sup.nested (protected e) in
  M.master_mapping other.r u;
  J.application other.pr other.dh other.parse other.limit other.x other.y other.hello other.fin other.r h m st row.value done_;
  let l = J.address CAT other.fin h h in let r = J.address SAT other.fin h h in
  let cl = G.c other in let sr = G.s other in
  (match T.evaluated other.pr other.limit SHA256 other.fin l.label row.value st with
   | None -> assert (code == O.Fail); assert (H.wp code F.step post db)
   | Some sc -> match T.evaluated other.pr other.limit SHA256 other.fin r.label row.value sc with
     | None -> assert (code == J.fresh cl O.Fail); fresh_other c s cl O.Fail post db; assert (H.wp code F.step post db)
     | Some sh ->
       T.evaluated_frame other.pr other.limit SHA256 other.fin l.label row.value st sc;
       T.evaluated_frame other.pr other.limit SHA256 other.fin r.label row.value sc sh;
       TLS.Mapping.lookup_frame m l.src l.dst (P.address e.r.master);
       TLS.Mapping.lookup_frame (TLS.Mapping.put m l.src l.dst) r.src r.dst (P.address e.r.master);
       let t:Sim.state = TLS.Mapping.put (TLS.Mapping.put m l.src l.dst) r.src r.dst,sh in
       assert (M.master e.r t);
       let tail:J.output (E.result (unit & Sim.state)) = O.Ret (E.Normal ((),t)) in
       assert (code == J.fresh cl (J.fresh sr tail));
       let ready (v:F.state) : Lemma (Guard.vacant c s v ==> H.wp tail F.step post v) =
         if Guard.vacant c s v then kept_return e t v in
       FStar.Classical.forall_intro ready;
       let second (v:F.state) : Lemma (Guard.vacant c s v ==> H.wp (J.fresh sr tail) F.step post v) =
         if Guard.vacant c s v then fresh_other c s sr tail post v in
       FStar.Classical.forall_intro second; fresh_other c s cl (J.fresh sr tail) post db;
       assert (H.wp code F.step post db));
  Sup.interpreted prog (G.impl other) F.step (protected e) u db

module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module Cut = Atlas.KeySchedule.ActiveCut
let earlier_issuance (#a:Type0) (e other:G.context) (prior later:list (Cut.tick a))
  (h:Cut.tick a{Some? (Tick.report (G.c other,G.s other) h) /\
    None? (Tick.first (G.c e,G.s e) (L.append later (h::prior)))})
  (u:Sim.state{M.master other.r u /\ M.master e.r u}) (db:F.state{Guard.vacant (G.c e) (G.s e) db}) :
  Lemma (H.wp (G.app other (fun _ -> O.Ret ()) ()) (CT.interpret (G.impl other) F.step) (protected e) (u,db)) =
  let pair = G.c e,G.s e in let previous = G.c other,G.s other in
  (match Tick.first pair (h::prior) with | Some _ -> Tick.stable pair (h::prior) later | None -> ());
  (match Tick.first pair prior with | None | Some _ -> ());
  assert (None? (Tick.report pair h));
  assert (previous <> pair);
  Ordered.paired_layout e.x e.y e.hello e.fin e.r;
  Ordered.paired_layout other.x other.y other.hello other.fin other.r;
  assert (G.c other == G.c e <==> G.s other == G.s e);
  interleaved_pair e other u db

