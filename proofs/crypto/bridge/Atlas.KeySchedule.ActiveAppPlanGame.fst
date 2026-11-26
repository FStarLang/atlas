module Atlas.KeySchedule.ActiveAppPlanGame

open FStar.Real
open TLS.Types
module N = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module M = Atlas.KeySchedule.ActiveAppMasterPrefix
module Pre = Atlas.KeySchedule.ActiveAppIssuancePrefix
module Split = Atlas.KeySchedule.ActivePairSimulatorPrefix
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module G = Atlas.KeySchedule.ActiveAppGuardedTest
module A = Atlas.KeySchedule.ActiveAppFreshPair
module T = Atlas.KeySchedule.ActiveAppSuffixLoss
module Frame = Atlas.KeySchedule.ActiveAppSimulatorFrame
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module QC = Atlas.KeySchedule.ActiveAppQueryCost
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Iss = Atlas.KeySchedule.ActivePairSimulatorIssuance
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module Ho = SSProve.Hoare
module CT = SSProve.Context
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module H = TLS.Handles
module K = TLS.Store
module W = SSProve.Word
module Support = Atlas.KeySchedule.StoppedSupport

noeq type context = {
  pr:TLS.Crypto.primitives; dh:TLS.Core.dh; limit:nat; parse:TLS.Check.transcript;
  x:nat; y:nat; hello:bytes; fin:bytes; r:r:N.nodes{N.layout x y hello fin r /\ N.compatible parse x y hello fin}
}
unfold let impl (e:context) = F.implementation (Sim.simulate e.pr e.dh 0 e.limit e.parse)
unfold let c (e:context) : A.client = Plan.address e.r.client_application
unfold let s (e:context) : A.server = Plan.address e.r.server_application
unfold let app (#a:Type0) (e:context) (k:unit -> Iss.code a) (_:unit) =
  O.bind (Plan.program [e.r.client_application;e.r.server_application]) k
let hs (#a:Type0) (e:context) (k:unit -> Iss.code a) (_:unit) =
  O.bind (Plan.program (Split.last e.r)) (app e k)

unfold let unread (#a:Type0) (e:context) (k:unit -> Iss.code a) =
  forall ck sk. Frame.unread (P.keys (c e) (s e) ck sk) (k ())

unfold let cost (db:F.state) (fuel:nat) = G.cost db (QC.output_budget fuel)
let nonnegative (db:F.state) (fuel:nat) : Lemma (0.0R <=. cost db fuel) =
  W.point_mass_bounds 256; assert (0.0R <=. of_int (Ref.size db + QC.output_budget fuel))

private let ran (#a:Type0) (f:Bind.test a) : Lemma (forall ks. T.random f E.Win ks == 0.0R) =
  let d = Atlas.KeySchedule.Entropy.sample 32 in
  let one ck : Lemma (A.outer (f E.Win) ck == 0.0R) =
    D.expect_ext d (A.right (f E.Win) ck) (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant d 0.0R in
  FStar.Classical.forall_intro one; D.expect_ext d (A.outer (f E.Win)) (fun _ -> 0.0R);
  Atlas.KeySchedule.EntropyFactor.constant d 0.0R

unfold let test_gap (#a:Type0) (e:context) (f:Bind.test a) (prog:Iss.code a) (u:Sim.state) (db:F.state) (loss:real) =
  Bind.gap (T.game (c e) (s e) f (CT.reduce prog (impl e) u) db)
    (T.game (c e) (s e) (T.random f) (CT.reduce prog (impl e) u) db) loss

let application (#a:Type0) (e:context) (f:Bind.test a) (k:unit -> Iss.code a) (fuel:nat{Q.bounded (k ()) fuel})
  (u:Sim.state{M.master e.r u}) (db:F.state{G.vacant (c e) (s e) db}) :
  Lemma (requires unread e k) (ensures test_gap e f (app e k ()) u db (cost db fuel)) =
  let h = Plan.address e.r.master in
  assert (H.name_of h == AS);
  match ((snd u).stores AS).keys h with
  | None -> ()
  | Some row ->
    assert (row.honest);
    M.master_mapping e.r u;
    G.application e.pr e.dh e.parse e.limit e.x e.y e.hello e.fin e.r (Plan.address e.r.master)
      (fst u) (snd u) row.value (c e) (s e) db k fuel f;
    assert ((fst u,snd u) == u)

let retained (e:context) (db:F.state) (v:Bind.result unit) (st:F.state) =
  M.result e.r v st /\ Pre.keep db v st

let handshake_support (e:context) (u:Sim.state{M.both e.r () u}) (db:F.state{Atlas.KeySchedule.ActiveOutputSlots.coherent db}) :
  Lemma (D.supported (E.run (CT.reduce (Plan.program (Split.last e.r)) (impl e) u) F.step db)
    (Ho.outcome (retained e db))) =
  let h = Plan.address e.r.handshake in
  [@@FStar.Attributes.inline_let_vc] let p = Plan.program (Split.last e.r) in
  [@@FStar.Attributes.inline_let_vc] let code = CT.reduce p (impl e) u in
  [@@FStar.Attributes.inline_let_vc] let d = E.run code F.step db in
  M.handshake_mapping e.r u;
  eliminate exists key. ((snd u).stores HS).keys h == Some {K.value=key;honest=true} with
    (M.handshake_outputs e.pr e.dh e.parse e.limit e.x e.y e.hello e.fin e.r (Plan.address e.r.handshake) (fst u) (snd u) key db);
  Pre.prepend e.r.server_handshake []; Pre.prepend e.r.client_handshake [e.r.server_handshake];
  Pre.prefix e.pr e.dh 0 e.limit e.parse p u db;
  [@@FStar.Attributes.inline_let_vc] let ok = retained e db in
  D.supported_conj d (Ho.outcome (M.result e.r)) (Ho.outcome (Pre.keep db));
  let each (z:Bind.nested unit) : Lemma (Ho.outcome (M.result e.r) z /\ Ho.outcome (Pre.keep db) z ==> Ho.outcome ok z) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each;
  D.supported_mono d (fun z -> Ho.outcome (M.result e.r) z /\ Ho.outcome (Pre.keep db) z) (Ho.outcome ok)

let handshake (#a:Type0) (e:context) (f:Bind.test a) (k:unit -> Iss.code a) (fuel:nat{Q.bounded (k ()) fuel})
  (u:Sim.state{M.both e.r () u}) (db:F.state{G.vacant (c e) (s e) db}) :
  Lemma (requires unread e k) (ensures test_gap e f (hs e k ()) u db (cost db fuel)) =
  [@@FStar.Attributes.inline_let_vc] let p = Plan.program (Split.last e.r) in
  [@@FStar.Attributes.inline_let_vc] let ok = retained e db in
  handshake_support e u db;
  ran f;
  let one (v:unit) (t:Sim.state) (b:F.state{ok (E.Normal (v,t)) b}) :
    Lemma (Bind.gap (Bind.game (c e) (s e) f (app e k v) (impl e) t b)
      (Bind.game (c e) (s e) (T.random f) (app e k v) (impl e) t b) (cost db fuel)) =
    assert (G.vacant (c e) (s e) b /\ Ref.size b == Ref.size db);
    application e f k fuel t b in
  nonnegative db fuel;
  Bind.lift (c e) (s e) f (T.random f) p (app e k) (impl e) u db (cost db fuel) ok one

unfold let start (e:context) (st:TLS.Components.state) : Sim.state =
  let h = H.dh_handle e.x e.y in Map.put Map.initial h h,st

private let ready (e:context) (db:F.state) (v:Bind.result unit) (b:F.state) =
  Ho.outcome (M.both e.r) v /\ b == db

private unfold let private_code (e:context) (st:TLS.Components.state) : Iss.output (Bind.result unit) =
  CT.reduce (Plan.program (Split.first e.r)) (impl e) (start e st)

private let initial_support (e:context) (shared:W.word 256)
  (st:TLS.Components.state{N.initial st e.x e.y shared}) (db:F.state) :
  Lemma (D.supported (E.run (private_code e st) F.step db) (Ho.outcome (ready e db))) =
  let p = Plan.program (Split.first e.r) in let u = start e st in
  let d = E.run p (Cmd.local e.pr e.dh 0 e.limit) u in
  M.private_prefix e.pr e.dh e.limit e.parse e.x e.y shared e.hello e.fin e.r st;
  assert (CT.reduce p (impl e) u == O.sample d);
  D.supported_mono d (Ho.outcome (M.both e.r)) (fun z -> ready e db z db);
  Ho.sample d F.step (ready e db) db;
  assert (private_code e st == O.sample d);
  Ho.sound (private_code e st) F.step (ready e db) db

let roots_ready (e:context) (db:F.state) (_:unit) (t:Bind.both) =
  M.both e.r () (fst t) /\ snd t == db

let roots_wp (e:context) (shared:W.word 256) (st:TLS.Components.state{N.initial st e.x e.y shared}) (db:F.state) :
  Lemma (Ho.wp (Plan.program (Split.first e.r)) (CT.interpret (impl e) F.step)
    (roots_ready e db) (start e st,db)) =
  introduce forall v u. ready e db v u ==> Support.nested (roots_ready e db) v u with
    (match v with | E.Win | E.Normal _ -> ());
  Support.lift #TLS.Core.request #F.request #unit #Sim.state #F.state #TLS.Core.response #F.response
    (Plan.program (Split.first e.r)) (impl e) F.step (ready e db) (roots_ready e db) (start e st) db
    (_ by (FStar.Tactics.apply_lemma (quote (initial_support e shared st db))))

let reads_ready (e:context) (db:F.state) (_:unit) (t:Bind.both) =
  M.master e.r (fst t) /\ Pre.kept db (snd t)

let reads_wp (e:context) (u:Sim.state{M.both e.r () u}) (db:F.state{Atlas.KeySchedule.ActiveOutputSlots.coherent db}) :
  Lemma (Ho.wp (Plan.program (Split.last e.r)) (CT.interpret (impl e) F.step) (reads_ready e db) (u,db)) =
  introduce forall v b. retained e db v b ==> Support.nested (reads_ready e db) v b with
    (match v with | E.Win | E.Normal _ -> ());
  Support.lift #TLS.Core.request #F.request #unit #Sim.state #F.state #TLS.Core.response #F.response
    (Plan.program (Split.last e.r)) (impl e) F.step (retained e db) (reads_ready e db) u db
    (_ by (FStar.Tactics.apply_lemma (quote (handshake_support e u db))))

private let cons (#a:Type0) (op:Plan.legal_operation) (next:Iss.code a) : Iss.code a =
  match op with
  | Plan.ExtractNode n l r -> O.Call (TLS.Core.Extract n l r) (fun _ -> next)
  | Plan.ExpandNode n h args -> O.Call (TLS.Core.Expand n h false args) (fun _ -> next)

private let cons_bind (#a:Type0) (op:Plan.legal_operation) (ops:list Plan.legal_operation) (k:unit -> Iss.code a) :
  Lemma (O.bind (Plan.program (op::ops)) k == cons op (O.bind (Plan.program ops) k)) =
  match op with
  | Plan.ExtractNode n l r ->
    assert (O.bind (Plan.program (Plan.ExtractNode n l r::ops)) k ==
      cons (Plan.ExtractNode n l r) (O.bind (Plan.program ops) k)) by (FStar.Tactics.trefl ())
  | Plan.ExpandNode n h args ->
    assert (O.bind (Plan.program (Plan.ExpandNode n h args::ops)) k ==
      cons (Plan.ExpandNode n h args) (O.bind (Plan.program ops) k)) by (FStar.Tactics.trefl ())

private let after (#a:Type0) (ops:list Plan.legal_operation) (k:unit -> Iss.code a) (_:unit) =
  O.bind (Plan.program ops) k

private let constant (#a:Type0) (p:Iss.code a) (_:unit) = p

private let rec append (#a:Type0) (left right:list Plan.legal_operation) (k:unit -> Iss.code a) :
  Lemma (O.bind (Plan.program (FStar.List.Tot.append left right)) k ==
    O.bind (Plan.program left) (after right k)) (decreases left) =
  match left with | [] -> ()
  | op::rest -> append rest right k; cons_bind op (FStar.List.Tot.append rest right) k;
    cons_bind op rest (after right k);
    assert (FStar.List.Tot.append (op::rest) right == op::FStar.List.Tot.append rest right) by (FStar.Tactics.trefl ())

module Ad = Atlas.KeySchedule.Adaptive
module Core = TLS.Core

private let read_wp (#a:Type0) (e:context) (h:H.output_handle) (k:Ad.answer -> Iss.code a)
  (post:a -> Bind.both -> prop) (t:Bind.both) :
  Lemma (requires forall v. Ho.wp (k v) (CT.interpret (impl e) F.step) post t)
    (ensures Ho.wp (O.Call (Core.GetOutput h) k) (CT.interpret (impl e) F.step) post t) =
  let local,db = t in let req = Core.GetOutput h in let step = CT.interpret (impl e) F.step in
  assert (E.run (CT.forward (F.Read h) local) F.step db ==
    E.bind (F.step (F.Read h) db) (fun vs -> D.Return (E.Normal (E.Normal (fst vs,local),snd vs)))) by (FStar.Tactics.trefl ());
  (match (db (H.name_of h)).keys h with
   | None -> assert (step req t == D.Abort)
   | Some row ->
     let v:Ad.answer = {K.algorithm=H.algorithm h;value=row.value},row.honest in
     assert (step req t == D.Return (E.Normal (v,t)));
     eliminate forall v. Ho.wp (k v) (CT.interpret (impl e) F.step) post t with v);
  Ho.wp_call req k step post t

let outputs (#a:Type0) (c s:H.output_handle) (k:Ad.answer -> Ad.answer -> Iss.code a) : Iss.code a =
  O.Call (Core.GetOutput c) (fun kc -> O.Call (Core.GetOutput s) (k kc))

private let outputs_wp (#a:Type0) (e:context) (c s:H.output_handle) (k:Ad.answer -> Ad.answer -> Iss.code a)
  (post:a -> Bind.both -> prop) (t:Bind.both) :
  Lemma (requires forall kc ks. Ho.wp (k kc ks) (CT.interpret (impl e) F.step) post t)
    (ensures Ho.wp (outputs c s k) (CT.interpret (impl e) F.step) post t) =
  let second (kc:Ad.answer) : Lemma (Ho.wp (O.Call (Core.GetOutput s) (k kc)) (CT.interpret (impl e) F.step) post t) =
    read_wp e s (k kc) post t in
  FStar.Classical.forall_intro second;
  read_wp e c (fun kc -> O.Call (Core.GetOutput s) (k kc)) post t

let with_reads (#a:Type0) (r:N.nodes) (k:Ad.answer -> Ad.answer -> Iss.code a) (_:unit) =
  outputs (Plan.address r.client_handshake) (Plan.address r.server_handshake) k

let handshake_reads (#a:Type0) (e:context) (shared:W.word 256) (st:TLS.Components.state{N.initial st e.x e.y shared})
  (db:F.state{Atlas.KeySchedule.ActiveOutputSlots.coherent db}) (k:Ad.answer -> Ad.answer -> Iss.code a)
  (post:a -> Bind.both -> prop) :
  Lemma (requires forall kc ks t. reads_ready e db () t ==> Ho.wp (k kc ks) (CT.interpret (impl e) F.step) post t)
    (ensures Ho.wp (O.bind (Plan.program (Ad.handshake_commands e.r))
      (with_reads e.r k))
      (CT.interpret (impl e) F.step) post (start e st,db)) =
  [@@FStar.Attributes.inline_let_vc] let step = CT.interpret (impl e) F.step in
  [@@FStar.Attributes.inline_let_vc] let read = with_reads e.r k in
  let use (_:unit) (t:Bind.both{reads_ready e db () t}) : Lemma (Ho.wp (read ()) step post t) =
    outputs_wp e (Plan.address e.r.client_handshake) (Plan.address e.r.server_handshake) k post t in
  let last = Split.last e.r in
  let finish (_:unit) (t:Bind.both{roots_ready e db () t}) :
    Lemma (Ho.wp (after last read ()) step post t) =
    let u,b = t in reads_wp e u b;
    Ho.bind_rule (Plan.program last) read step (reads_ready e db) post use t in
  roots_wp e shared st db;
  Ho.bind_rule (Plan.program (Split.first e.r)) (after last read) step (roots_ready e db) post finish (start e st,db);
  Split.split e.r; append (Split.first e.r) last read;
  assert (O.bind (Plan.program (Ad.handshake_commands e.r)) read ==
    O.bind (Plan.program (Split.first e.r)) (after last read))

module DH = Atlas.KeySchedule.DH
module DHX = Atlas.KeySchedule.DHExecution
module PrivateDH = Atlas.KeySchedule.ActivePairPrivateDH
module X = Atlas.KeySchedule.X25519

let hello_context (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript) (dh:Core.dh)
  (x y:nat) (hello:bytes{N.compatible parse x y hello hello}) : context =
  {pr;dh;limit;parse;x;y;hello;fin=hello;r=N.make_nodes x y hello hello}

let combined_tail (#a:Type0) (e:context) (k:Ad.answer -> Ad.answer -> Iss.code a) (_:H.handle) : Iss.code a =
  O.bind (Plan.program (Ad.handshake_commands e.r)) (with_reads e.r k)

private let combine_call (#a:Type0) (e:context) (u next:Sim.state) (db:F.state)
  (k:H.handle -> Iss.code a) (post:a -> Bind.both -> prop) :
  Lemma (requires (let h = H.dh_handle e.x e.y in
    impl e (Core.Combine e.x e.y) u == O.Ret (E.Normal (h,next)) /\
    Ho.wp (k h) (CT.interpret (impl e) F.step) post (next,db)))
    (ensures Ho.wp (O.Call (Core.Combine e.x e.y) k) (CT.interpret (impl e) F.step) post (u,db)) =
  let op = Core.Combine e.x e.y in let h = H.dh_handle e.x e.y in
  let step = CT.interpret (impl e) F.step in
  assert (E.run (impl e op u) F.step db == D.Return (E.Normal (E.Normal (h,next),db)));
  assert (step op (u,db) == D.Return (E.Normal (h,(next,db))));
  Ho.wp_call op k step post (u,db)

let combined_wp (#a:Type0) (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript)
  (f:X.functions{X.realizes f}) (client server:PrivateDH.seed)
  (e:context{e.pr == pr /\ e.limit == limit /\ e.parse == parse /\ e.dh == DH.completion f /\
    e.x == DH.encode (f.public client) /\ e.y == DH.encode (f.public server)})
  (db:F.state{Atlas.KeySchedule.ActiveOutputSlots.coherent db}) (k:Ad.answer -> Ad.answer -> Iss.code a)
  (post:a -> Bind.both -> prop) :
  Lemma (requires (forall kc ks t. reads_ready e db () t ==> Ho.wp (k kc ks) (CT.interpret (impl e) F.step) post t))
    (ensures (Ho.wp (O.Call (Core.Combine e.x e.y) (combined_tail e k)) (CT.interpret (impl e) F.step)
        post ((Map.initial,DHX.written f server (DHX.written f client TLS.Components.initial)),db))) =
  [@@FStar.Attributes.inline_let_vc] let x = DH.encode (f.public client) in
  [@@FStar.Attributes.inline_let_vc] let y = DH.encode (f.public server) in
  let u = Map.initial,DHX.written f server (DHX.written f client TLS.Components.initial) in
  let next = start e (DHX.combined f client server) in
  let op = Core.Combine x y in let h = H.dh_handle x y in
  PrivateDH.checked pr 0 limit parse f client server;
  assert (impl e op u == O.Ret (E.Normal (h,next)));
  introduce forall kc ks t. reads_ready e db () t ==> Ho.wp (k kc ks) (CT.interpret (impl e) F.step) post t with
    (eliminate forall kc ks t. reads_ready e db () t ==> Ho.wp (k kc ks) (CT.interpret (impl e) F.step) post t with kc ks t);
  handshake_reads e (DH.shared f (DH.encode client) y) (DHX.combined f client server) db k post;
  combine_call e u next db (combined_tail e k) post

let schedule (#a:Type0) (e:context) (f:Bind.test a) (k:unit -> Iss.code a) (fuel:nat{Q.bounded (k ()) fuel})
  (shared:W.word 256) (st:TLS.Components.state{N.initial st e.x e.y shared})
  (db:F.state{G.vacant (c e) (s e) db}) :
  Lemma (requires unread e k)
    (ensures test_gap e f (O.bind (Plan.program (N.commands e.r)) k) (start e st) db (cost db fuel)) =
  let r = e.r in let p = Plan.program (Split.first r) in
  initial_support e shared st db; ran f; nonnegative db fuel;
  let one (v:unit) (t:Sim.state) (b:F.state{ready e db (E.Normal (v,t)) b}) :
    Lemma (Bind.gap (Bind.game (c e) (s e) f (hs e k v) (impl e) t b)
      (Bind.game (c e) (s e) (T.random f) (hs e k v) (impl e) t b) (cost db fuel)) =
    handshake e f k fuel t b in
  Bind.lift (c e) (s e) f (T.random f) p (hs e k) (impl e) (start e st) db (cost db fuel) (ready e db) one;
  let pair = [r.client_application;r.server_application] in
  let tail = FStar.List.Tot.append (Split.last r) pair in
  append (Split.last r) pair k; append (Split.first r) tail k;
  assert (after [e.r.client_application;e.r.server_application] k == app e k) by (FStar.Tactics.trefl ());
  assert (after tail k == constant (O.bind (Plan.program tail) k)) by (FStar.Tactics.trefl ());
  assert (hs e k == constant (O.bind (Plan.program (Split.last e.r)) (app e k))) by (FStar.Tactics.trefl ());
  assert (O.bind (Plan.program tail) k == O.bind (Plan.program (Split.last r)) (app e k));
  assert (after tail k == hs e k);
  assert (N.commands r == FStar.List.Tot.append (Split.first r)
    (FStar.List.Tot.append (Split.last r) [r.client_application;r.server_application])) by (FStar.Tactics.trefl ());
  assert (O.bind (Plan.program (N.commands r)) k == O.bind p (hs e k))
