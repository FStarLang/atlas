module Atlas.KeySchedule.ActiveAppUnread

// Structural facts about `CoreTest.unread`: the composed Core prefix never
// asks for the output of a sealed (SHA256 CAT/SAT) address. The scheduler
// inherits the property from its ticks; nomination makes no calls.

module O = SSProve.Oracle
module Q = SSProve.QueryBound
module C = TLS.Core
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module R = Atlas.KeySchedule.ActiveAppScheduler
module P = Atlas.KeySchedule.ActiveAppPrefixTest
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module N = Atlas.KeySchedule.ActiveHandshake
module Plan = Atlas.KeySchedule.Plan

type code (a:Type0) = O.code C.request C.response a

let call (#a:Type0) (q:C.request) (k:C.response q -> code a) :
  Lemma (Test.unread (O.Call q k) == (Test.allowed q /\ (forall v. Test.unread (k v)))) =
  assert (Test.unread (O.Call q k) == (Test.allowed q /\ (forall v. Test.unread (k v)))) by (FStar.Tactics.trefl ())

private let bind_call (#a #b:Type0) (q:C.request) (f:C.response q -> code a) (k:a -> code b) :
  Lemma (Test.unread (O.bind (O.Call q f) k) == (Test.allowed q /\ (forall v. Test.unread (O.bind (f v) k)))) =
  assert (Test.unread (O.bind (O.Call q f) k) == (Test.allowed q /\ (forall v. Test.unread (O.bind (f v) k))))
    by (FStar.Tactics.trefl ())

let rec bind (#a #b:Type0) (c:code a) (k:a -> code b) :
  Lemma (requires Test.unread c /\ (forall x. Test.unread (k x))) (ensures Test.unread (O.bind c k)) (decreases c) =
  match c with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> bind l k; bind r k
  | O.Call q f -> call q f;
    let each (v:C.response q) : Lemma (Test.unread (O.bind (f v) k)) = bind (f v) k in
    FStar.Classical.forall_intro each; bind_call q f k

// A program that makes no calls reads nothing.
let rec quiet (#a:Type0) (c:code a) : Lemma (requires Q.bounded c 0) (ensures Test.unread c) (decreases c) =
  match c with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> quiet l; quiet r

private let resume (rest:list Plan.legal_operation) (_:TLS.Handles.handle) : code unit = Plan.program rest

private let extract (n:TLS.Types.name{n == TLS.Types.ES \/ n == TLS.Types.HS \/ n == TLS.Types.AS}) (left right:TLS.Handles.handle)
  (rest:list Plan.legal_operation{Plan.valid (Plan.ExtractNode n left right)}) :
  Lemma (requires Test.unread (Plan.program rest)) (ensures Test.unread (Plan.program (Plan.ExtractNode n left right :: rest))) =
  assert (Plan.program (Plan.ExtractNode n left right :: rest) == O.Call (C.Extract n left right) (resume rest))
    by (FStar.Tactics.norm [delta_only [`%Plan.program; `%resume]; zeta; iota]; FStar.Tactics.trefl ());
  call (C.Extract n left right) (resume rest);
  assert (Test.allowed (C.Extract n left right))

private let expand (n:Atlas.KeySchedule.Constants.derived_name) (parent:TLS.Handles.handle) (args:TLS.Types.bytes)
  (rest:list Plan.legal_operation{Plan.valid (Plan.ExpandNode n parent args)}) :
  Lemma (requires Test.unread (Plan.program rest)) (ensures Test.unread (Plan.program (Plan.ExpandNode n parent args :: rest))) =
  assert (Plan.program (Plan.ExpandNode n parent args :: rest) == O.Call (C.Expand n parent false args) (resume rest))
    by (FStar.Tactics.norm [delta_only [`%Plan.program; `%resume]; zeta; iota]; FStar.Tactics.trefl ());
  call (C.Expand n parent false args) (resume rest);
  assert (Test.allowed (C.Expand n parent false args))

// Key-schedule plans only Extract and Expand.
let rec plan (ops:list Plan.legal_operation) : Lemma (Test.unread (Plan.program ops)) (decreases ops) =
  match ops with
  | [] -> assert (Test.unread (Plan.program [])) by (FStar.Tactics.compute (); FStar.Tactics.trivial ())
  | Plan.ExtractNode n left right :: rest -> plan rest; extract n left right rest
  | Plan.ExpandNode n parent args :: rest -> plan rest; expand n parent args rest

let sample (#a:Type0) (d:SSProve.Distribution.dist a) : Lemma (Test.unread (O.sample #C.request #C.response d)) =
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #C.request #C.response d; quiet (O.sample #C.request #C.response d)

let rec run (#v:Type0) (history:v -> N.history) (tick:R.drive v) (a:N.strategy) (fuel:nat) (pc:v) :
  Lemma (requires forall pc act. Test.unread (tick pc act)) (ensures Test.unread (R.run history tick a fuel pc))
    (decreases fuel) =
  if fuel > 0 then (
    let next = R.run history tick a (fuel-1) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires (run history tick a (fuel-1)));
    let each (choice:option N.action) : Lemma (Test.unread (R.follow tick pc next choice)) =
      match choice with | None -> () | Some act -> bind (tick pc act) next in
    FStar.Classical.forall_intro each;
    sample (a (history pc)); bind (O.sample (a (history pc))) (R.follow tick pc next);
    R.unfold_run history tick a fuel pc)

private let finish_at (#v:Type0) (a:N.adversary) (view:v -> J.view) (pc:v) = J.finish a (view pc)

let program (#s #v #z:Type0) (m:W.model s v z) (a:N.adversary) (view:v -> J.view) (fuel:nat) (u:z) :
  Lemma (requires forall pc act. Test.unread (m.tick pc act)) (ensures Test.unread (P.program m a view fuel u)) =
  run m.history m.tick m.a fuel (m.pc u);
  let fin (pc:v) : Lemma (Test.unread (J.finish a (view pc))) =
    J.zero_queries a (fst (view pc)) (snd (view pc)); quiet (J.finish a (view pc)) in
  FStar.Classical.forall_intro fin;
  bind (R.run m.history m.tick m.a fuel (m.pc u)) (finish_at a view);
  assert (P.program m a view fuel u == O.bind (R.run m.history m.tick m.a fuel (m.pc u)) (finish_at a view))
    by (FStar.Tactics.norm [delta_only [`%finish_at]]; FStar.Tactics.trefl ())
