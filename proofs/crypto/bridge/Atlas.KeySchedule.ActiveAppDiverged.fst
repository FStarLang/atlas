module Atlas.KeySchedule.ActiveAppDiverged

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Store = Atlas.KeySchedule.ActiveAppReportStore
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module D = SSProve.Distribution
module E = SSProve.Stopped
module Core = TLS.Core
module DB = TLS.Components
module Factor = Atlas.KeySchedule.EntropyFactor

let pairs (#a #b:Type0) (r:D.dist b) (x:a) = D.map (fun y -> x,y) r
let cross (#a #b:Type0) (l:D.dist a) (r:D.dist b) = D.bind l (pairs r)

let left (#a #b:Type0) (l:D.dist a) (r:D.dist b{D.mass r == 1.0R}) (f:a -> Tot real) :
  Lemma (D.expect (cross l r) (fun z -> f (fst z)) == D.expect l f) =
  let obs (z:a & b) = f (fst z) in
  let each (x:a) : Lemma (D.expect (pairs r x) obs == f x) =
    D.expect_map_as r (fun y -> x,y) obs (fun _ -> f x); Factor.constant r (f x) in
  FStar.Classical.forall_intro each; D.expect_bind l (pairs r) obs;
  D.expect_ext l (fun x -> D.expect (pairs r x) obs) f

let right (#a #b:Type0) (l:D.dist a) (r:D.dist b) (g:b -> Tot real) :
  Lemma (D.expect (cross l r) (fun z -> g (snd z)) == D.mass l *. D.expect r g) =
  let obs (z:a & b) = g (snd z) in
  let each (x:a) : Lemma (D.expect (pairs r x) obs == D.expect r g) =
    D.expect_map_as r (fun y -> x,y) obs g in
  FStar.Classical.forall_intro each; D.expect_bind l (pairs r) obs;
  D.expect_ext l (fun x -> D.expect (pairs r x) obs) (fun _ -> D.expect r g);
  Factor.constant l (D.expect r g)

let independent (#a #b:Type0) (l:D.dist a{D.mass l == 1.0R}) (r:D.dist b{D.mass r == 1.0R}) :
  Lemma (let z = cross l r in D.equivalent #a (D.map fst z) l /\ D.equivalent #b (D.map snd z) r) =
  let z = cross l r in
  let first (f:a -> Tot real) : Lemma (D.expect (D.map fst z) f == D.expect l f) =
    D.expect_map z fst f; left l r f in
  let second (g:b -> Tot real) : Lemma (D.expect (D.map snd z) g == D.expect r g) =
    D.expect_map z snd g; right l r g in
  FStar.Classical.forall_intro first; FStar.Classical.forall_intro second

let full_product (#a #b:Type0) (l:N.law a) (r:N.law b) : Lemma (D.mass #(a & b) (cross l r) == 1.0R) =
  left l r (fun _ -> 1.0R)

let end_at (v:J.view) (db:DB.state) (i:N.sid) : Test.real_end = E.Normal (J.select (fst v) (snd v) i,db)
private let map_full (#a #b:Type0) (f:a -> Tot b) (d:N.law a) : N.law b =
  D.expect_map_as #a #b d f (fun _ -> 1.0R) (fun _ -> 1.0R); D.map f d
let actual (a:N.adversary) (z:E.result (J.view & DB.state)) : N.law Test.real_end =
  match z with | E.Win -> D.Return E.Win | E.Normal (v,db) -> map_full (end_at v db) (a.nominate (fst v))

private let nominal (a:N.adversary) (step:E.handler Core.request Core.response DB.state) (v:J.view) (db:DB.state)
  (test:Test.real_end -> Tot real) :
  Lemma (D.expect (E.run (J.finish a v) step db) test ==
    D.expect (a.nominate (fst v)) (fun i -> test (E.Normal (J.select (fst v) (snd v) i,db)))) =
  [@@FStar.Attributes.inline_let_vc] let name = J.select (fst v) (snd v) in
  assert (J.finish a v == SSProve.Oracle.sample #Core.request #Core.response (D.map name (a.nominate (fst v)))) by (FStar.Tactics.trefl ());
  E.run_sample (D.map name (a.nominate (fst v))) step db test;
  D.expect_map_as (a.nominate (fst v)) name (fun x -> test (E.Normal (x,db))) (fun i -> test (E.Normal (name i,db)))

// After a charged divergence each nomination must see its own history.
// The product is only a proof witness; it is not a new adversary action.
let separate (#s:Type0) (a:N.adversary) (z:J.boundary s) =
  cross (Store.named a (fst z)) (actual a (snd z))

private let full (#a:Type0) (d:N.law a) : Lemma (D.mass d == 1.0R) = ()

private let terminal_mass (#s:Type0) (a:N.adversary) (st:T.state s) :
  Lemma (D.mass #(Store.terminal s) (Store.named a st) == 1.0R) =
  full (a.nominate st.world.public_log);
  D.expect_map_as #N.sid #(Store.terminal s) (a.nominate st.world.public_log) (fun i -> st,i) (fun _ -> 1.0R) (fun _ -> 1.0R);
  assert (Store.named #s a st == D.map #N.sid #(Store.terminal s) (fun i -> st,i) (a.nominate st.world.public_log)) by (FStar.Tactics.trefl ())

private let native_mass (#s:Type0) (a:N.adversary) (st:T.state s) :
  Lemma (D.mass (Store.named a st) == 1.0R) =
  full (a.nominate st.world.public_log);
  D.expect_map_as (a.nominate st.world.public_log) (fun i -> st,i) (fun _ -> 1.0R) (fun _ -> 1.0R);
  assert (Store.named a st == D.map (fun i -> st,i) (a.nominate st.world.public_log)) by (FStar.Tactics.trefl ())

private let score (a:N.adversary) (step:E.handler Core.request Core.response DB.state)
  (g:Test.real_end -> Tot real) (out:E.result (J.view & DB.state)) :
  Lemma (Bind.scored (J.finish a) step g out == D.expect (actual a out) g) =
  match out with | E.Win -> () | E.Normal (v,db) ->
    assert (Bind.scored (J.finish a) step g (E.Normal (v,db)) ==
      D.expect (E.run (J.finish a v) step db) g) by (FStar.Tactics.trefl ());
    nominal a step v db g;
    assert (actual a (E.Normal (v,db)) == D.map (end_at v db) (a.nominate (fst v))) by (FStar.Tactics.trefl ());
    D.expect_map_as (a.nominate (fst v)) (end_at v db) g (fun i -> g (E.Normal (J.select (fst v) (snd v) i,db)))

let marginals (#s:Type0) (a:N.adversary) (step:E.handler Core.request Core.response DB.state) (z:J.boundary s)
  (f:Store.terminal s -> Tot real) (g:Test.real_end -> Tot real) :
  Lemma (let law = separate a z in
    D.expect (J.left_law law) f == D.expect (Store.named a (fst z)) f /\
    D.expect (J.right_law law) g == Bind.scored (J.finish a) step g (snd z)) =
  [@@FStar.Attributes.inline_let_vc] let l = Store.named a (fst z) in
  [@@FStar.Attributes.inline_let_vc] let r = actual a (snd z) in
  [@@FStar.Attributes.inline_let_vc] let law = cross l r in
  native_mass a (fst z); full #Test.real_end r;
  D.expect_map law fst f; left l r f; D.expect_map law snd g; right l r g;
  assert (J.left_law (separate a z) == D.map fst law /\ J.right_law (separate a z) == D.map snd law)
    by (FStar.Tactics.split (); FStar.Tactics.trefl (); FStar.Tactics.trefl ());
  score a step g (snd z)

let resume (#s:Type0) (a:N.adversary) (j:nat) (marked:bool) (z:J.boundary s) =
  if marked then separate a z else J.online_extend a j z

let bad (#s:Type0) (track:J.tracking s) (cap:nat) (j:nat) (marked:bool) (out:J.joint s) =
  marked || J.exception_at track cap j out

let cost (#s:Type0) (track:J.tracking s) (cap:nat) (a:N.adversary) (j:nat) (marked:bool) (z:J.boundary s) =
  if marked then 1.0R else D.indicator (J.excluded track cap j) (fst z) +. J.residual track cap a j z

let safe (#s:Type0) (track:J.tracking s) (cap:nat) (j:nat) (marked:bool) (o:J.joint s) =
  not (bad track cap j marked o) ==> Test.corresponds cap j (fst o) (snd o)
let indicator (#s:Type0) (track:J.tracking s) (cap:nat) (j:nat) (marked:bool) (o:J.joint s) =
  D.indicator (bad track cap j marked) o

let terminal (#s:Type0) (track:J.tracking s) (cap:nat) (a:N.adversary) (j:nat) (marked:bool)
  (z:J.boundary s{not marked ==> J.monitored track j z}) (step:E.handler Core.request Core.response DB.state)
  (f:Store.terminal s -> Tot real) (g:Test.real_end -> Tot real) :
  Lemma (let law = resume a j marked z in
    D.expect (J.left_law law) f == D.expect (Store.named a (fst z)) f /\
    D.expect (J.right_law law) g == Bind.scored (J.finish a) step g (snd z) /\
    D.supported law (safe track cap j marked) /\
    D.expect law (indicator track cap j marked) == cost track cap a j marked z) =
  [@@FStar.Attributes.inline_let_vc] let law = resume a j marked z in
  [@@FStar.Attributes.inline_let_vc] let ok = safe track cap j marked in
  [@@FStar.Attributes.inline_let_vc] let obs = indicator track cap j marked in
  if marked then (
    assert (law == separate a z);
    marginals a step z f g;
    D.supported_all law ok;
    calc (==) {
      D.expect law obs;
      == { D.expect_map_as law Test.native_end (fun _ -> 1.0R) obs }
        D.mass (D.map Test.native_end law);
      == { assert (J.left_law law == D.map Test.native_end law) by (FStar.Tactics.trefl ()) }
        D.mass (J.left_law (separate a z));
      == { marginals #s a step z (fun (_:Store.terminal s) -> 1.0R) g;
           assert (D.expect #(Store.terminal s) (J.left_law (separate a z)) (fun (_:Store.terminal s) -> 1.0R) ==
             D.expect #(Store.terminal s) (Store.named a (fst z)) (fun (_:Store.terminal s) -> 1.0R)) }
        D.mass #(Store.terminal s) (Store.named a (fst z));
      == { terminal_mass a (fst z) } 1.0R;
    })
  else (
    J.online_laws track cap a j z step g; J.leaf_cost track cap a j z;
    assert (law == J.online_extend a j z);
    D.expect_ext law obs (D.indicator (J.exception_at track cap j));
    D.supported_mono (J.online_extend a j z) (fun (o:J.joint s) -> not (J.exception_at track cap j o) ==> Test.corresponds cap j (Test.native_end o) (Test.core_end o))
      ok)

// Once divergence has occurred the two strategies can stop at different
// rounds. Run the native suffix to its own end, not for the Core path length.
module O = SSProve.Oracle
type suffix = J.view -> O.code Core.request Core.response J.view
let rest (p:suffix) (step:E.handler Core.request Core.response DB.state) (out:E.result (J.view & DB.state)) =
  match out with | E.Win -> D.Return E.Win | E.Normal (v,db) -> E.run (p v) step db

let detached (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (p:suffix)
  (step:E.handler Core.request Core.response DB.state) (z:J.boundary s) : D.dist (J.boundary s) =
  cross #(T.state s) #(E.result (J.view & DB.state))
    (T.run b k a fuel (fst z)) (rest p step (snd z))

let detached_laws (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (p:suffix)
  (step:E.handler Core.request Core.response DB.state) (z:J.boundary s) :
  Lemma (requires D.mass #(E.result (J.view & DB.state)) (rest p step (snd z)) == 1.0R)
    (ensures (let d = detached b k a fuel p step z in
      D.equivalent #(T.state s) (D.map fst d) (T.run b k a fuel (fst z)) /\
      D.equivalent #(E.result (J.view & DB.state)) (D.map snd d) (rest p step (snd z)))) =
  full #(T.state s) (T.run b k a fuel (fst z));
  assert (detached b k a fuel p step z == cross #(T.state s) #(E.result (J.view & DB.state))
    (T.run b k a fuel (fst z)) (rest p step (snd z))) by (FStar.Tactics.trefl ());
  assert (let d = detached b k a fuel p step z in
      D.equivalent #(T.state s) (D.map fst d) (T.run b k a fuel (fst z)) /\
      D.equivalent #(E.result (J.view & DB.state)) (D.map snd d) (rest p step (snd z)))
    by (FStar.Tactics.apply_lemma (quote (independent #(T.state s) #(E.result (J.view & DB.state))
      (T.run b k a fuel (fst z)) (rest p step (snd z)))))

let stopped_suffix (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (p:suffix)
  (step:E.handler Core.request Core.response DB.state) (st:T.state s) :
  Lemma (let d = detached b k a fuel p step (st,E.Win) in
    D.equivalent #(T.state s) (D.map fst d) (T.run b k a fuel st) /\
    D.equivalent #(E.result (J.view & DB.state)) (D.map snd d) (D.Return E.Win) /\
    D.supported d (fun z -> E.Win? (snd z))) =
  [@@FStar.Attributes.inline_let_vc] let l = T.run b k a fuel st in
  [@@FStar.Attributes.inline_let_vc] let win = E.Win #(J.view & DB.state) in
  detached_laws b k a fuel p step (st,win);
  [@@FStar.Attributes.inline_let_vc] let ok (z:J.boundary s) : prop = E.Win? (snd z) in
  D.supported_all l (fun u -> D.supported (pairs (D.Return win) u) ok);
  D.supported_bind l (pairs (D.Return win)) ok
