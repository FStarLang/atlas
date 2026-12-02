module Atlas.KeySchedule.ActiveAppPrefixTest

open FStar.Real
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module R = Atlas.KeySchedule.ActiveAppScheduler
module S = Atlas.KeySchedule.ActiveAppDiverged
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Store = Atlas.KeySchedule.ActiveAppReportStore
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module C = TLS.Core
module DB = TLS.Components

let present (#v:Type0) (view:v -> J.view) (out:E.result (v & DB.state)) =
  match out with | E.Win -> E.Win | E.Normal (pc,db) -> E.Normal (view pc,db)
let boundary (#s #v:Type0) (view:v -> J.view) (w:W.marked s v) : J.boundary s =
  W.left w,present view (W.right w)
unfold type end_of_run (s:Type0) = bool & J.joint s
let tag (#s:Type0) (mark:bool) (o:J.joint s) : end_of_run s = mark,o
let native (#s:Type0) (out:end_of_run s) = Test.native_end (snd out)
let core (#s:Type0) (out:end_of_run s) = Test.core_end (snd out)
let bad (#s:Type0) (track:J.tracking s) (cap:nat) (j:nat) (out:end_of_run s) = S.bad track cap j (fst out) (snd out)
let finish (#s #v:Type0) (a:N.adversary) (j:nat) (view:v -> J.view) (w:W.marked s v) =
  D.map (tag (W.hit w)) (S.resume a j (W.hit w) (boundary view w))
let program (#s #v #z:Type0) (m:W.model s v z) (a:N.adversary) (view:v -> J.view) (fuel:nat) (u:z) =
  O.bind (R.run m.history m.tick m.a fuel (m.pc u)) (fun pc -> J.finish a (view pc))

let program_budget (#s #v #z:Type0) (m:W.model s v z) (a:N.adversary) (view:v -> J.view) (fuel calls:nat) (u:z) :
  Lemma (requires forall pc act. SSProve.QueryBound.bounded (m.tick pc act) calls)
    (ensures SSProve.QueryBound.bounded (program m a view fuel u) (fuel*calls)) =
  R.budget m.history m.tick m.a fuel calls (m.pc u);
  FStar.Classical.forall_intro (fun pc -> J.zero_queries a (fst (view pc)) (snd (view pc)));
  SSProve.QueryBound.bind (R.run m.history m.tick m.a fuel (m.pc u)) (fun pc -> J.finish a (view pc)) (fuel*calls) 0

let charge (#s #v:Type0) (track:J.tracking s) (cap:nat) (a:N.adversary) (j:nat) (view:v -> J.view) (w:W.marked s v) =
  S.cost track cap a j (W.hit w) (boundary view w)

let remainder (#s #v:Type0) (track:J.tracking s) (cap:nat) (a:N.adversary) (j:nat) (view:v -> J.view) (w:W.marked s v) =
  if W.hit w then 0.0R else
    D.indicator (J.excluded track cap j) (W.left w) +. J.residual track cap a j (boundary view w)

let charge_bound (#s #v #z:Type0) (m:W.model s v z) (track:J.tracking s) (cap:nat) (a:N.adversary)
  (j:nat) (view:v -> J.view) (risk:z -> N.action -> Tot real)
  (local:(u:z -> act:N.action -> Lemma (D.probability (m.turn u act) Inr? <=. risk u act))) (fuel:nat) (u:z) :
  Lemma (let d = W.walk m fuel u in
    D.expect d (charge track cap a j view) <=. W.budget m risk fuel u +. D.expect d (remainder track cap a j view)) =
  let d = W.walk m fuel u in
  let rest = remainder track cap a j view in
  let point (w:W.marked s v) : Lemma (charge track cap a j view w == D.indicator W.hit w +. rest w) =
    if W.hit w then () else () in
  FStar.Classical.forall_intro point;
  D.expect_ext d (charge track cap a j view) (fun w -> D.indicator W.hit w +. rest w);
  D.expect_add d (D.indicator W.hit) rest; W.cost m fuel u; W.bounded_hit m risk local fuel u

let remainder_bound (#s #v #z:Type0) (m:W.model s v z) (track:J.tracking s) (cap:nat) (a:N.adversary)
  (j:nat) (view:v -> J.view) (laws:(u:z -> act:N.action -> f:(T.state s -> Tot real) ->
    g:(E.result (v & DB.state) -> Tot real) -> Lemma (W.local_law m u act f g))) (fuel:nat) (u:z) :
  Lemma (D.expect (W.walk m fuel u) (remainder track cap a j view) <=.
    D.probability (T.run m.b m.k m.a fuel (m.native u)) (J.excluded track cap j)) =
  [@@FStar.Attributes.inline_let_vc] let d = W.walk m fuel u in
  [@@FStar.Attributes.inline_let_vc] let rest = remainder track cap a j view in
  [@@FStar.Attributes.inline_let_vc] let ind (w:W.marked s v) = D.indicator (J.excluded track cap j) (W.left w) in
  let ok (b:W.boundary s v) : prop = E.Normal? (snd b) in
  W.supported m ok (fun _ -> ()) fuel u;
  let point (w:W.marked s v) : Lemma ((not (W.hit w) ==> ok (snd w)) ==> rest w <=. ind w) =
    if W.hit w then () else (match W.right w with
      | E.Win -> () | E.Normal (pc,db) ->
        assert (J.residual track cap a j (boundary view w) == 0.0R)) in
  FStar.Classical.forall_intro point;
  D.supported_mono d (fun w -> not (W.hit w) ==> ok (snd w)) (fun w -> rest w <=. ind w);
  D.expect_mono d rest ind;
  W.marginals m laws fuel u (D.indicator (J.excluded track cap j)) (fun _ -> 0.0R)

private let score (#v:Type0) (a:N.adversary) (view:v -> J.view) (step:E.handler C.request C.response DB.state)
  (g:Test.real_end -> Tot real) (out:E.result (v & DB.state)) :
  Lemma (Bind.scored (J.finish a) step g (present view out) == Bind.scored (fun pc -> J.finish a (view pc)) step g out) =
  match out with | E.Win -> () | E.Normal (pc,db) ->
    assert (Bind.scored (J.finish a) step g (present view (E.Normal (pc,db))) ==
      Bind.scored (fun p -> J.finish a (view p)) step g (E.Normal (pc,db))) by (FStar.Tactics.trefl ())

let ready (#s #v:Type0) (track:J.tracking s) (j:nat) (view:v -> J.view) (b:W.boundary s v) =
  J.monitored track j (fst b,present view (snd b))
let good (#s #v:Type0) (track:J.tracking s) (cap:nat) (j:nat) (view:v -> J.view) (w:W.marked s v) =
  not (W.hit w) ==> ready track j view (snd w)
let ok (#s:Type0) (track:J.tracking s) (cap:nat) (j:nat) (out:end_of_run s) =
  not (bad track cap j out) ==> Test.corresponds cap j (native out) (core out)

let leaf (#s #v:Type0) (track:J.tracking s) (cap:nat) (a:N.adversary) (j:nat) (view:v -> J.view)
  (step:E.handler C.request C.response DB.state) (w:W.marked s v{good track cap j view w})
  (f:Store.terminal s -> Tot real) (g:Test.real_end -> Tot real) :
  Lemma (let d = finish a j view w in
    D.expect d (fun o -> f (native o)) == D.expect (Store.named a (W.left w)) f /\
    D.expect d (fun o -> g (core o)) == Bind.scored (fun pc -> J.finish a (view pc)) step g (W.right w) /\
    D.supported d (ok track cap j) /\ D.probability d (bad track cap j) == charge track cap a j view w) =
  [@@FStar.Attributes.inline_let_vc] let mark = W.hit w in
  [@@FStar.Attributes.inline_let_vc] let b = boundary view w in
  [@@FStar.Attributes.inline_let_vc] let d = S.resume a j mark b in
  S.terminal track cap a j mark b step f g; score a view step g (W.right w);
  D.expect_map_as d (tag mark) (fun o -> f (native o)) (fun x -> f (Test.native_end x));
  D.expect_map_as d (tag mark) (fun o -> g (core o)) (fun x -> g (Test.core_end x));
  D.expect_map_as d (tag mark) (D.indicator (bad track cap j)) (S.indicator track cap j mark);
  D.expect_map_as d Test.native_end f (fun x -> f (Test.native_end x));
  D.expect_map_as d Test.core_end g (fun x -> g (Test.core_end x));
  assert (J.left_law d == D.map Test.native_end d /\ J.right_law d == D.map Test.core_end d)
    by (FStar.Tactics.split (); FStar.Tactics.trefl (); FStar.Tactics.trefl ());
  assert (fst b == W.left w /\ snd b == present view (W.right w)) by (FStar.Tactics.split (); FStar.Tactics.trefl (); FStar.Tactics.trefl ());
  D.supported_mono d (S.safe track cap j mark) (fun x -> ok track cap j (tag mark x));
  D.supported_map d (tag mark) (ok track cap j)

unfold let trace (#s #v #z:Type0) (m:W.model s v z) (a:N.adversary) (track:J.tracking s) (cap:nat) (j:nat) (view:v -> J.view)
  (fuel:nat) (u:z) : Test.trace s (end_of_run s) =
  {Test.law=D.bind (W.walk m fuel u) (finish a j view);native=native;core=core;bad=bad track cap j}

type local (#s #v #z:Type0) (m:W.model s v z) =
  u:z -> act:N.action -> f:(T.state s -> Tot real) -> g:(E.result (v & DB.state) -> Tot real) -> Lemma (W.local_law m u act f g)

private let compose (#a #b:Type0) (law:D.dist a) (k:a -> D.dist b) (cond:a -> prop) (obs:b -> Tot real) (score:a -> Tot real)
  (point:(x:a -> Lemma (cond x ==> D.expect (k x) obs == score x))) :
  Lemma (requires D.supported law cond) (ensures D.expect (D.bind law k) obs == D.expect law score) =
  FStar.Classical.forall_intro point;
  D.supported_mono law cond (fun x -> D.expect (k x) obs == score x);
  D.expect_bind law k obs; D.expect_supported_ext law (fun x -> D.expect (k x) obs) score

let sampled (#s #v #z:Type0) (m:W.model s v z) (a:N.adversary{m.a == a.act}) (track:J.tracking s) (cap:nat)
  (j:nat) (view:v -> J.view) (fuel:nat) (u:z) (laws:local m)
  (clean:(x:z -> Lemma (ready track j view (W.aligned m x))))
  (f:Store.terminal s -> Tot real) (g:Test.real_end -> Tot real) :
  Lemma (let play = T.run m.b m.k m.a fuel (m.native u) in let tr = trace m a track cap j view fuel u in
    D.expect (D.map tr.native tr.law) f == D.expect (Test.native_prefix play a) f /\
    D.expect (D.map tr.core tr.law) g == D.expect (E.run (program m a view fuel u) m.step (m.db u)) g /\
    D.supported tr.law (ok track cap j) /\ D.probability tr.law tr.bad == D.expect (W.walk m fuel u) (charge track cap a j view)) =
  [@@FStar.Attributes.inline_let_vc] let law = W.walk m fuel u in
  [@@FStar.Attributes.inline_let_vc] let k = finish #s a j view in
  [@@FStar.Attributes.inline_let_vc] let cond = good #s track cap j view in
  [@@FStar.Attributes.inline_let_vc] let nf (st:T.state s) = D.expect (Store.named a st) f in
  [@@FStar.Attributes.inline_let_vc] let next pc = J.finish a (view pc) in
  [@@FStar.Attributes.inline_let_vc] let cg = Bind.scored next m.step g in
  [@@FStar.Attributes.inline_let_vc] let play = T.run m.b m.k m.a fuel (m.native u) in
  [@@FStar.Attributes.inline_let_vc] let prog = R.run m.history m.tick m.a fuel (m.pc u) in
  W.supported m (ready track j view) clean fuel u;
  D.supported_mono law (fun w -> not (W.hit w) ==> ready track j view (snd w)) cond;
  W.marginals m laws fuel u nf cg;
  compose law k cond (fun o -> f (native o)) (fun w -> nf (W.left w))
    (fun w -> if cond w then leaf track cap a j view m.step w f g);
  compose law k cond (fun o -> g (core o)) (fun w -> cg (W.right w))
    (fun w -> if cond w then leaf track cap a j view m.step w f g);
  compose law k cond (D.indicator (bad track cap j)) (charge track cap a j view)
    (fun w -> if cond w then leaf track cap a j view m.step w f g);
  let point (w:W.marked s v) : Lemma (cond w ==> D.supported (k w) (ok track cap j)) =
    if cond w then leaf track cap a j view m.step w f g in
  FStar.Classical.forall_intro point; D.supported_mono law cond (fun w -> D.supported (k w) (ok track cap j));
  D.supported_bind law k (ok track cap j);
  D.expect_map (D.bind law k) native f; D.expect_map (D.bind law k) core g;
  D.expect_bind play (Store.named a) f; Bind.bound_run prog next m.step (m.db u) g;
  assert (program m a view fuel u == O.bind prog next /\ Test.native_prefix play a == D.bind play (Store.named a))
    by (FStar.Tactics.split (); FStar.Tactics.trefl (); FStar.Tactics.trefl ())

module Plan = Atlas.KeySchedule.Plan
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex

let application (#s #v #z #t:Type0) (m:W.model s v z) (r:Test.reduction t{Test.certified r /\ m.a == r.adversary.act /\
    m.step == Plan.checked_handler r.pr r.parse r.dh})
  (track:J.tracking s) (j:nat) (view:v -> J.view) (fuel:nat)
  (u:z{m.db u == DB.initial /\ O.bind r.before r.after == program m r.adversary view fuel u}) (laws:local m)
  (clean:(x:z -> Lemma (ready track j view (W.aligned m x)))) :
  Lemma (let play = T.run m.b m.k m.a fuel (m.native u) in
    SSProve.Game.gap_le (Index.part play r.adversary false j) (Index.part play r.adversary true j)
    (Test.cost r +. 2.0R *. D.expect (W.walk m fuel u) (charge track r.reveals r.adversary j view))) =
  [@@FStar.Attributes.inline_let_vc] let a = r.adversary in
  [@@FStar.Attributes.inline_let_vc] let play = T.run m.b m.k m.a fuel (m.native u) in
  [@@FStar.Attributes.inline_let_vc] let tr = trace m a track r.reveals j view fuel u in
  let nl (f:Store.terminal s -> Tot real) : Lemma (D.expect (D.map tr.native tr.law) f == D.expect (Test.native_prefix play a) f) =
    sampled m a track r.reveals j view fuel u laws clean f (fun _ -> 0.0R) in
  let cr (g:Test.real_end -> Tot real) : Lemma (D.expect (D.map tr.core tr.law) g ==
    D.expect (Test.checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) g) =
    sampled m a track r.reveals j view fuel u laws clean (fun _ -> 0.0R) g in
  FStar.Classical.forall_intro nl; FStar.Classical.forall_intro cr;
  sampled m a track r.reveals j view fuel u laws clean (fun _ -> 0.0R) (fun _ -> 0.0R);
  D.supported_mono tr.law (ok track r.reveals j) (fun x -> not (tr.bad x) ==> Test.corresponds r.reveals j (tr.native x) (tr.core x));
  assert (Test.coupled play j r tr) by
    (FStar.Tactics.norm [delta_only [`%Test.coupled;`%D.equivalent];zeta;iota];
     FStar.Tactics.split (); FStar.Tactics.split ();
     FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro nl));
     FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro cr));
     FStar.Tactics.assumption ());
  Test.on_trace play j r tr;
  assert (Test.charge r tr == Test.cost r +. 2.0R *. D.probability tr.law tr.bad) by (FStar.Tactics.trefl ());
  assert (D.probability tr.law tr.bad == D.expect (W.walk m fuel u) (charge track r.reveals a j view));
  assert (Test.charge r tr == Test.cost r +. 2.0R *. D.expect (W.walk m fuel u) (charge track r.reveals a j view))
