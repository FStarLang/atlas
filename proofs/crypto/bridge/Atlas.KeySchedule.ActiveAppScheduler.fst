module Atlas.KeySchedule.ActiveAppScheduler

open FStar.Real
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module D = SSProve.Distribution
module C = TLS.Core
module N = Atlas.KeySchedule.ActiveHandshake
module B = Atlas.KeySchedule.ActiveAppPlanBind

type code (v:Type0) = O.code C.request C.response v
type drive (v:Type0) = v -> N.action -> code v
let follow (#v:Type0) (tick:drive v) (pc:v) (next:v -> code v) (choice:option N.action) : code v =
  match choice with | None -> O.Ret pc | Some act -> O.bind (tick pc act) next

let rec run (#v:Type0) (history:v -> N.history) (tick:drive v) (a:N.strategy) (fuel:nat) (pc:v) :
  Tot (code v) (decreases fuel) =
  if fuel = 0 then O.Ret pc else O.bind (O.sample (a (history pc)))
    (follow tick pc (run history tick a (fuel-1)))

let unfold_run (#v:Type0) (history:v -> N.history) (tick:drive v) (a:N.strategy) (fuel:pos) (pc:v) :
  Lemma (run history tick a fuel pc == O.bind (O.sample (a (history pc)))
    (follow tick pc (run history tick a (fuel-1)))) =
  assert (run history tick a fuel pc == (if fuel = 0 then O.Ret pc else O.bind (O.sample (a (history pc)))
    (follow tick pc (run history tick a (fuel-1))))) by (FStar.Tactics.trefl ())

let rec budget (#v:Type0) (history:v -> N.history) (tick:drive v) (a:N.strategy) (fuel calls:nat) (pc:v) :
  Lemma (requires forall pc act. Q.bounded (tick pc act) calls)
    (ensures Q.bounded (run history tick a fuel pc) (fuel*calls)) (decreases fuel) =
  if fuel > 0 then (
    let next = run history tick a (fuel-1) in
    let choices = a (history pc) in let go = follow tick pc next in
    FStar.Classical.forall_intro (budget history tick a (fuel-1) calls);
    let each (choice:option N.action) : Lemma (Q.bounded (go choice) (fuel*calls)) =
      match choice with | None -> Q.ret #C.request #v #C.response pc (fuel*calls)
      | Some act -> Q.bind (tick pc act) next calls ((fuel-1)*calls) in
    FStar.Classical.forall_intro each;
    Atlas.KeySchedule.ActiveTrafficFinished.no_calls #C.request #C.response choices;
    Q.bind (O.sample choices) go 0 (fuel*calls); unfold_run history tick a fuel pc)

let sample_law (#v #w #s:Type0) (d:D.dist v) (k:v -> code w) (step:E.handler C.request C.response s) (db:s)
  (test:E.result (w & s) -> Tot real) :
  Lemma (D.expect (E.run (O.bind (O.sample d) k) step db) test ==
    D.expect d (fun x -> D.expect (E.run (k x) step db) test)) =
  B.bound_run (O.sample d) k step db test; E.run_sample d step db (B.scored k step test);
  D.expect_ext d (fun x -> B.scored k step test (E.Normal (x,db))) (fun x -> D.expect (E.run (k x) step db) test)

let rec normalized (#v #s:Type0) (history:v -> N.history) (tick:drive v) (a:N.strategy)
  (step:E.handler C.request C.response s) (fuel:nat) (pc:v) (db:s) :
  Lemma (requires forall pc act db. D.mass (E.run (tick pc act) step db) == 1.0R)
    (ensures D.mass (E.run (run history tick a fuel pc) step db) == 1.0R) (decreases fuel) =
  if fuel > 0 then (
    [@@FStar.Attributes.inline_let_vc] let next = run history tick a (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let go = follow tick pc next in
    [@@FStar.Attributes.inline_let_vc] let one (_:E.result (v & s)) = 1.0R in
    let score (z:E.result (v & s)) : Lemma (B.scored next step one z == 1.0R) =
      match z with | E.Win -> () | E.Normal (pc',db') -> normalized history tick a step (fuel-1) pc' db' in
    FStar.Classical.forall_intro score;
    let each (choice:option N.action) : Lemma (D.expect (E.run (go choice) step db) one == 1.0R) =
      match choice with | None -> () | Some act ->
      B.bound_run (tick pc act) next step db one;
      D.expect_ext (E.run (tick pc act) step db) (B.scored next step one) one in
    FStar.Classical.forall_intro each;
    [@@FStar.Attributes.inline_let_vc] let d:N.law (option N.action) = a (history pc) in
    unfold_run history tick a fuel pc; sample_law d go step db one;
    D.expect_ext d (fun x -> D.expect (E.run (go x) step db) one) (fun _ -> 1.0R);
    assert (D.mass #(option N.action) d == 1.0R))

module J = Atlas.KeySchedule.ActiveAppNominationJoint
module T = Atlas.KeySchedule.ActiveChronology
module DB = TLS.Components
module Split = Atlas.KeySchedule.ActiveAppDiverged

let live (#v #s:Type0) (inv:v -> s -> prop) (out:E.result (v & s)) : prop =
  match out with | E.Win -> True | E.Normal (pc,db) -> inv pc db

let rec normalized_at (#v #s:Type0) (history:v -> N.history) (tick:drive v) (a:N.strategy)
  (step:E.handler C.request C.response s) (inv:v -> s -> prop)
  (turn:(pc:v -> act:N.action -> db:s{inv pc db} -> Lemma (let d = E.run (tick pc act) step db in
    D.mass #(E.result (v & s)) d == 1.0R /\ D.supported d (live inv))))
  (fuel:nat) (pc:v) (db:s{inv pc db}) :
  Lemma (ensures D.mass #(E.result (v & s)) (E.run (run history tick a fuel pc) step db) == 1.0R) (decreases fuel) =
  if fuel > 0 then (
    [@@FStar.Attributes.inline_let_vc] let next = run history tick a (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let go = follow tick pc next in
    [@@FStar.Attributes.inline_let_vc] let one (_:E.result (v & s)) = 1.0R in
    let score (z:E.result (v & s)) : Lemma (live inv z ==> B.scored next step one z == 1.0R) =
      match z with | E.Win -> () | E.Normal (pc',db') ->
        if inv pc' db' then normalized_at history tick a step inv turn (fuel-1) pc' db' in
    FStar.Classical.forall_intro score;
    let each (choice:option N.action) : Lemma (D.expect (E.run (go choice) step db) one == 1.0R) =
      match choice with | None -> () | Some act ->
      [@@FStar.Attributes.inline_let_vc] let d = E.run (tick pc act) step db in
      turn pc act db;
      D.supported_mono d (live inv) (fun z -> B.scored next step one z == one z);
      D.expect_supported_ext d (B.scored next step one) one;
      B.bound_run (tick pc act) next step db one in
    FStar.Classical.forall_intro each;
    [@@FStar.Attributes.inline_let_vc] let d:N.law (option N.action) = a (history pc) in
    unfold_run history tick a fuel pc; sample_law d go step db one;
    D.expect_ext d (fun x -> D.expect (E.run (go x) step db) one) (fun _ -> 1.0R);
    assert (D.mass #(option N.action) d == 1.0R))

let view_run (tick:drive J.view) (a:N.strategy) (fuel:nat) : Split.suffix =
  run #J.view fst tick a fuel

let split_run (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (tick:drive J.view)
  (step:E.handler C.request C.response DB.state) (z:J.boundary s) :
  Lemma (requires forall pc act db. D.mass (E.run (tick pc act) step db) == 1.0R)
    (ensures (let p = view_run tick a fuel in let d = Split.detached b k a fuel p step z in
      D.equivalent #(T.state s) (D.map fst d) (T.run b k a fuel (fst z)) /\
      D.equivalent #(E.result (J.view & DB.state)) (D.map snd d) (Split.rest p step (snd z)))) =
  [@@FStar.Attributes.inline_let_vc] let p = view_run tick a fuel in
  (match snd z with | E.Win -> () | E.Normal (v,db) ->
    normalized #J.view #DB.state fst tick a step fuel v db;
    assert (Split.rest p step (E.Normal (v,db)) == E.run (run #J.view fst tick a fuel v) step db)
      by (FStar.Tactics.trefl ()));
  Split.detached_laws b k a fuel p step z
