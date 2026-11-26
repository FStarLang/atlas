module Atlas.KeySchedule.ActiveAppNominationJoint

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Save = Atlas.KeySchedule.ActiveAppAcceptanceCut
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Store = Atlas.KeySchedule.ActiveAppReportStore
module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module B = TLS.Components
module Core = TLS.Core
module E = SSProve.Stopped
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound

type ticket = N.sid & Tick.pair

let redact (v:option Save.candidate) : option ticket =
  match v with | None -> None | Some (i,w) -> Some (i,Pick.addresses w)

let saved (#s:Type0) (j:nat) (st:T.state s) =
  if st.world.bad then None else redact (Save.frozen j st.past)

let select (h:N.history) (v:option ticket) (i:N.sid) : option Test.target =
  match v with | Some (id,(c,s)) -> if i = id then Some (h,i,c,s) else None | None -> None

let nomination (a:N.adversary) (h:N.history) (v:option ticket) : Test.prefix =
  O.sample (D.map (select h v) (a.nominate h))

let zero_queries (a:N.adversary) (h:N.history) (v:option ticket) :
  Lemma (Q.bounded (nomination a h v) 0) =
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response (D.map (select h v) (a.nominate h))

let agrees (#s:Type0) (j:nat) (st:T.state s) (i:N.sid) :
  Lemma (select st.world.public_log (saved j st) i == Test.chosen j st i) =
  Save.exact i j st.past;
  match Save.frozen j st.past,C.first i st.past with
  | None,_ | Some _,None -> ()
  | Some (id,w),Some r -> (match r.C.observed with | None | Some _ -> ())

type joint (s:Type0) = Test.joined s
let left_law (#s:Type0) (d:D.dist (joint s)) = D.map #(joint s) #(Store.terminal s) Test.native_end d
let right_law (#s:Type0) (d:D.dist (joint s)) = D.map #(joint s) #Test.real_end Test.core_end d
let ends (#s:Type0) (st:T.state s) (v:option ticket) (db:B.state) (i:N.sid) : joint s =
  (st,i),E.Normal (select st.world.public_log v i,db)

private let rec marginals (#s:Type0) (st:T.state s) (v:option ticket) (db:B.state)
  (d:D.dist N.sid) (step:E.handler Core.request Core.response B.state) :
  Lemma (ensures (let z = D.map (ends st v db) d in
    left_law z == D.map (fun i -> st,i) d /\
    right_law z == E.run (O.sample #Core.request #Core.response (D.map (select st.world.public_log v) d)) step db))
    (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> marginals st v db l step; marginals st v db r step | _ -> ()

let resident (#s:Type0) (j:nat) (st:T.state s) (db:B.state) =
  match Save.frozen j st.past with
  | Some (_,v) -> not st.world.bad ==> Test.real_rows v db
  | None -> True

let naming (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) (db:B.state) : D.dist (joint s) =
  D.map (ends st (saved j st) db) (a.nominate st.world.public_log)

let terminal (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) (db:B.state{resident j st db})
  (step:E.handler Core.request Core.response B.state) :
  Lemma (let z = naming a j st db in
    left_law z == Store.named a st /\
    right_law z == E.run (nomination a st.world.public_log (saved j st)) step db /\
    D.supported z (fun out -> Test.corresponds j (Test.native_end out) (Test.core_end out))) =
  [@@FStar.Attributes.inline_let_vc] let h = st.world.public_log in
  [@@FStar.Attributes.inline_let_vc] let d = a.nominate h in
  [@@FStar.Attributes.inline_let_vc] let v = saved j st in
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = Test.corresponds j (Test.native_end out) (Test.core_end out) in
  let one (i:N.sid) : Lemma (ok (ends st v db i)) =
    Save.exact i j st.past; agrees j st i;
    match Save.frozen j st.past,C.first i st.past with
    | None,_ | Some _,None -> ()
    | Some (id,w),Some r -> (match r.C.observed with | None | Some _ -> ()) in
  FStar.Classical.forall_intro one; D.supported_all d (fun i -> ok (ends st v db i));
  D.supported_map d (ends st v db) ok;
  assert (left_law (naming a j st db) == Store.named a st /\
    right_law (naming a j st db) == E.run (nomination a h v) step db)
    by (FStar.Tactics.apply_lemma (quote (marginals st (saved j st) db (a.nominate st.world.public_log) step)))

open FStar.Real
module Plan = Atlas.KeySchedule.Plan
module Bind = Atlas.KeySchedule.ActiveAppPlanBind

type view = N.history & option ticket
type boundary (s:Type0) = T.state s & E.result (view & B.state)

let ready (#s:Type0) (j:nat) (z:boundary s) =
  let st,out = z in match out with
  | E.Win -> saved j st == None
  | E.Normal ((h,v),db) -> h == st.world.public_log /\ v == saved j st /\ resident j st db

let finish (a:N.adversary) (x:view) = nomination a (fst x) (snd x)

let stopped_end (#s:Type0) (st:T.state s) (i:N.sid) : joint s = (st,i),E.Win
let stopped (#s:Type0) (st:T.state s) (d:D.dist N.sid) = D.map (stopped_end st) d

let extend (#s:Type0) (a:N.adversary) (j:nat) (z:boundary s) : D.dist (joint s) =
  let st,out = z in match out with
  | E.Normal (_,db) -> naming a j st db
  | E.Win -> stopped st (a.nominate st.world.public_log)

private let rec stopped_laws (#s:Type0) (st:T.state s) (d:D.dist N.sid) (f:Test.real_end -> Tot real) :
  Lemma (ensures left_law (stopped st d) == D.map (fun i -> st,i) d /\
    D.expect (right_law (stopped st d)) f == D.expect d (fun _ -> f E.Win))
    (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> stopped_laws st l f; stopped_laws st r f | _ -> ()

private let extended (#s:Type0) (a:N.adversary) (j:nat) (z:boundary s{ready j z})
  (step:E.handler Core.request Core.response B.state) (f:Test.real_end -> Tot real) :
  Lemma (let d = extend a j z in
    left_law d == Store.named a (fst z) /\
    D.expect (right_law d) f == Bind.scored (finish a) step f (snd z) /\
    D.supported d (fun out -> Test.corresponds j (Test.native_end out) (Test.core_end out))) =
  match z with
  | (st,E.Normal ((h,v),db)) ->
    assert (extend a j (st,E.Normal ((h,v),db)) == naming a j st db) by (FStar.Tactics.trefl ());
    terminal a j st db step
  | (st,E.Win) ->
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    [@@FStar.Attributes.inline_let_vc] let emit = stopped_end st in
    [@@FStar.Attributes.inline_let_vc] let ok (v:joint s) = Test.corresponds j (Test.native_end v) (Test.core_end v) in
    let one (i:N.sid) : Lemma (ok (emit i)) = agrees j st i in
    FStar.Classical.forall_intro one; D.supported_all d (fun i -> ok (emit i)); D.supported_map d emit ok;
    stopped_laws st d f;
    Atlas.KeySchedule.EntropyFactor.constant d (f E.Win);
    assert (extend a j z == stopped st d);
    assert (left_law (stopped st d) == Store.named a st)
      by (FStar.Tactics.norm [delta_only [`%Store.named]; iota; zeta]; FStar.Tactics.smt ());
    assert (Bind.scored (finish a) step f (E.Win #(view & B.state)) == f E.Win) by (FStar.Tactics.trefl ())

private let compose (#x #y #v:Type0) (d:D.dist x) (k:x -> D.dist y) (p:y -> Tot v)
  (score:x -> Tot real) (obs:v -> Tot real) :
  Lemma (requires D.supported d (fun z -> D.expect (D.map p (k z)) obs == score z))
    (ensures D.expect (D.map p (D.bind d k)) obs == D.expect d score) =
  let f z = obs (p z) in
  D.expect_map_as (D.bind d k) p obs f; D.expect_bind d k f;
  FStar.Classical.forall_intro (fun z -> D.expect_map_as (k z) p obs f);
  D.supported_mono d (fun z -> D.expect (D.map p (k z)) obs == score z) (fun z -> D.expect (k z) f == score z);
  D.expect_supported_ext d (fun z -> D.expect (k z) f) score

private let project (#a #b:Type0) (law:D.dist a) (p:a -> Tot b) (d:D.dist b{D.equivalent (D.map p law) d})
  (f:b -> Tot real) : Lemma (D.expect law (fun z -> f (p z)) == D.expect d f) =
  eliminate forall (g:b -> Tot real). D.expect (D.map p law) g == D.expect d g with f;
  D.expect_map_as law p f (fun z -> f (p z))

let simulation (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript)
  (p:O.code Core.request Core.response view) (a:N.adversary) (j:nat)
  (play:D.dist (T.state s)) (law:D.dist (boundary s)) :
  Lemma (requires D.supported law (ready j) /\ D.equivalent (D.map fst law) play /\
    D.equivalent (D.map snd law) (E.run p (Plan.checked_handler pr parse dh) B.initial))
    (ensures Test.real_simulation pr dh parse (O.bind p (finish a)) a play j (D.bind law (extend a j))) =
  let step = Plan.checked_handler pr parse dh in
  [@@FStar.Attributes.inline_let_vc] let k = extend #s a j in
  [@@FStar.Attributes.inline_let_vc] let ok (z:joint s) = Test.corresponds j (Test.native_end z) (Test.core_end z) in
  let support (z:boundary s) : Lemma (ready j z ==> D.supported (k z) ok) =
    if ready j z then extended a j z step (fun _ -> 0.0R) in
  FStar.Classical.forall_intro support; D.supported_mono law (ready j) (fun z -> D.supported (k z) ok);
  D.supported_bind law k ok;
  let left (obs:Store.terminal s -> Tot real) :
    Lemma (D.expect (D.map Test.native_end (D.bind law k)) obs == D.expect (Test.native_prefix play a) obs) =
    let g (st:T.state s) = D.expect (Store.named a st) obs in
    let each (z:boundary s) : Lemma (ready j z ==> D.expect (D.map Test.native_end (k z)) obs == g (fst z)) =
      if ready j z then extended a j z step (fun _ -> 0.0R) in
    FStar.Classical.forall_intro each;
    D.supported_mono law (ready j) (fun z -> D.expect (D.map Test.native_end (k z)) obs == g (fst z));
    compose law k Test.native_end (fun z -> g (fst z)) obs;
    project law fst play g; D.expect_bind play (Store.named a) obs in
  FStar.Classical.forall_intro left;
  let right (obs:Test.real_end -> Tot real) :
    Lemma (D.expect (D.map Test.core_end (D.bind law k)) obs == D.expect (Test.checked_prefix pr dh parse (O.bind p (finish a))) obs) =
    let g = Bind.scored (finish a) step obs in
    let each (z:boundary s) : Lemma (ready j z ==> D.expect (D.map Test.core_end (k z)) obs == g (snd z)) =
      if ready j z then extended a j z step obs in
    FStar.Classical.forall_intro each;
    D.supported_mono law (ready j) (fun z -> D.expect (D.map Test.core_end (k z)) obs == g (snd z));
    compose law k Test.core_end (fun z -> g (snd z)) obs;
    project law snd (E.run p step B.initial) g; Bind.bound_run p (finish a) step B.initial obs in
  assert (Test.real_simulation pr dh parse (O.bind p (finish a)) a play j (D.bind law k))
    by (FStar.Tactics.norm [delta_only [`%Test.real_simulation; `%D.equivalent]];
        FStar.Tactics.split ();
        FStar.Tactics.split ();
        FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro left));
        FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro right));
        FStar.Tactics.apply_lemma (quote (D.supported_bind law k ok)))

module L = FStar.List.Tot
module Ext = TLS.StateExtension
module Enc = Atlas.KeySchedule.Encoding

let ledger_for (#s:Type0) (track:N.agreement -> bool) (ts:list (C.tick s)) (db:B.state) =
  forall v. track v /\ C.produced v ts ==> Test.real_rows v db

let ledger (#s:Type0) (ts:list (C.tick s)) (db:B.state) = ledger_for (fun _ -> true) ts db

let initial (#s:Type0) () : Lemma (ledger #s [] B.initial) = ()

let emitted (#s:Type0) (v:N.agreement) (tick:C.tick s) =
  match tick with | C.Quiet _ -> false | C.Ran _ c _ _ _ q ->
    match c.side with | N.Client -> false | N.Server -> C.emits v q.milestones

let advance_for (#s:Type0) (track:N.agreement -> bool) (ts:list (C.tick s)) (tick:C.tick s) (before after:B.state) :
  Lemma (requires ledger_for track ts before /\ Ext.extends before after /\
    (forall v. track v /\ emitted v tick ==> Test.real_rows v after))
    (ensures ledger_for track (tick::ts) after) =
  let one (v:N.agreement) : Lemma (track v /\ C.produced v (tick::ts) ==> Test.real_rows v after) =
    if track v && C.produced v ts then (
      let c,s = Pick.addresses v in
      Ext.lookup before after TLS.Types.CAT c {TLS.Store.value=Enc.encode v.app.client_app;honest=true};
      Ext.lookup before after TLS.Types.SAT s {TLS.Store.value=Enc.encode v.app.server_app;honest=true})
    else match tick with | C.Quiet _ -> () | C.Ran _ cell _ _ _ _ -> match cell.side with | N.Client | N.Server -> () in
  FStar.Classical.forall_intro one

let advance (#s:Type0) (ts:list (C.tick s)) (tick:C.tick s) (before after:B.state) :
  Lemma (requires ledger ts before /\ Ext.extends before after /\
    (forall v. emitted v tick ==> Test.real_rows v after))
    (ensures ledger (tick::ts) after) =
  advance_for (fun _ -> true) ts tick before after

private let rec persists (#s:Type0) (v:N.agreement) (prior:list (C.tick s){C.produced v prior})
  (later:list (C.tick s)) : Lemma (ensures C.produced v (L.append later prior)) (decreases later) =
  match later with | [] -> () | h::tl -> persists v prior tl;
    match h with | C.Quiet _ -> () | C.Ran _ c _ _ _ _ -> match c.side with | N.Server | N.Client -> ()

let covered (#s:Type0) (track:N.agreement -> bool) (j:nat) (st:T.state s) =
  match Save.frozen j st.past with | Some (_,w) -> track w | None -> true

let ledger_ready_for (#s:Type0) (track:N.agreement -> bool) (j:nat) (st:T.state s{not st.world.bad ==> covered track j st})
  (db:B.state{ledger_for track st.past db}) :
  Lemma (resident j st db) =
  match Save.frozen j st.past with | None -> () | Some (i,w) ->
    if not st.world.bad then (
      Save.exact i j st.past;
      let Some r = C.first i st.past in
      assert (C.produced w r.prior);
      C.original i st.past r;
      eliminate exists future tick. st.past == L.append future (tick::r.prior) /\ C.first i r.prior == None /\
        C.here i tick r.prior == Some r with (
          persists w r.prior [tick]; persists w (tick::r.prior) future))

let ledger_ready (#s:Type0) (j:nat) (st:T.state s) (db:B.state{ledger st.past db}) :
  Lemma (resident j st db) =
  (match Save.frozen j st.past with | None | Some _ -> ());
  ledger_ready_for (fun _ -> true) j st db

// Do not compare secret agreement records in the executable monitor.
// An unmatched first verification is charged to the authentication event.
type verification = | Outside | InProfile : N.point -> Tick.pair -> verification
type event = | Idle | Disclosure : N.point -> event
  | Accept : N.sid -> option N.point -> verification -> event
type monitor = { count:nat; seen:list N.sid; exposed:list N.point; ticket_at:option ticket }

let empty : monitor = {count=0;seen=[];exposed=[];ticket_at=None}

let advance_ticket (j:nat) (m:monitor) (event:event) : monitor =
  let next = {m with count=m.count+1} in match event with
  | Idle -> next
  | Disclosure p -> {next with exposed=p::m.exposed}
  | Accept i intended v ->
    if L.mem i m.seen then next else
    let t = match v with | Outside -> None | InProfile p pair ->
      if intended = Some p && not (L.mem p m.exposed) then Some (i,pair) else None in
    {next with seen=i::m.seen;ticket_at=(if j=m.count then t else m.ticket_at)}

let event_of (#s:Type0) (tick:C.tick s) =
  match tick with | C.Quiet None -> Idle | C.Quiet (Some p) -> Disclosure p
  | C.Ran i c _ _ _ q -> match c.side with | N.Server -> Idle
    | N.Client -> match q.milestones with | [] -> Idle
      | N.VerifiedOutsideProfile _::_ -> Accept i c.intended Outside
      | N.VerifiedServerFinished w::_ -> Accept i c.intended (InProfile w.leaf_point (Pick.addresses w))

let rec monitor_at (#s:Type0) (j:nat) (ts:list (C.tick s)) : Tot monitor (decreases ts) =
  match ts with | [] -> empty | h::prior -> advance_ticket j (monitor_at j prior) (event_of h)

private let head (#s:Type0) (i:N.sid) (h:C.tick s) (prior:list (C.tick s)) :
  Lemma ((match event_of h with | Accept id _ _ -> i = id | _ -> false) == Some? (C.here i h prior)) =
  match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q -> match c.side with | N.Server -> ()
    | N.Client -> match q.milestones with | [] | N.VerifiedOutsideProfile _::_ | N.VerifiedServerFinished _::_ -> ()

let rec history (#s:Type0) (j:nat) (ts:list (C.tick s)) :
  Lemma (ensures (let m = monitor_at j ts in m.count == L.length ts /\ m.exposed == C.leaks ts /\
    (forall i. L.mem i m.seen == Some? (C.first i ts)) /\ (j >= m.count ==> None? m.ticket_at))) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    history j prior;
    let m = monitor_at j prior in let ev = event_of h in
    (match h with | C.Quiet None | C.Quiet (Some _) -> () | C.Ran _ c _ _ _ q ->
      match c.side with | N.Server -> () | N.Client -> match q.milestones with
      | [] | N.VerifiedOutsideProfile _::_ | N.VerifiedServerFinished _::_ -> ());
    let one (i:N.sid) : Lemma (L.mem i (advance_ticket j m ev).seen == Some? (C.first i (h::prior))) =
      head i h prior; match ev with | Idle | Disclosure _ | Accept _ _ _ -> () in
    FStar.Classical.forall_intro one

private let first_unmatched (#s:Type0) (i:N.sid) (ts:list (C.tick s)) =
  C.failed (C.first i ts)

private let rec authentic (#s:Type0) (j:nat) (ts:list (C.tick s)) :
  Lemma (requires (forall i. not (first_unmatched i ts)))
    (ensures (monitor_at j ts).ticket_at == redact (Save.frozen j ts)) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    let clean (i:N.sid) : Lemma (not (first_unmatched i prior)) =
      match C.first i prior with | None | Some _ -> () in
    FStar.Classical.forall_intro clean; authentic j prior; history j prior;
    if j <> L.length prior then (match event_of h with | Idle | Disclosure _ | Accept _ _ _ -> ())
    else match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q ->
      match c.side with | N.Server -> () | N.Client ->
      match q.milestones with | [] | N.VerifiedOutsideProfile _::_ -> ()
      | N.VerifiedServerFinished w::_ ->
        eliminate forall i. not (first_unmatched i (h::prior)) with id;
        match C.first id prior with | None | Some _ -> ()

let authenticated_ticket (#s:Type0) (j:nat) (st:T.state s{not st.world.bad}) :
  Lemma ((monitor_at j st.past).ticket_at == saved j st) =
  let one (i:N.sid) : Lemma (not (first_unmatched i st.past)) =
    assert (not (C.failed (C.first i st.past))) in
  FStar.Classical.forall_intro one; authentic j st.past

let online_view (#s:Type0) (j:nat) (st:T.state s) : view =
  st.world.public_log,(monitor_at j st.past).ticket_at

let online_end (#s:Type0) (j:nat) (st:T.state s) (db:B.state) (i:N.sid) : joint s =
  ends st (snd (online_view j st)) db i

let online_draw (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) (db:B.state) =
  D.map (online_end j st db) (a.nominate st.world.public_log)

let outside (#s:Type0) (track:N.agreement -> bool) (j:nat) (st:T.state s) =
  st.world.bad || not (covered track j st)

let scoped_terminal (#s:Type0) (track:N.agreement -> bool) (a:N.adversary) (j:nat) (st:T.state s) (db:B.state{ledger_for track st.past db})
  (step:E.handler Core.request Core.response B.state) :
  Lemma (let z = online_draw a j st db in
    left_law z == Store.named a st /\ right_law z == E.run (finish a (online_view j st)) step db /\
    D.supported z (fun out -> not (outside track j (fst (Test.native_end out))) ==>
      Test.corresponds j (Test.native_end out) (Test.core_end out))) =
  let h = st.world.public_log in let v = snd (online_view j st) in let d = a.nominate h in
  assert (left_law (online_draw a j st db) == Store.named a st /\
    right_law (online_draw a j st db) == E.run (finish a (online_view j st)) step db)
    by (FStar.Tactics.apply_lemma (quote (marginals st (snd (online_view j st)) db (a.nominate st.world.public_log) step)));
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = not (outside track j (fst (Test.native_end out))) ==>
    Test.corresponds j (Test.native_end out) (Test.core_end out) in
  let each (i:N.sid) : Lemma (ok (online_end j st db i)) =
    if not (outside track j st) then (
      authenticated_ticket j st; ledger_ready_for track j st db; agrees j st i; Save.exact i j st.past;
      match Save.frozen j st.past,C.first i st.past with
      | None,_ | Some _,None -> ()
      | Some _,Some r -> (match r.C.observed with | None | Some _ -> ())) in
  FStar.Classical.forall_intro each; D.supported_all d (fun i -> ok (online_end j st db i));
  D.supported_map d (online_end j st db) ok

let online_terminal (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) (db:B.state{ledger st.past db})
  (step:E.handler Core.request Core.response B.state) :
  Lemma (let z = online_draw a j st db in
    left_law z == Store.named a st /\ right_law z == E.run (finish a (online_view j st)) step db /\
    D.supported z (fun out -> not (fst (Test.native_end out)).world.bad ==>
      Test.corresponds j (Test.native_end out) (Test.core_end out))) =
  let track (_:N.agreement) = true in
  scoped_terminal track a j st db step;
  let same (out:joint s) : Lemma (outside track j (fst (Test.native_end out)) == (fst (Test.native_end out)).world.bad) =
    match Save.frozen j (fst (Test.native_end out)).past with | None | Some _ -> () in
  FStar.Classical.forall_intro same;
  D.supported_mono (online_draw a j st db)
    (fun out -> not (outside track j (fst (Test.native_end out))) ==> Test.corresponds j (Test.native_end out) (Test.core_end out))
    (fun out -> not (fst (Test.native_end out)).world.bad ==> Test.corresponds j (Test.native_end out) (Test.core_end out))

type tracking (s:Type0) = T.state s -> N.agreement -> bool
let excluded (#s:Type0) (track:tracking s) (j:nat) (st:T.state s) = outside (track st) j st

let monitored (#s:Type0) (track:tracking s) (j:nat) (z:boundary s) =
  match snd z with | E.Win -> True
  | E.Normal (v,db) -> v == online_view j (fst z) /\ ledger_for (track (fst z)) (fst z).past db

let online_extend (#s:Type0) (a:N.adversary) (j:nat) (z:boundary s) : D.dist (joint s) =
  let st,out = z in match out with | E.Normal (_,db) -> online_draw a j st db
  | E.Win -> stopped st (a.nominate st.world.public_log)

let exception_at (#s:Type0) (track:tracking s) (j:nat) (out:joint s) =
  let (st,i),core = out in excluded track j st || (E.Win? core && Some? (Test.chosen j st i))

let trace (#s:Type0) (track:tracking s) (a:N.adversary) (j:nat) (law:D.dist (boundary s)) : Test.trace s (joint s) =
  {Test.law=D.bind law (online_extend a j); native=Test.native_end; core=Test.core_end; bad=exception_at track j}

let eligible_draw (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) =
  D.probability (a.nominate st.world.public_log) (fun i -> Some? (Test.chosen j st i))

let residual (#s:Type0) (track:tracking s) (a:N.adversary) (j:nat) (z:boundary s) =
  match z with | (st,E.Win) -> if excluded track j st then 0.0R else eligible_draw a j st | _ -> 0.0R

let leaf_cost (#s:Type0) (track:tracking s) (a:N.adversary) (j:nat) (z:boundary s) :
  Lemma (D.probability (online_extend a j z) (exception_at track j) ==
    D.indicator (excluded track j) (fst z) +. residual track a j z) =
  [@@FStar.Attributes.inline_let_vc] let obs = D.indicator (exception_at #s track j) in
  match z with
  | (st,E.Normal (_,db)) ->
    [@@FStar.Attributes.inline_let_vc] let emit = online_end j st db in let bad = excluded track j st in
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    assert (online_extend a j z == D.map emit d);
    assert (residual track a j z == 0.0R);
    D.expect_map_as d emit obs (fun _ -> if bad then 1.0R else 0.0R);
    Atlas.KeySchedule.EntropyFactor.constant d (if bad then 1.0R else 0.0R)
  | (st,E.Win) ->
    [@@FStar.Attributes.inline_let_vc] let emit = stopped_end st in let bad = excluded track j st in
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    assert (online_extend a j z == D.map emit d);
    if bad then (D.expect_map_as d emit obs (fun _ -> 1.0R); Atlas.KeySchedule.EntropyFactor.constant d 1.0R)
    else (
      assert (residual track a j z == eligible_draw a j st);
      assert (eligible_draw a j st == D.probability d (fun i -> Some? (Test.chosen j st i))) by (FStar.Tactics.trefl ());
      assert (D.indicator (excluded track j) (fst z) == 0.0R);
      D.expect_map_as d emit obs (D.indicator (fun i -> Some? (Test.chosen j st i)));
      assert (D.probability (online_extend a j z) (exception_at track j) == residual track a j z))

let exception_mass (#s:Type0) (track:tracking s) (a:N.adversary) (j:nat) (law:D.dist (boundary s))
  (play:D.dist (T.state s){D.equivalent (D.map fst law) play}) :
  Lemma (let v = trace track a j law in D.probability v.law v.bad ==
    D.probability play (excluded track j) +. D.expect law (residual track a j)) =
  [@@FStar.Attributes.inline_let_vc] let k = online_extend #s a j in
  [@@FStar.Attributes.inline_let_vc] let obs = D.indicator (exception_at #s track j) in
  [@@FStar.Attributes.inline_let_vc] let f = D.indicator (excluded #s track j) in
  [@@FStar.Attributes.inline_let_vc] let g (z:boundary s) = f (fst z) in let h = residual #s track a j in
  FStar.Classical.forall_intro (leaf_cost #s track a j);
  D.expect_bind law k obs; D.expect_ext law (fun z -> D.expect (k z) obs) (fun z -> g z +. h z);
  D.expect_add law g h; project law fst play f;
  assert (D.probability (trace track a j law).law (trace track a j law).bad == D.expect (D.bind law k) obs)
    by (FStar.Tactics.trefl ());
  assert (D.probability play (excluded track j) == D.expect play f) by (FStar.Tactics.trefl ());
  assert (D.expect law g == D.expect play f) by (FStar.Tactics.apply_lemma (quote (project law fst play f)))

let online_laws (#s:Type0) (track:tracking s) (a:N.adversary) (j:nat) (z:boundary s{monitored track j z})
  (step:E.handler Core.request Core.response B.state) (f:Test.real_end -> Tot real) :
  Lemma (let d = online_extend a j z in left_law d == Store.named a (fst z) /\
    D.expect (right_law d) f == Bind.scored (finish a) step f (snd z) /\
    D.supported d (fun out -> not (exception_at track j out) ==> Test.corresponds j (Test.native_end out) (Test.core_end out))) =
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = not (exception_at track j out) ==>
    Test.corresponds j (Test.native_end out) (Test.core_end out) in
  match z with
  | (st,E.Normal (v,db)) ->
    scoped_terminal (track st) a j st db step;
    [@@FStar.Attributes.inline_let_vc] let emit = online_end j st db in
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    assert (online_draw a j st db == D.map emit d) by (FStar.Tactics.trefl ());
    [@@FStar.Attributes.inline_let_vc] let same (out:joint s) = fst (Test.native_end out) == st in
    D.supported_all d (fun i -> same (emit i));
    D.supported_map d emit same;
    assert (D.supported (online_draw a j st db) same) by (FStar.Tactics.apply_lemma (quote (D.supported_map d emit same)));
    D.supported_conj (online_draw a j st db) same
      (fun out -> not (outside (track st) j (fst (Test.native_end out))) ==> Test.corresponds j (Test.native_end out) (Test.core_end out));
    D.supported_mono (online_draw a j st db)
      (fun out -> fst (Test.native_end out) == st /\ (not (outside (track st) j (fst (Test.native_end out))) ==>
        Test.corresponds j (Test.native_end out) (Test.core_end out))) ok
  | (st,E.Win) ->
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    [@@FStar.Attributes.inline_let_vc] let emit = stopped_end st in let one (i:N.sid) : Lemma (ok (emit i)) = () in
    FStar.Classical.forall_intro one; D.supported_all d (fun i -> ok (emit i)); D.supported_map d emit ok;
    stopped_laws st d f; Atlas.KeySchedule.EntropyFactor.constant d (f E.Win);
    assert (online_extend a j z == D.map emit d);
    assert (Bind.scored (finish a) step f (E.Win #(view & B.state)) == f E.Win) by (FStar.Tactics.trefl ())

let charged_simulation (#s #u:Type0) (track:tracking s) (r:Test.reduction u) (j:nat)
  (prefix:O.code Core.request Core.response view) (play:D.dist (T.state s)) (law:D.dist (boundary s)) :
  Lemma (requires D.supported law (monitored track j) /\ D.equivalent (D.map fst law) play /\
    D.equivalent (D.map snd law) (E.run prefix (Plan.checked_handler r.pr r.parse r.dh) B.initial) /\
    O.bind r.before r.after == O.bind prefix (finish r.adversary))
    (ensures Test.coupled play j r (trace track r.adversary j law)) =
  [@@FStar.Attributes.inline_let_vc] let a = r.adversary in let step = Plan.checked_handler r.pr r.parse r.dh in
  [@@FStar.Attributes.inline_let_vc] let k = online_extend #s a j in
  [@@FStar.Attributes.inline_let_vc] let good = monitored #s track j in
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = not (exception_at track j out) ==>
    Test.corresponds j (Test.native_end out) (Test.core_end out) in
  let support (z:boundary s) : Lemma (good z ==> D.supported (k z) ok) =
    if good z then online_laws track a j z step (fun _ -> 0.0R) in
  FStar.Classical.forall_intro support; D.supported_mono law good (fun z -> D.supported (k z) ok);
  D.supported_bind law k ok;
  let left (obs:Store.terminal s -> Tot real) :
    Lemma (D.expect (D.map Test.native_end (D.bind law k)) obs == D.expect (Test.native_prefix play a) obs) =
    let g (st:T.state s) = D.expect (Store.named a st) obs in
    let each (z:boundary s) : Lemma (good z ==> D.expect (D.map Test.native_end (k z)) obs == g (fst z)) =
      if good z then online_laws track a j z step (fun _ -> 0.0R) in
    FStar.Classical.forall_intro each;
    D.supported_mono law good (fun z -> D.expect (D.map Test.native_end (k z)) obs == g (fst z));
    compose law k Test.native_end (fun z -> g (fst z)) obs;
    project law fst play g; D.expect_bind play (Store.named a) obs in
  let right (obs:Test.real_end -> Tot real) :
    Lemma (D.expect (D.map Test.core_end (D.bind law k)) obs == D.expect (Test.checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) obs) =
    let g = Bind.scored (finish a) step obs in
    let each (z:boundary s) : Lemma (good z ==> D.expect (D.map Test.core_end (k z)) obs == g (snd z)) =
      if good z then online_laws track a j z step obs in
    FStar.Classical.forall_intro each;
    D.supported_mono law good (fun z -> D.expect (D.map Test.core_end (k z)) obs == g (snd z));
    compose law k Test.core_end (fun z -> g (snd z)) obs;
    project law snd (E.run prefix step B.initial) g; Bind.bound_run prefix (finish a) step B.initial obs in
  assert (Test.coupled play j r (trace track a j law)) by
    (FStar.Tactics.norm [delta_only [`%Test.coupled; `%trace; `%D.equivalent]; iota; zeta];
     FStar.Tactics.split (); FStar.Tactics.split ();
     FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro left));
     FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro right));
     FStar.Tactics.apply_lemma (quote (D.supported_bind law k ok)))
