module Atlas.KeySchedule.ActiveAppShareRounds

open FStar.Real
module D = SSProve.Distribution
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module E = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module P = Atlas.KeySchedule.ActiveTraceProjection
module Cut = Atlas.KeySchedule.ActiveCut
module O = Atlas.KeySchedule.ActiveAppShareOrigin
module Risk = Atlas.KeySchedule.ActiveAppShareRisk
module Once = Atlas.KeySchedule.ActiveClientOnce
module Sel = Atlas.KeySchedule.ActiveEndpointStartup
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Domain = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module B = TLS13.Bytes
module SZ = FStar.SizeT
module CK = Atlas.KeySchedule.ActiveClientClock

let alarm (st:T.state EP.local) = O.preplayed (P.trace EP.project st.past)
private let advance (st u:T.state EP.local) (tick:Cut.tick EP.local{u.past == tick::st.past}) :
  Lemma (alarm u == (Risk.latest u || alarm st)) =
  assert (P.trace EP.project (tick::st.past) == P.tick EP.project tick::P.trace EP.project st.past)

private let quiet (st u:T.state EP.local) (leak:option N.point{u.past == Cut.Quiet leak::st.past}) :
  Lemma (alarm u == alarm st) =
  assert (O.preplayed (P.trace EP.project (Cut.Quiet leak::st.past)) == O.preplayed (P.trace EP.project st.past))
    by (FStar.Tactics.trefl ())

let price (f:X.functions) (b:N.limits) (st:T.state EP.local) (act:N.action) =
  if not (T.enabled b st.world act) then 0.0R else
  match act with | N.Drive i _ _ -> (match st.world.at i with
    | Some c -> if c.side = N.Client && not (Once.started c.local) then
        Risk.risk f (O.prior_shares (P.trace EP.project st.past)) else 0.0R
    | None -> 0.0R) | _ -> 0.0R

private let zero (#a:Type0) (d:D.dist a) (test:a -> Tot bool) :
  Lemma (requires D.supported d (fun x -> not (test x))) (ensures D.probability d test <=. 0.0R) =
  D.supported_mono d (fun x -> not (test x)) (fun x -> D.indicator test x <=. 0.0R);
  D.expect_mono d (D.indicator test) (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant d 0.0R

let turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:E.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel EP.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements Domain.domain tail EP.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (st:T.state EP.local) (act:N.action) :
  Lemma (requires T.invariant (E.kernel keys bs f clock tail ()) st /\ not (alarm st))
    (ensures D.probability (T.step b (E.kernel keys bs f clock tail ()) st act) alarm <=. price f.x b st act) =
  let k = E.kernel keys bs f clock tail () in let dist = T.step b k st act in
  if not (T.enabled b st.world act) then (
    let d = T.quiet b k st act in
    let tick:Cut.tick EP.local = Cut.Quiet (T.disclosure k act) in
    let each (u:T.state EP.local) : Lemma (u.past == tick::st.past ==> not (alarm u)) =
      if u.past == tick::st.past then quiet st u (T.disclosure k act) in
    FStar.Classical.forall_intro each;
    D.supported_mono d (fun u -> u.T.past == Cut.Quiet (T.disclosure k act)::st.past) (fun u -> not (alarm u));
    zero d alarm)
  else match act with | N.Drive sid offered cap ->
    let Some c = st.world.at sid in
    let av = min offered (B.length c.pending) in let input:B.bytes_of_len av = B.take av c.pending in
    let work = min b.per_drive st.world.work_left in
    let d = k.drive c.side c.local st.world.rng input cap work in
    let finish = T.drive_result k st sid c av cap work act in
    T.driven_step b k st sid offered cap c;
    if c.side = N.Server || Once.started c.local then (
      let one (q:N.quantum EP.local c.side av cap) : Lemma (D.supported (finish q) (fun u -> not (alarm u))) =
        let tick = Cut.Ran sid c input cap work q in
        assert (O.issued (P.tick EP.project tick) == None) in
      FStar.Classical.forall_intro one;
      D.supported_all d (fun q -> D.supported (finish q) (fun u -> not (alarm u)));
      D.supported_bind d finish (fun u -> not (alarm u)); zero dist alarm)
    else (
      Sel.initial pub (A.directory bs) clock time (E.rest keys bs f tail) f.policy f.x f.p256 ();
      Atlas.KeySchedule.ActiveClassicalClientProjection.projection keys bs f clock tail ();
      Atlas.KeySchedule.ActiveClassicalStartupBound.initial_if_empty k st sid c;
      eliminate exists name. c.local == k.init_client name with (
        let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
        assert (c.local == EP.initial_client cfg clock /\ Sel.select c.local);
        Sel.ready c.local;
        let EP.Client (CK.Tick ticks) = c.local.pc in
        Risk.scheduled keys bs f clock tail b sid offered cap st c ticks c.local);
      let same (u:T.state EP.local) = alarm u == Risk.latest u in
      let each (q:N.quantum EP.local c.side av cap) : Lemma (D.supported (finish q) same) =
        let u = T.driven k st sid c av cap work act q in
        advance st u (Cut.Ran sid c input cap work q); assert (finish q == D.Return u) in
      FStar.Classical.forall_intro each; D.supported_all d (fun q -> D.supported (finish q) same);
      D.supported_bind d finish same;
      D.supported_mono dist same (fun u -> D.indicator alarm u <=. D.indicator Risk.latest u);
      D.expect_mono dist (D.indicator alarm) (D.indicator Risk.latest))
  | _ -> false_elim ()

let charge_at (f:X.functions) (b:N.limits) (k:N.kernel EP.local) (st:T.state EP.local)
  (rest:T.state EP.local -> Tot real) (choice:option N.action) =
  match choice with | None -> 0.0R | Some act -> price f b st act +. D.expect (T.step b k st act) rest

let rec expense (f:X.functions) (b:N.limits) (k:N.kernel EP.local) (a:N.strategy) (fuel:nat) (st:T.state EP.local) :
  Tot real (decreases fuel) =
  if fuel = 0 || alarm st then 0.0R else
  D.expect (a st.world.public_log) (charge_at f b k st (expense f b k a (fuel-1)))

private let unfold_expense (f:X.functions) (b:N.limits) (k:N.kernel EP.local) (a:N.strategy)
  (fuel:pos) (st:T.state EP.local{not (alarm st)}) :
  Lemma (expense f b k a fuel st == D.expect (a st.world.public_log) (charge_at f b k st (expense f b k a (fuel-1)))) =
  assert_norm (expense f b k a fuel st == (if fuel = 0 || alarm st then 0.0R else
    D.expect (a st.world.public_log) (charge_at f b k st (expense f b k a (fuel-1)))))

private let rec walk (f:X.functions) (b:N.limits) (k:N.kernel EP.local) (a:N.strategy) (fuel:nat)
  (st:T.state EP.local{T.invariant k st}) :
  Lemma (requires forall u act. T.invariant k u /\ not (alarm u) ==>
      D.probability (T.step b k u act) alarm <=. price f b u act)
    (ensures D.probability (T.run b k a fuel st) alarm <=. D.indicator alarm st +. expense f b k a fuel st)
    (decreases fuel) =
  if fuel = 0 then () else if alarm st then D.probability_bounds (T.run b k a fuel st) alarm else (
    let next = T.run b k a (fuel-1) in let cost = expense f b k a (fuel-1) in
    let follow = T.follow b k st next in
    let score choice = D.probability (follow choice) alarm in
    let bound = charge_at f b k st cost in
    let one (choice:option N.action) : Lemma (score choice <=. bound choice) =
      match choice with | None -> () | Some act ->
      let d = T.step b k st act in
      let score' (u:T.state EP.local) = D.probability (next u) alarm in
      let upper (u:T.state EP.local) = D.indicator alarm u +. cost u in
      let each (u:T.state EP.local) : Lemma (T.invariant k u ==> score' u <=. upper u) =
        if T.invariant k u then walk f b k a (fuel-1) u in
      FStar.Classical.forall_intro each;
      D.supported_mono d (fun u -> T.invariant k st ==> T.invariant k u) (fun u -> score' u <=. upper u);
      D.expect_mono d score' upper; D.expect_add d (D.indicator alarm) cost;
      D.expect_bind d next (D.indicator alarm);
      assert (D.probability d alarm <=. price f b st act) in
    FStar.Classical.forall_intro one;
    let choices = a st.world.public_log in D.supported_all choices (fun ch -> score ch <=. bound ch);
    calc (<=.) {
      D.probability (T.run b k a fuel st) alarm;
      == { T.unfold_run b k a fuel st } D.probability (D.bind choices follow) alarm;
      == { D.expect_bind choices follow (D.indicator alarm) } D.expect choices score;
      <=. { D.expect_mono choices score bound } D.expect choices bound;
      == { unfold_expense f b k a fuel st } expense f b k a fuel st;
    })

let security (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:E.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel EP.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements Domain.domain tail EP.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (a:N.strategy) :
  Lemma (let k = E.kernel keys bs f clock tail () in
    D.probability (T.experiment b k a) alarm <=. expense f.x b k a b.actions {T.past=[];world=N.initial b}) =
  let k = E.kernel keys bs f clock tail () in
  let each (u:T.state EP.local) (act:N.action) : Lemma (T.invariant k u /\ not (alarm u) ==>
    D.probability (T.step b k u act) alarm <=. price f.x b u act) =
    if T.invariant k u && not (alarm u) then turn keys bs f clock tail () b u act in
  FStar.Classical.forall_intro_2 each;
  walk f.x b k a b.actions {T.past=[];world=N.initial b}

let nomination (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:E.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel EP.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements Domain.domain tail EP.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (a:N.strategy) (j:nat) :
  Lemma (let k = E.kernel keys bs f clock tail () in let play = T.experiment b k a in
    D.probability play (O.alarm EP.project j) <=. N.auth_probability b k a +. expense f.x b k a b.actions {T.past=[];world=N.initial b}) =
  [@@FStar.Attributes.inline_let_vc] let k = E.kernel keys bs f clock tail () in
  [@@FStar.Attributes.inline_let_vc] let play = T.experiment b k a in
  [@@FStar.Attributes.inline_let_vc] let bad = T.bad #EP.local in
  [@@FStar.Attributes.inline_let_vc] let either (u:T.state EP.local) = bad u || alarm u in
  let one (u:T.state EP.local) : Lemma (D.indicator (O.alarm EP.project j) u <=. D.indicator either u) =
    Cut.alarm_exact u.past in
  FStar.Classical.forall_intro one;
  D.supported_all play (fun u -> D.indicator (O.alarm EP.project j) u <=. D.indicator either u);
  calc (<=.) {
    D.probability play (O.alarm EP.project j);
    <=. { D.expect_mono play (D.indicator (O.alarm EP.project j)) (D.indicator either) } D.probability play either;
    <=. { SSProve.Game.union_bound play bad alarm } D.probability play bad +. D.probability play alarm;
    <=. { T.authentication b k a; security keys bs f clock tail () b a }
      N.auth_probability b k a +. expense f.x b k a b.actions {T.past=[];world=N.initial b};
  }

module Joint = Atlas.KeySchedule.ActiveAppNominationJoint
module Save = Atlas.KeySchedule.ActiveAppAcceptanceCut
module Client = Atlas.KeySchedule.ActiveClientSession
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module CS = TLS13.Spec.StateMachine
module Hist = Atlas.KeySchedule.ActiveOriginBound

let guarded (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs)}) (f:E.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel EP.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements Domain.domain tail EP.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (v:N.kernel CS.connection_state{P.setup EP.project (E.kernel keys bs f clock tail ()) v})
  (b:N.limits) (a:N.strategy) (cap:nat{b.actions <= cap}) (j:nat) :
  Lemma (let k = E.kernel keys bs f clock tail () in let play = T.experiment b k a in
    D.probability play (Joint.excluded (O.policy EP.project) cap j) <=.
    N.auth_probability b k a +. expense f.x b k a b.actions {T.past=[];world=N.initial b}) =
  [@@FStar.Attributes.inline_let_vc] let k = E.kernel keys bs f clock tail () in
  [@@FStar.Attributes.inline_let_vc] let play = T.experiment b k a in
  Sel.initial pub (A.directory bs) clock time (E.rest keys bs f tail) f.policy f.x f.p256 ();
  Init.profile clock time pub k v;
  Atlas.KeySchedule.ActiveClassicalClientProjection.projection keys bs f clock tail ();
  Atlas.KeySchedule.ActiveClassicalFirstReport.histories k v b a;
  T.action_bound b k a;
  let short (st:T.state EP.local) : prop = FStar.List.Tot.length st.T.past <= b.actions in
  D.supported_conj play (Hist.client_history v) short;
  let left = D.indicator (Joint.excluded (O.policy EP.project) cap j) in
  let right = D.indicator (O.alarm EP.project j) in
  let each (st:T.state EP.local) : Lemma (requires Hist.client_history v st /\ short st) (ensures left st == right st) =
      match Save.frozen j st.past with | None -> () | Some _ ->
      let l = Joint.captures st.past in let ts = P.trace EP.project st.past in
      let one (e:Save.candidate) : Lemma (FStar.List.Tot.mem e l ==> O.tracked ts (snd e)) =
        if FStar.List.Tot.mem e l then (
          Joint.captured_first st.past e; let Some r = Cut.first (fst e) st.past in
          P.first EP.project (fst e) st.past; Client.first_steps v (fst e) ts;
          O.first v (fst e) ts (P.cut EP.project r) (snd e)) in
      FStar.Classical.forall_intro one; Joint.frozen_captured j st.past;
      Joint.for_all_mem (Joint.tracked_entry (O.policy EP.project st)) l in
  FStar.Classical.forall_intro (FStar.Classical.move_requires each);
  D.supported_mono play (fun st -> Hist.client_history v st /\ short st) (fun st -> left st == right st);
  calc (<=.) {
    D.probability play (Joint.excluded (O.policy EP.project) cap j);
    == { D.expect_supported_ext play left right } D.probability play (O.alarm EP.project j);
    <=. { nomination keys bs f clock tail () b a j }
      N.auth_probability b k a +. expense f.x b k a b.actions {T.past=[];world=N.initial b};
  }

module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Oracle = SSProve.Oracle
module Core = TLS.Core

private let twice (c x y z:real) : Lemma (requires x <=. y)
  (ensures c +. 2.0R *. (x +. z) <=. c +. 2.0R *. (y +. z)) = ()

private let origin (b:N.limits) : T.state EP.local = {T.past=[];world=N.initial b}

let application (#u:Type0) (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs)}) (f:E.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel EP.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements Domain.domain tail EP.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (v:N.kernel CS.connection_state{P.setup EP.project (E.kernel keys bs f clock tail ()) v})
  (b:N.limits) (r:Test.reduction u{Test.certified r /\ b.actions <= r.reveals}) (j:nat) (prefix:Oracle.code Core.request Core.response Joint.view)
  (law:D.dist (Joint.boundary EP.local)) :
  Lemma (requires D.supported law (Joint.monitored (O.policy EP.project) j) /\
    D.equivalent (D.map fst law) (T.experiment b (E.kernel keys bs f clock tail ()) r.adversary.act) /\
    D.equivalent (D.map snd law) (SSProve.Stopped.run prefix (Atlas.KeySchedule.Plan.checked_handler r.pr r.parse r.dh) TLS.Components.initial) /\
    Oracle.bind r.before r.after == Oracle.bind prefix (Joint.finish r.adversary))
    (ensures (let k = E.kernel keys bs f clock tail () in let a = r.adversary in let play = T.experiment b k a.act in
      SSProve.Game.gap_le (Index.part play a false j) (Index.part play a true j)
        (Test.cost r +. 2.0R *. (N.auth_probability b k a.act +. expense f.x b k a.act b.actions (origin b) +.
          D.expect law (Joint.residual (O.policy EP.project) r.reveals a j))))) =
  [@@FStar.Attributes.inline_let_vc] let k = E.kernel keys bs f clock tail () in
  [@@FStar.Attributes.inline_let_vc] let a = r.adversary in
  [@@FStar.Attributes.inline_let_vc] let play = T.experiment b k a.act in
  [@@FStar.Attributes.inline_let_vc] let track = O.policy EP.project in
  [@@FStar.Attributes.inline_let_vc] let tr = Joint.trace track r.reveals a j law in
  Joint.charged_simulation track r j prefix play law; Test.on_trace play j r tr;
  calc (<=.) {
    Test.charge r tr;
    == { assert (Test.charge r tr == Test.cost r +. 2.0R *. D.probability tr.law tr.bad) by (FStar.Tactics.trefl ()) }
       Test.cost r +. 2.0R *. D.probability tr.law tr.bad;
    == { Joint.exception_mass track r.reveals a j law play } Test.cost r +. 2.0R *. (D.probability play (Joint.excluded track r.reveals j) +. D.expect law (Joint.residual track r.reveals a j));
    <=. { guarded keys bs f clock tail () v b a.act r.reveals j;
      twice (Test.cost r) (D.probability play (Joint.excluded track r.reveals j))
        (N.auth_probability b k a.act +. expense f.x b k a.act b.actions (origin b))
        (D.expect law (Joint.residual track r.reveals a j)) } Test.cost r +. 2.0R *.
      (N.auth_probability b k a.act +. expense f.x b k a.act b.actions (origin b) +. D.expect law (Joint.residual track r.reveals a j));
  }
