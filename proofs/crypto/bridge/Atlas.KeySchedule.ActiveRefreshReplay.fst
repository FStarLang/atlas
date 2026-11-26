module Atlas.KeySchedule.ActiveRefreshReplay

open FStar.Real
module A = Atlas.KeySchedule.ActiveReportHandle
module P = Atlas.KeySchedule.ActiveHandleNonce
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Sel = Atlas.KeySchedule.ActiveServerSelection
module Hy = Atlas.KeySchedule.ActiveHybridStep
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module F = Atlas.KeySchedule.ActiveRefreshProgram
module R = Atlas.KeySchedule.RandomTrace
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module CP = Atlas.KeySchedule.Checkpoints
module Sem = TLS13.Wire.Semantics
module Reach = TLS13.Spec.StateMachine.Reachability
module Link = TLS13.ConnectionState.ServerHelloSelectionLink
module Seq = FStar.Seq
module D = SSProve.Distribution
module L = FStar.List.Tot
module Enc = Atlas.KeySchedule.Encoding

private let linked (st:CS.connection_state) (h:I.handle)
  : Lemma (requires Reach.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
      A.address st.cs_model.model_handshake == Some h)
    (ensures (let hs = st.cs_model.model_handshake in Some? hs.hs_server_selection /\
      P.nonce h == Some (Some?.v hs.hs_server_selection).server_random)) =
  let hs = st.cs_model.model_handshake in
  let sh = Some?.v hs.hs_server_hello in let ch = Some?.v hs.hs_client_hello in
  Link.lemma_consistent_server_hello_selection_link st;
  let sel = Some?.v hs.hs_server_selection in
  Atlas.KeySchedule.ActiveServerOffer.reachable st;
  TLS13.Wire.Spec.lemma_serverHello_representable sh;
  assert (Some? (CS.server_hello_kex sh));
  CP.representable_server sh;
  P.recover hs ch sh h;
  Seq.lemma_eq_elim (Some?.v (Sem.serverHello_random sh)) sel.server_random

private let transition (id sk:B.bytes) (s:H.step{H.valid id sk s})
  (h:I.handle) (d:F.draw)
  : Lemma (requires s.after.cs_model.model_config.config_role == CS.ServerEndpoint /\
      Reach.connection_state_consistent s.after /\ A.address s.after.cs_model.model_handshake == Some h /\
      (match s.action with | H.Flight _ p _ -> d == Some p | _ -> False))
    (ensures Some? d /\ P.nonce h == Some (Seq.slice (Some?.v d) 0 32)) =
  linked s.after h;
  match s.action with
  | H.Flight _ p _ ->
    assert (s.before.cs_model.model_handshake.hs_server_selection == None);
    assert (BH.selected_material_from_payload s.after p)
  | _ -> false_elim ()

let issued (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel) (av cap:nat) (d:F.draw) =
  A.address (Mixed.issue src fuel x av cap d).local'.conn.cs_model.model_handshake

let observed (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel) (av cap:nat) (d:F.draw) (h:I.handle)
  : Lemma (requires issued src fuel x av cap d == Some h)
    (ensures Some? d /\ P.nonce h == Some (Seq.slice (Some?.v d) 0 32)) =
  let q = Mixed.issue src fuel x av cap d in
  let id = src.cred.identity in let sk = src.cred.scalar in
  match Stop.reason x.conn d with
  | Some _ ->
    Link.lemma_consistent_server_hello_none_pre_send x.conn;
    assert (q.local'.conn == x.conn);
    false_elim ()
  | None ->
    let Some p = d in
    let s = if BH.uses_hybrid_flight x.conn then Hy.step x.conn id sk p cap
      else Sel.step x.conn id sk d cap in
    Mixed.actual src fuel x av cap s;
    (match s.H.action with
     | H.Flight _ v out ->
       assert (v == p /\ s.H.after == q.local'.conn);
       transition id sk s h d
     | H.StoppedRefresh reason e ->
       (match reason with | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision -> false_elim ())
     | _ -> false_elim ())

let overlap (prior:list I.handle) (r:option I.handle) = match r with | None -> false | Some h -> L.mem h prior

let test (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel) (av cap:nat) (prior:list I.handle) :
  GTot (f:(F.draw -> Tot bool){forall d. f d == overlap prior (issued src fuel x av cap d)}) =
  let table = Atlas.KeySchedule.Finite.tabulate 128 (fun bs -> if L.length bs = 128 then
    overlap prior (issued src fuel x av cap (Some (Enc.to_bytes bs))) else false) false in
  let no = overlap prior (issued src fuel x av cap None) in
  let f (d:F.draw) = match d with | Some v -> table (Enc.from_bytes v) | None -> no in
  introduce forall d. f d == overlap prior (issued src fuel x av cap d) with
    (match d with | Some v -> Enc.bytes_inverse v | None -> ());
  f

let security (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel) (av cap:nat) (prior:list I.handle)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:R.trace)
  : Lemma (D.probability #(option (B.bytes_of_len 128)) (rng history 128) (test src fuel x av cap prior) <=.
    of_int (L.length prior) *. SSProve.Word.point_mass 256) =
  let f = test src fuel x av cap prior in
  (match issued src fuel x av cap None with | Some h -> observed src fuel x av cap None h | None -> ());
  let one (p:B.bytes_of_len 128) : Lemma (f (Some p) ==>
      (exists h. L.memP h prior /\ P.nonce h == Some (Seq.slice p 0 32))) =
    match issued src fuel x av cap (Some p) with
    | None -> ()
    | Some h -> if f (Some p) then (
      observed src fuel x av cap (Some p) h;
      introduce exists v. L.memP v prior /\ P.nonce v == Some (Seq.slice p 0 32) with h and ()) in
  FStar.Classical.forall_intro one;
  P.bound rng policy history prior (test src fuel x av cap prior)

module Receipts = Atlas.KeySchedule.ActiveHelloReceipt
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake

let reports (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel)
  (sid:N.sid) (cell:N.cell CS.connection_state{cell.side == N.Server /\ cell.local == x.conn})
  (input:B.bytes) (cap work:nat) (past:list FC.tick) (d:F.draw)
  : Lemma (let av = B.length input in let q = Mixed.issue src fuel x av cap d in
    let projected = Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q in
    let tick = Cut.Ran sid cell input cap work projected in
    test src fuel x av cap (Receipts.handles past) d ==
      (match Receipts.emitted tick with
       | Some r -> L.mem r.handle (Receipts.handles past) | None -> false)) =
  Link.lemma_consistent_server_hello_none_pre_send x.conn;
  assert (A.address x.conn.cs_model.model_handshake == None);
  let av = B.length input in let hs = Receipts.handles past in
  let q = Mixed.issue src fuel x av cap d in
  let projected = Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q in
  let tick = Cut.Ran sid cell input cap work projected in
  assert (projected.local' == q.local'.conn);
  let f = test src fuel x av cap hs in
  assert (f d == overlap hs (issued src fuel x av cap d));
  match issued src fuel x av cap d with
  | None -> assert (Receipts.emitted tick == None)
  | Some h -> assert (Receipts.emitted tick == Some {Receipts.handle=h;side=N.Server;sid})

private let budget (p x y k:real) : Lemma
  (requires p <=. x *. k /\ x <=. y /\ 0.0R <=. k) (ensures p <=. y *. k) = ()

private let repeat_at (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel)
  (sid:N.sid) (cell:N.cell CS.connection_state{cell.side == N.Server /\ cell.local == x.conn})
  (input:B.bytes) (cap work:nat) (past:list FC.tick) (d:F.draw)
  : Lemma (let q = Mixed.issue src fuel x (B.length input) cap d in
    let t = Cut.Ran sid cell input cap work (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q) in
    Receipts.repeated t past == test src fuel x (B.length input) cap (Receipts.handles past) d) =
  reports src fuel x sid cell input cap work past d;
  let q = Mixed.issue src fuel x (B.length input) cap d in
  let t = Cut.Ran sid cell input cap work (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q) in
  match Receipts.emitted t with | None -> () | Some r -> assert (r.side == N.Server)

let at_tick (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel) (av cap:nat)
  (past:list FC.tick) (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:R.trace)
  : Lemma (D.probability #(option (B.bytes_of_len 128)) (rng history 128)
      (test src fuel x av cap (Receipts.handles past)) <=.
      of_int (L.length past) *. SSProve.Word.point_mass 256) =
  security src fuel x av cap (Receipts.handles past) rng policy history;
  SSProve.Word.point_mass_bounds 256;
  assert (L.length (Receipts.handles past) <= L.length past);
  budget (D.probability #(option (B.bytes_of_len 128)) (rng history 128)
    (test src fuel x av cap (Receipts.handles past))) (of_int (L.length (Receipts.handles past)))
    (of_int (L.length past)) (SSProve.Word.point_mass 256)

module BR = Atlas.KeySchedule.ActiveBufferedRefresh
module Proj = Atlas.KeySchedule.ActiveTraceProjection

private let sample_score (#a:Type0) (run:F.draw -> Tot a) (bad:a -> Tot bool)
  (event:F.draw -> Tot bool) (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:R.trace)
  : Lemma (requires forall d. bad (run d) == event d)
    (ensures D.probability #a (F.draw_law #a run rng policy history) bad ==
      D.probability #(option (B.bytes_of_len 128)) (rng history 128) event) =
  let law = F.draw_law #a run rng policy history in
  assert (law == D.map #(option (B.bytes_of_len 128)) #a run (rng history 128));
  D.expect_map_as #(option (B.bytes_of_len 128)) #a (rng history 128) run
    (D.indicator #a bad) (D.indicator #(option (B.bytes_of_len 128)) event)

let sampled_alarm (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel)
  (sid:N.sid) (cell:N.cell CS.connection_state{cell.side == N.Server /\ cell.local == x.conn})
  (input:B.bytes) (cap:nat) (past:list FC.tick{not (Receipts.alarm past)})
  (run:(F.draw -> Tot (BR.result (B.length input) cap)){forall d. run d == Mixed.issue src fuel x (B.length input) cap d})
  (bad:BR.result (B.length input) cap -> Tot bool)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:R.trace)
  : Lemma (requires forall d. bad (run d) == Receipts.alarm
      (Cut.Ran sid cell input cap fuel (Proj.quantum E.project (run d))::past))
    (ensures D.probability #(BR.result (B.length input) cap)
      (F.draw_law #(BR.result (B.length input) cap) run rng policy history) bad <=.
      of_int (L.length past) *. SSProve.Word.point_mass 256) =
  let event = test src fuel x (B.length input) cap (Receipts.handles past) in
  let one (d:F.draw) : Lemma (bad (run d) == event d) =
    reports src fuel x sid cell input cap fuel past d;
    let t = Cut.Ran sid cell input cap fuel (Proj.quantum E.project (run d)) in
    match Receipts.emitted t with
    | Some v -> assert (v.side == N.Server)
    | None -> () in
  FStar.Classical.forall_intro one;
  sample_score #(BR.result (B.length input) cap) run bad
    (test src fuel x (B.length input) cap (Receipts.handles past)) rng policy history;
  at_tick src fuel x (B.length input) cap past rng policy history

module T = Atlas.KeySchedule.ActiveChronology
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss
module G = Atlas.KeySchedule.ActiveGhostScore

let alarm (st:T.state E.local) = Receipts.alarm (Proj.trace E.project st.past)

let quiet () : Lemma (Loss.quiet_frame alarm) =
  introduce forall (st u:T.state E.local) leak. u.past == Cut.Quiet leak::st.past ==> alarm u == alarm st
  with ()

let client (k:N.kernel E.local) (st:T.state E.local)
  (i:N.sid) (c:N.cell E.local{c.side == N.Client /\ st.world.at i == Some c /\ c.live})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left})
  (fuel:nat{fuel <= st.world.work_left}) (a:N.action) (q:N.quantum E.local c.side n cap)
  : Lemma (alarm (T.driven k st i c n cap fuel a q) == alarm st) =
  let t = Proj.tick E.project (Cut.Ran i c (B.take n c.pending) cap fuel q) in
  match Receipts.emitted t with | None -> () | Some v -> assert (v.side == N.Client)

private let push (#u #v:Type0) (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:R.trace)
  (run:F.draw -> Tot u) (finish:u -> D.dist v) (bad:v -> GTot bool) (e:F.draw -> Tot bool)
  : Lemma (requires forall d. G.probability (finish (run d)) bad == D.indicator #(option (B.bytes_of_len 128)) e d)
    (ensures G.probability (D.bind #u #v (F.draw_law #u run rng policy history) finish) bad ==
      D.probability #(option (B.bytes_of_len 128)) (rng history 128) e) =
  let base = rng history 128 in let d = F.draw_law #u run rng policy history in
  let score (q:u) : GTot real = G.probability (finish q) bad in
  let f (x:option (B.bytes_of_len 128)) : GTot real = G.expect #u (D.Return (run x)) score in
  D.supported_all base (fun x -> f x == D.indicator #(option (B.bytes_of_len 128)) e x);
  G.agrees #(option (B.bytes_of_len 128)) base f (D.indicator #(option (B.bytes_of_len 128)) e);
  G.bind #(option (B.bytes_of_len 128)) #u base (fun x -> D.Return (run x)) score;
  assert (d == D.map #(option (B.bytes_of_len 128)) #u run base);
  assert (G.expect #u d score == G.expect #(option (B.bytes_of_len 128)) base f);
  G.bind #u #v d finish (G.indicator bad)

let refresh (k:N.kernel E.local) (st:T.state E.local{not (alarm st)})
  (src:Auth.source) (fuel:pos) (x:Mixed.endpoint src fuel) (work:nat{work <= st.world.work_left})
  (i:N.sid) (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server /\ c.local == x})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left}) (a:N.action)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:R.trace)
  (run:(F.draw -> Tot (BR.result n cap)){forall d. run d == Mixed.issue src fuel x n cap d})
  : Lemma (let d = F.draw_law #(BR.result n cap) run rng policy history in
    G.probability (D.bind #(BR.result n cap) #(T.state E.local) d (T.drive_result k st i c n cap work a)) alarm <=.
      of_int (L.length st.past) *. SSProve.Word.point_mass 256) =
  let past = Proj.trace E.project st.past in let input = B.take n c.pending in
  let finish = T.drive_result k st i c n cap work a in
  let score (q:BR.result n cap) = G.probability (finish q) alarm in
  let event = test src fuel x n cap (Receipts.handles past) in
  assert (B.length input == n);
  let one (v:F.draw) : Lemma (score (run v) == D.indicator event v) =
    repeat_at src fuel x i (Proj.cell E.project c) input cap work past v;
    let u = T.driven k st i c n cap work a (run v) in
    let t = Cut.Ran i (Proj.cell E.project c) input cap work (Proj.quantum E.project (run v)) in
    assert (run v == Mixed.issue src fuel x (B.length input) cap v);
    assert (Proj.trace E.project u.past == t::past);
    assert (Receipts.repeated t past == event v);
    assert (alarm u == event v) in
  FStar.Classical.forall_intro one;
  push #(BR.result n cap) #(T.state E.local) rng policy history run finish alarm
    (test src fuel x n cap (Receipts.handles past));
  Proj.logs E.project st.past;
  at_tick src fuel x n cap past rng policy history

private let unchanged (#s #u:Type0) (d:D.dist s) (finish:s -> D.dist u) (bad:u -> GTot bool)
  : Lemma (requires D.supported d (fun q -> D.supported (finish q) (fun x -> not (bad x))))
    (ensures G.probability (D.bind d finish) bad <=. 0.0R) =
  let out = D.bind d finish in
  D.supported_bind d finish (fun x -> not (bad x));
  D.supported_mono out (fun x -> not (bad x)) (fun x -> G.indicator bad x <=. 0.0R);
  G.upper out (G.indicator bad) 0.0R

private let client_bound (k:N.kernel E.local) (st:T.state E.local{not (alarm st)})
  (i:N.sid) (c:N.cell E.local{c.side == N.Client /\ st.world.at i == Some c /\ c.live})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left})
  (fuel:nat{fuel <= st.world.work_left}) (a:N.action)
  : Lemma (let d = k.drive c.side c.local st.world.rng (B.take n c.pending) cap fuel in
    G.probability (D.bind #(N.quantum E.local c.side n cap) #(T.state E.local) d
      (T.drive_result k st i c n cap fuel a)) alarm <=. of_int (L.length st.past) *. SSProve.Word.point_mass 256) =
  let d = k.drive c.side c.local st.world.rng (B.take n c.pending) cap fuel in
  let finish = T.drive_result k st i c n cap fuel a in
  let one (q:N.quantum E.local c.side n cap) : Lemma (D.supported (finish q) (fun u -> not (alarm u))) =
    client k st i c n cap fuel a q in
  FStar.Classical.forall_intro one;
  D.supported_all #(N.quantum E.local c.side n cap) d (fun q -> D.supported (finish q) (fun u -> not (alarm u)));
  unchanged #(N.quantum E.local c.side n cap) #(T.state E.local) d finish alarm;
  SSProve.Word.point_mass_bounds 256;
  budget (G.probability (D.bind #(N.quantum E.local c.side n cap) #(T.state E.local) d finish) alarm)
    0.0R (of_int (L.length st.past)) (SSProve.Word.point_mass 256)

let scheduler (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  : Lemma (requires forall st i offered cap (c:N.cell E.local). c.side == N.Server ==>
     Loss.at_drive b k alarm (SSProve.Word.point_mass 256) st i offered cap c)
    (ensures G.probability (T.experiment b k a) alarm <=.
      of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256) =
  let p = SSProve.Word.point_mass 256 in
  introduce forall (st:T.state E.local) i offered cap (c:N.cell E.local).
    Loss.at_drive b k alarm p st i offered cap c
  with (
    match c.side with | N.Server -> () | N.Client ->
    if T.invariant k st && not (alarm st) && L.length st.past < b.actions &&
      st.world.at i == Some c && c.live && cap <= st.world.output_left && st.world.work_left > 0 then
      client_bound k st i c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left)
        (N.Drive i offered cap));
  SSProve.Word.point_mass_bounds 256;
  quiet ();
  Loss.lift_drives b k alarm p;
  Loss.security b k a alarm p
