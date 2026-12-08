module Atlas.KeySchedule.ActiveStartupReplay

open FStar.Real
module CP = Atlas.KeySchedule.ActiveClientPrediction
module Start = Atlas.KeySchedule.ActiveClientStart
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module FC = Atlas.KeySchedule.ActiveFinishedCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module G = Atlas.KeySchedule.ActiveGhostScore
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Q = TLS13.Impl.ConnectionState.Queries
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot

let started (t:FC.tick) : GTot (option CP.nonce) =
  match t with
  | Cut.Quiet _ -> None
  | Cut.Ran _ c _ _ _ q ->
    match c.side,c.local.cs_model.model_handshake.hs_start,q.local'.cs_model.model_handshake.hs_start with
    | N.Client,None,Some s -> Some s.CS.start_client_random
    | _ -> None

let rec predicted (ts:list FC.tick) : GTot bool =
  match ts with | [] -> false | t::past -> CP.hit (CP.prior past) (started t) || predicted past

let alarm (st:T.state E.local) = predicted (P.trace E.project st.past)

let rec persists (later older:list FC.tick) : Lemma
  (predicted older ==> predicted (L.append later older)) (decreases later) =
  match later with | [] -> () | _::tail -> persists tail older

let reverse_order (later between older:list FC.tick) (client server:FC.tick)
  (nonce:CP.nonce{started client == Some nonce /\ CP.candidate server == Some nonce})
  : Lemma (predicted (L.append later (client::L.append between (server::older)))) =
  CP.contains between older server nonce;
  persists later (client::L.append between (server::older))

private let buffered_law (fuel:pos) (x:E.local{x.pc == E.Client (K.Tick fuel) /\ E.synchronized x /\
  Reach.connection_state_consistent x.conn /\ Q.client_start_ready x.conn /\ not TLS13.KEX.client_offers_hybrid})
  (policy:R.failure_policy) (pub:N.rng_history) (f:X.functions) (p:Hello.p256_public_function) (n cap:nat)
  : Lemma (E.client_start x policy pub f p n cap ==
    D.map #(CP.result n cap) #(N.quantum E.local N.Client n cap) (E.retain x #n #cap)
      (Start.run policy pub f p x.conn fuel n cap)) =
  let E.Client (K.Tick actual) = x.pc in
  let d = E.client_start x policy pub f p n cap in
  assert (actual == fuel)

#push-options "--z3rlimit 40"
let startup (k:N.kernel E.local) (st:T.state E.local{not (alarm st)})
  (fuel:pos) (x:E.local{x.pc == E.Client (K.Tick fuel) /\ E.synchronized x /\ Reach.connection_state_consistent x.conn /\
    Q.client_start_ready x.conn /\ x.conn.cs_model.model_handshake.hs_start == None /\ not TLS13.KEX.client_offers_hybrid})
  (work:nat{work <= st.world.work_left}) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Client /\ c.local == x})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left}) (a:N.action)
  (f:X.functions) (p:Hello.p256_public_function)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace)
  : Lemma (let d = E.client_start x policy (RT.public_history h) f p n cap in
    G.probability (D.bind #(N.quantum E.local N.Client n cap) #(T.state E.local) d (T.drive_result k st i c n cap work a)) alarm <=.
      of_int (L.length st.past) *. SSProve.Word.point_mass 256) =
  assert (B.length (B.take n c.pending) == n);
  let past = P.trace E.project st.past in
  let ds = Start.run policy (RT.public_history h) f p x.conn fuel n cap in
  let finish = T.drive_result k st i c n cap work a in
  let score (q:N.quantum E.local N.Client n cap) = G.probability (finish q) alarm in
  let event = CP.matches #n #cap (CP.prior past) in
  let leaf (r:CP.result n cap) = G.expect (D.Return (E.retain x r)) score in
  let one (r:CP.result n cap) : Lemma (leaf r == D.indicator event r) =
    let q = E.retain x r in let u = T.driven k st i c n cap work a q in
    let t = Cut.Ran i (P.cell E.project c) (B.take n c.pending) cap work (P.quantum E.project q) in
    assert (P.trace E.project u.past == t::past);
    match (snd r).local'.cs_model.model_handshake.hs_start with | None | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_all ds (fun r -> leaf r == D.indicator event r);
  G.agrees ds leaf (D.indicator event);
  G.bind #(CP.result n cap) #(N.quantum E.local N.Client n cap) ds (fun r -> D.Return (E.retain x r)) score;
  let d = E.client_start x policy (RT.public_history h) f p n cap in
  buffered_law fuel x policy (RT.public_history h) f p n cap;
  assert (d == D.map #(CP.result n cap) #(N.quantum E.local N.Client n cap) (E.retain x #n #cap) ds);
  assert (G.expect #(N.quantum E.local N.Client n cap) d score == G.expect #(CP.result n cap) ds leaf);
  G.bind #(N.quantum E.local N.Client n cap) #(T.state E.local) d finish (G.indicator alarm);
  assert (G.probability (D.bind #(N.quantum E.local N.Client n cap) #(T.state E.local) d finish) alarm ==
    D.probability #(CP.result n cap) ds event);
  CP.native x.conn f p fuel n cap rng policy h past;
  D.expect_ext #(CP.result n cap) ds (D.indicator event) (D.indicator #(CP.result n cap) (CP.matches #n #cap (CP.prior past)));
  assert (D.probability #(CP.result n cap) ds event <=. of_int (L.length past) *. SSProve.Word.point_mass 256);
  P.logs E.project st.past

module Loss = Atlas.KeySchedule.ActiveSchedulerLoss
module W = SSProve.Word
#pop-options

let frame (side:N.role) (x:E.local) (#n #cap:nat) (q:N.quantum E.local side n cap) =
  side == N.Server \/ Some? x.conn.cs_model.model_handshake.hs_start \/ q.local'.conn.cs_model.model_handshake.hs_start == None

let ready (fuel:pos) (x:E.local) =
  x.pc == E.Client (K.Tick fuel) /\ E.synchronized x /\ Reach.connection_state_consistent x.conn /\
    Q.client_start_ready x.conn /\ x.conn.cs_model.model_handshake.hs_start == None /\ not TLS13.KEX.client_offers_hybrid

let dispatch (k:N.kernel E.local) (side:N.role) (x:E.local) (pub:N.rng_history) (input:B.bytes) (cap work:nat) =
  let d = k.drive side x pub input cap work in
  D.supported d (frame side x) \/ (side == N.Client /\
    (exists (fuel:pos) (ep:E.local{ready fuel ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace).
      x == ep /\ RT.public_history h == pub /\ d == E.client_start ep policy pub f p (B.length input) cap))

private let nonnegative (n:nat) (p:real{0.0R <=. p}) : Lemma (0.0R <=. of_int n *. p) = ()

private let step_bound (k:N.kernel E.local) (st:T.state E.local{not (alarm st)})
  (i:N.sid) (c:N.cell E.local{st.world.at i == Some c /\ c.live})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left})
  (work:nat{work <= st.world.work_left}) (a:N.action)
  : Lemma (requires dispatch k c.side c.local st.world.rng (B.take n c.pending) cap work)
    (ensures (let d = k.drive c.side c.local st.world.rng (B.take n c.pending) cap work in
      G.probability (D.bind d (T.drive_result k st i c n cap work a)) alarm <=. of_int (L.length st.past) *. W.point_mass 256)) =
  let input = B.take n c.pending in let pub = st.world.rng in
  assert (B.length input == n);
  let d = k.drive c.side c.local pub input cap work in let finish = T.drive_result k st i c n cap work a in
  if D.supported d (frame c.side c.local) then (
    let clean (u:T.state E.local) : prop = not (alarm u) in
    let one (q:N.quantum E.local c.side n cap) : Lemma (frame c.side c.local q ==> D.supported (finish q) clean) =
      if frame c.side c.local q then (
        let t = P.tick E.project (Cut.Ran i c input cap work q) in
        assert (started t == None);
        assert (clean (T.driven k st i c n cap work a q))) in
    FStar.Classical.forall_intro one;
    D.supported_mono d (frame c.side c.local) (fun q -> D.supported (finish q) clean);
    D.supported_bind d finish clean;
    let out = D.bind d finish in
    D.supported_mono out clean (fun u -> G.indicator alarm u <=. 0.0R);
    G.upper out (G.indicator alarm) 0.0R;
    W.point_mass_bounds 256;
    nonnegative (L.length st.past) (W.point_mass 256))
  else (
    assert (c.side == N.Client);
    eliminate exists (fuel:pos) (ep:E.local{ready fuel ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace).
      c.local == ep /\ RT.public_history h == pub /\ d == E.client_start ep policy pub f p (B.length input) cap
    with (startup k st fuel ep work i c n cap a f p rng policy h))

let security (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  : Lemma (requires forall (st:T.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    T.invariant k st /\ L.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
      cap <= st.world.output_left /\ st.world.work_left > 0 ==>
      dispatch k c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    (ensures G.probability (T.experiment b k a) alarm <=. of_int (Loss.pairs 0 b.actions) *. W.point_mass 256) =
  introduce forall (st:T.state E.local) i offered cap (c:N.cell E.local).
    Loss.at_drive b k alarm (W.point_mass 256) st i offered cap c
  with (
    if T.invariant k st && not (alarm st) && L.length st.past < b.actions &&
      st.world.at i == Some c && c.live && cap <= st.world.output_left && st.world.work_left > 0 then
      step_bound k st i c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left) (N.Drive i offered cap));
  introduce forall (st u:T.state E.local) leak. u.past == Cut.Quiet leak::st.past ==> alarm u == alarm st with ();
  W.point_mass_bounds 256;
  Loss.lift_drives b k alarm (W.point_mass 256);
  Loss.security b k a alarm (W.point_mass 256)

(* ---- The startup replay bound for the client startup of either build. ---- *)

module StartOffer = Atlas.KeySchedule.ActiveClientStartOffer

#push-options "--z3rlimit 40"
let offer_startup (k:N.kernel E.local) (st:T.state E.local{not (alarm st)})
  (fuel:pos) (x:E.local{x.pc == E.Client (K.Tick fuel) /\ E.synchronized x /\ Reach.connection_state_consistent x.conn /\
    Q.client_start_ready x.conn /\ x.conn.cs_model.model_handshake.hs_start == None})
  (work:nat{work <= st.world.work_left}) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Client /\ c.local == x})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left}) (a:N.action)
  (f:X.functions) (p:Hello.p256_public_function)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace)
  : Lemma (let d = E.offer_client_start x policy (RT.public_history h) f p n cap in
    G.probability (D.bind #(N.quantum E.local N.Client n cap) #(T.state E.local) d (T.drive_result k st i c n cap work a)) alarm <=.
      of_int (L.length st.past) *. W.point_mass 256) =
  assert (B.length (B.take n c.pending) == n);
  let past = P.trace E.project st.past in
  let ds = StartOffer.run policy (RT.public_history h) f p x.conn fuel n cap in
  let finish = T.drive_result k st i c n cap work a in
  let score (q:N.quantum E.local N.Client n cap) = G.probability (finish q) alarm in
  let event = CP.matches #n #cap (CP.prior past) in
  let leaf (r:CP.result n cap) = G.expect (D.Return (E.retain x r)) score in
  let one (r:CP.result n cap) : Lemma (leaf r == D.indicator event r) =
    let q = E.retain x r in let u = T.driven k st i c n cap work a q in
    let t = Cut.Ran i (P.cell E.project c) (B.take n c.pending) cap work (P.quantum E.project q) in
    assert (P.trace E.project u.past == t::past);
    match (snd r).local'.cs_model.model_handshake.hs_start with | None | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_all ds (fun r -> leaf r == D.indicator event r);
  G.agrees ds leaf (D.indicator event);
  G.bind #(CP.result n cap) #(N.quantum E.local N.Client n cap) ds (fun r -> D.Return (E.retain x r)) score;
  let d = E.offer_client_start x policy (RT.public_history h) f p n cap in
  assert (d == D.map #(CP.result n cap) #(N.quantum E.local N.Client n cap) (E.retain x #n #cap) ds);
  assert (G.expect #(N.quantum E.local N.Client n cap) d score == G.expect #(CP.result n cap) ds leaf);
  G.bind #(N.quantum E.local N.Client n cap) #(T.state E.local) d finish (G.indicator alarm);
  assert (G.probability (D.bind #(N.quantum E.local N.Client n cap) #(T.state E.local) d finish) alarm ==
    D.probability #(CP.result n cap) ds event);
  CP.offer_native x.conn f p fuel n cap rng policy h past;
  D.expect_ext #(CP.result n cap) ds (D.indicator event) (D.indicator #(CP.result n cap) (CP.matches #n #cap (CP.prior past)));
  assert (D.probability #(CP.result n cap) ds event <=. of_int (L.length past) *. W.point_mass 256);
  P.logs E.project st.past
#pop-options

let offer_ready (fuel:pos) (x:E.local) =
  x.pc == E.Client (K.Tick fuel) /\ E.synchronized x /\ Reach.connection_state_consistent x.conn /\
    Q.client_start_ready x.conn /\ x.conn.cs_model.model_handshake.hs_start == None

let offer_dispatch (k:N.kernel E.local) (side:N.role) (x:E.local) (pub:N.rng_history) (input:B.bytes) (cap work:nat) =
  let d = k.drive side x pub input cap work in
  D.supported d (frame side x) \/ (side == N.Client /\
    (exists (fuel:pos) (ep:E.local{offer_ready fuel ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace).
      x == ep /\ RT.public_history h == pub /\ d == E.offer_client_start ep policy pub f p (B.length input) cap))

private let offer_step_bound (k:N.kernel E.local) (st:T.state E.local{not (alarm st)})
  (i:N.sid) (c:N.cell E.local{st.world.at i == Some c /\ c.live})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left})
  (work:nat{work <= st.world.work_left}) (a:N.action)
  : Lemma (requires offer_dispatch k c.side c.local st.world.rng (B.take n c.pending) cap work)
    (ensures (let d = k.drive c.side c.local st.world.rng (B.take n c.pending) cap work in
      G.probability (D.bind d (T.drive_result k st i c n cap work a)) alarm <=. of_int (L.length st.past) *. W.point_mass 256)) =
  let input = B.take n c.pending in let pub = st.world.rng in
  assert (B.length input == n);
  let d = k.drive c.side c.local pub input cap work in let finish = T.drive_result k st i c n cap work a in
  if D.supported d (frame c.side c.local) then (
    let clean (u:T.state E.local) : prop = not (alarm u) in
    let one (q:N.quantum E.local c.side n cap) : Lemma (frame c.side c.local q ==> D.supported (finish q) clean) =
      if frame c.side c.local q then (
        let t = P.tick E.project (Cut.Ran i c input cap work q) in
        assert (started t == None);
        assert (clean (T.driven k st i c n cap work a q))) in
    FStar.Classical.forall_intro one;
    D.supported_mono d (frame c.side c.local) (fun q -> D.supported (finish q) clean);
    D.supported_bind d finish clean;
    let out = D.bind d finish in
    D.supported_mono out clean (fun u -> G.indicator alarm u <=. 0.0R);
    G.upper out (G.indicator alarm) 0.0R;
    W.point_mass_bounds 256;
    nonnegative (L.length st.past) (W.point_mass 256))
  else (
    assert (c.side == N.Client);
    eliminate exists (fuel:pos) (ep:E.local{offer_ready fuel ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace).
      c.local == ep /\ RT.public_history h == pub /\ d == E.offer_client_start ep policy pub f p (B.length input) cap
    with (offer_startup k st fuel ep work i c n cap a f p rng policy h))

let offer_security (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  : Lemma (requires forall (st:T.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    T.invariant k st /\ L.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
      cap <= st.world.output_left /\ st.world.work_left > 0 ==>
      offer_dispatch k c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    (ensures G.probability (T.experiment b k a) alarm <=. of_int (Loss.pairs 0 b.actions) *. W.point_mass 256) =
  introduce forall (st:T.state E.local) i offered cap (c:N.cell E.local).
    Loss.at_drive b k alarm (W.point_mass 256) st i offered cap c
  with (
    if T.invariant k st && not (alarm st) && L.length st.past < b.actions &&
      st.world.at i == Some c && c.live && cap <= st.world.output_left && st.world.work_left > 0 then
      offer_step_bound k st i c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left) (N.Drive i offered cap));
  introduce forall (st u:T.state E.local) leak. u.past == Cut.Quiet leak::st.past ==> alarm u == alarm st with ();
  W.point_mass_bounds 256;
  Loss.lift_drives b k alarm (W.point_mass 256);
  Loss.security b k a alarm (W.point_mass 256)

let offer_ready_classical (fuel:pos) (x:E.local) : Lemma (ready fuel x ==> offer_ready fuel x) = ()

let offer_dispatch_classical (k:N.kernel E.local) (side:N.role) (x:E.local) (pub:N.rng_history) (input:B.bytes) (cap work:nat)
  : Lemma (requires dispatch k side x pub input cap work) (ensures offer_dispatch k side x pub input cap work) =
  let d = k.drive side x pub input cap work in
  if not (D.supported d (frame side x)) then
    eliminate exists (fuel:pos) (ep:E.local{ready fuel ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace).
      x == ep /\ RT.public_history h == pub /\ d == E.client_start ep policy pub f p (B.length input) cap
    with (
      E.offer_client_start_classical ep policy pub f p (B.length input) cap;
      introduce exists (fuel:pos) (ep:E.local{offer_ready fuel ep}) (f:X.functions) (p:Hello.p256_public_function)
        (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace).
        x == ep /\ RT.public_history h == pub /\ d == E.offer_client_start ep policy pub f p (B.length input) cap
      with fuel ep f p rng policy h and ())
