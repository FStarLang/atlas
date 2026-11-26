module Atlas.KeySchedule.ActiveSchedulerLoss

open FStar.Real
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module L = FStar.List.Tot

// Sum n + ... + (n+r-1). The first action has no prior prediction.
let rec pairs (n r:nat) : Tot nat (decreases r) =
  if r = 0 then 0 else n + pairs (n+1) (r-1)

private let rec count (n r:nat) : Lemma (2 * pairs n r == r * (2*n+r-1)) (decreases r) =
  if r > 0 then count (n+1) (r-1)

let local (#s:Type0) (b:N.limits) (k:N.kernel s) (bad:T.state s -> GTot bool) (point:real) =
  forall (st:T.state s) act. T.invariant k st /\ not (bad st) /\ L.length st.past < b.actions ==>
    G.probability (T.step b k st act) bad <=. of_int (L.length st.past) *. point

private let charge (n:nat) (point:real{0.0R <=. point})
  : c:real{0.0R <=. c /\ c == of_int n *. point} = of_int n *. point

private let rec walk (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (bad:T.state s -> GTot bool) (point:real{0.0R <=. point /\ local b k bad point})
  (r:nat) (st:T.state s{T.invariant k st /\ L.length st.past + r <= b.actions})
  : Lemma (G.probability (T.run b k a r st) bad <=. G.indicator bad st +.
    of_int (pairs (L.length st.past) r) *. point) (decreases r) =
  if r > 0 then (
    let n = L.length st.past in let sub = charge (pairs (n+1) (r-1)) point in
    let cost = charge (pairs n r) point in
    assert (cost == of_int n *. point +. sub);
    if bad st then (
      let d = T.run b k a r st in
      D.supported_all d (fun x -> G.indicator bad x <=. 1.0R);
      G.upper d (G.indicator bad) 1.0R) else (
      let next = T.run b k a (r-1) in
      let after (u:T.state s) = G.probability (next u) bad in
      let follow = T.follow b k st next in
      let score (v:option N.action) = G.probability (follow v) bad in
      let one (v:option N.action) : Lemma (score v <=. cost) =
        match v with | None -> () | Some act ->
          let d = T.step b k st act in
          let valid (u:T.state s) = T.invariant k u /\ L.length u.past == 1 + L.length st.past in
          D.supported_mono d (fun u -> T.invariant k st ==> T.invariant k u) (T.invariant k);
          D.supported_conj d (T.invariant k) (fun u -> L.length u.past == 1 + L.length st.past);
          let each (u:T.state s) : Lemma (valid u ==> after u <=. G.indicator bad u +. sub) =
            if valid u then walk b k a bad point (r-1) u in
          FStar.Classical.forall_intro each;
          D.supported_mono d valid (fun u -> after u <=. G.indicator bad u +. sub);
          G.plus d after (G.indicator bad) sub;
          assert (G.probability d bad <=. of_int n *. point);
          G.bind d next (G.indicator bad);
          assert (follow v == D.bind d next) in
      FStar.Classical.forall_intro one;
      let choices = a st.world.public_log in
      D.supported_all choices (fun v -> score v <=. cost);
      G.upper choices score cost;
      T.unfold_run b k a r st;
      G.bind choices follow (G.indicator bad)))

let security (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (bad:T.state s -> GTot bool) (point:real{0.0R <=. point})
  : Lemma (requires not (bad {T.past=[];world=N.initial b}) /\ local b k bad point)
    (ensures G.probability (T.experiment b k a) bad <=. of_int (pairs 0 b.actions) *. point /\
      2 * pairs 0 b.actions == b.actions * (b.actions-1)) =
  let init:T.state s = {past=[];world=N.initial b} in
  count 0 b.actions;
  walk b k a bad point b.actions init

// A concrete driver need only account for enabled Drive operations. Quiet
// ticks include starts, disclosures, failed requests and disconnects.
module Cut = Atlas.KeySchedule.ActiveCut
module B = TLS13.Bytes

unfold let at_drive (#s:Type0) (b:N.limits) (k:N.kernel s) (bad:T.state s -> GTot bool) (point:real)
  (st:T.state s) (i:N.sid) (offered cap:nat) (c:N.cell s) =
    T.invariant k st /\ not (bad st) /\ L.length st.past < b.actions /\
    st.world.at i == Some c /\ c.live /\ cap <= st.world.output_left /\ st.world.work_left > 0 ==>
    (let n = min offered (B.length c.pending) in let input = B.take n c.pending in
     let fuel = min b.per_drive st.world.work_left in
     G.probability #(T.state s) (D.bind #(N.quantum s c.side n cap) #(T.state s) (k.drive c.side c.local st.world.rng input cap fuel)
       (T.drive_result k st i c n cap fuel (N.Drive i offered cap))) bad
       <=. of_int (L.length st.past) *. point)

unfold let drive_hazard (#s:Type0) (b:N.limits) (k:N.kernel s) (bad:T.state s -> GTot bool) (point:real) =
  forall st i offered cap c. at_drive b k bad point st i offered cap c

let quiet_frame (#s:Type0) (bad:T.state s -> GTot bool) =
  forall (st u:T.state s) leak. u.past == Cut.Quiet leak::st.past ==> bad u == bad st

let lift_drives (#s:Type0) (b:N.limits) (k:N.kernel s) (bad:T.state s -> GTot bool)
  (point:real{0.0R <=. point})
  : Lemma (requires quiet_frame bad /\ drive_hazard b k bad point)
    (ensures local b k bad point) =
  introduce forall (st:T.state s) act. T.invariant k st /\ not (bad st) /\ L.length st.past < b.actions ==>
    G.probability (T.step b k st act) bad <=. of_int (L.length st.past) *. point
  with (
    if T.invariant k st && not (bad st) && L.length st.past < b.actions then
      if not (T.enabled b st.world act) then (
        let d = T.quiet b k st act in
        let p (u:T.state s) = u.past == Cut.Quiet (T.disclosure k act)::st.past in
        D.supported_mono d p (fun u -> G.indicator bad u <=. 0.0R);
        G.upper d (G.indicator bad) 0.0R;
        let _ = charge (L.length st.past) point in
        assert (d == T.step b k st act))
      else match act with
        | N.Drive i offered cap ->
          let Some c = st.world.at i in
          eliminate forall u j n m cell. at_drive b k bad point u j n m cell with st i offered cap c;
          T.driven_step b k st i offered cap c
        | _ -> false_elim ())
