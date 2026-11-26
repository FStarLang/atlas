module Atlas.KeySchedule.ActivePairRefresh

open FStar.Real
module Cut = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes
module Pair = Atlas.KeySchedule.ActivePairAuthentication
module Gate = Atlas.KeySchedule.ActivePairGate
module Pre = Atlas.KeySchedule.ActivePreplay
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Frame = Atlas.KeySchedule.ActiveReceiptFrame
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module R = Atlas.KeySchedule.ActiveRefreshProgram
module RR = Atlas.KeySchedule.RandomTrace
module H = Atlas.KeySchedule.ActiveCollisionReport
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module L = FStar.List.Tot

type cell (st:T.state E.local) (sid:N.sid) = c:N.cell E.local{st.world.at sid == Some c /\ c.live /\ c.side == N.Server}

let after (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat)
  (h:H.hash) (i j sid offered cap:nat) (st:T.state E.local{cap <= st.world.output_left}) (c:cell st sid)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  G.probability (T.run b k a fuel (T.driven k st sid c n cap work (N.Drive sid offered cap) q)) (Pair.hit h (i,j))

private let rec zero (#s:Type0) (d:D.dist s) (hit:s -> GTot bool) :
  Lemma (requires D.supported d (fun u -> not (hit u))) (ensures G.probability d hit == 0.0R) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> zero l hit; zero r hit | _ -> ()

private let rec mapped (#a #b:Type0) (d:D.dist a) (f:a -> b) (test:b -> GTot real) :
  Lemma (G.expect (D.map f d) test == G.expect d (fun v -> test (f v))) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> mapped l f test; mapped r f test | _ -> ()

private let rec run_step (#s #q:Type0) (d:D.dist q) (finish:q -> T.state s) (next:T.state s -> D.dist (T.state s))
  (hit:T.state s -> GTot bool) (test:q -> GTot real) :
  Lemma (requires forall x. test x == G.probability (next (finish x)) hit)
    (ensures G.probability (D.bind (D.map finish d) next) hit == G.expect d test) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> run_step l finish next hit test; run_step r finish next hit test | _ -> ()

let score (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat)
  (h:H.hash) (i j:nat{i<j}) (sid offered cap:nat)
  (st:T.state E.local{L.length st.past == j /\ cap <= st.world.output_left /\ st.world.work_left > 0}) (c:cell st sid) :
  Lemma (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let d = k.drive N.Server c.local st.world.rng (B.take n c.pending) cap work in
    G.probability (T.follow b k st (T.run b k a fuel) (Some (N.Drive sid offered cap))) (Pair.hit h (i,j)) ==
    G.expect d (after b k a fuel h i j sid offered cap st c)) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let act = N.Drive sid offered cap in let next = T.run b k a fuel in
  let d = k.drive N.Server c.local st.world.rng (B.take n c.pending) cap work in
  let finish = T.driven k st sid c n cap work act in
  T.driven_step b k st sid offered cap c;
  D.bind_ext d (T.drive_result k st sid c n cap work act) (fun q -> D.Return (finish q));
  assert (T.step b k st act == D.map finish d);
  let test = after b k a fuel h i j sid offered cap st c in
  let one (q:N.quantum E.local N.Server n cap) : Lemma (test q == G.probability (next (finish q)) (Pair.hit h (i,j))) = () in
  FStar.Classical.forall_intro one;
  assert (T.follow b k st next (Some act) == D.bind (D.map finish d) next);
  calc (==) {
    G.probability (T.follow b k st next (Some act)) (Pair.hit h (i,j));
    == {} G.probability (D.bind (D.map finish d) next) (Pair.hit h (i,j));
    == {run_step d finish next (Pair.hit h (i,j)) test} G.expect d test;
  };
  assert (k.drive N.Server c.local st.world.rng (B.take n c.pending) cap work == d)

let unissued (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat)
  (h:H.hash) (i j:nat{i<j}) (sid offered cap:nat)
  (st:T.state E.local{L.length st.past == j /\ cap <= st.world.output_left}) (c:cell st sid)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap) :
  Lemma (requires (Pre.result c.local q \/ None? (Frame.address q.local'.conn)))
    (ensures after b k a fuel h i j sid offered cap st c q == 0.0R) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let t = Cut.Ran sid c (B.take n c.pending) cap work q in
  let u = T.driven k st sid c n cap work (N.Drive sid offered cap) q in
  if Pre.result c.local q /\ None? (Frame.address c.local.conn) then Pre.framed c.local q;
  assert (None? (HR.emitted (Proj.tick E.project t)));
  Gate.no_issuance b k a fuel h i j st.past t u;
  zero (T.run b k a fuel u) (Pair.hit h (i,j))

let draw_score (#n #cap:nat) (run:R.draw -> Tot (N.quantum E.local N.Server n cap)) (rng:RR.source)
  (hist:RR.trace) (test:N.quantum E.local N.Server n cap -> GTot real) =
  G.expect (rng hist 128) (fun v -> test (run v))

private let value (#n #cap:nat) (run:R.draw -> Tot (N.quantum E.local N.Server n cap))
  (rng:RR.source) (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RR.trace)
  (test:N.quantum E.local N.Server n cap -> GTot real) :
  Lemma (G.expect (R.draw_law run rng policy hist) test == draw_score run rng hist test) =
  let law = R.draw_law run rng policy hist in assert (law == D.map run (rng hist 128));
  mapped (rng hist 128) run test

let positive (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat)
  (h:H.hash) (i j:nat{i<j}) (sid offered cap:nat)
  (st:T.state E.local{L.length st.past == j /\ cap <= st.world.output_left /\ st.world.work_left > 0}) (c:cell st sid) :
  Lemma (requires (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    Pre.dispatch k c.local st.world.rng (B.take n c.pending) cap work /\
    0.0R <. G.probability (T.follow b k st (T.run b k a fuel) (Some (N.Drive sid offered cap))) (Pair.hit h (i,j))))
    (ensures (let n = min offered (B.length c.pending) in
      let test = after b k a fuel h i j sid offered cap st c in
      exists (src:Auth.source) (f:pos) (ep:Mixed.endpoint src f) (run:R.draw -> Tot (N.quantum E.local N.Server n cap)) (rng:RR.source)
        (policy:RR.failure_policy{RR.per_call rng policy}) hist.
        c.local == ep /\ (forall v. run v == Mixed.issue src f ep n cap v) /\ TLS13.Crypto.RandomTrace.public_history hist == st.world.rng /\
        G.probability (T.follow b k st (T.run b k a fuel) (Some (N.Drive sid offered cap))) (Pair.hit h (i,j)) ==
          draw_score run rng hist test)) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in let input = B.take n c.pending in
  let law = k.drive N.Server c.local st.world.rng input cap work in let test = after b k a fuel h i j sid offered cap st c in
  score b k a fuel h i j sid offered cap st c;
  if D.supported law (Pre.result c.local) then (
    let one q : Lemma (Pre.result c.local q ==> test q <=. 0.0R) =
      if Pre.result c.local q then unissued b k a fuel h i j sid offered cap st c q in
    FStar.Classical.forall_intro one;
    D.supported_mono law (Pre.result c.local) (fun q -> test q <=. 0.0R);
    G.upper law test 0.0R; false_elim ())
  else eliminate exists (src:Auth.source) (f:pos) (ep:Mixed.endpoint src f)
    (run:R.draw -> Tot (N.quantum E.local N.Server (B.length input) cap)) (rng:RR.source)
    (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RR.trace).
    c.local == ep /\ (forall v. run v == Mixed.issue src f ep (B.length input) cap v) /\
    TLS13.Crypto.RandomTrace.public_history hist == st.world.rng /\ law == R.draw_law run rng policy hist with (
      value run rng policy hist test;
      assert (G.expect law test == draw_score run rng hist test);
      introduce exists (src:Auth.source) (f:pos) (ep:Mixed.endpoint src f) (run:R.draw -> Tot (N.quantum E.local N.Server n cap)) (rng:RR.source)
        (policy:RR.failure_policy{RR.per_call rng policy}) hist.
        c.local == ep /\ (forall v. run v == Mixed.issue src f ep n cap v) /\ TLS13.Crypto.RandomTrace.public_history hist == st.world.rng /\
        G.probability (T.follow b k st (T.run b k a fuel) (Some (N.Drive sid offered cap))) (Pair.hit h (i,j)) ==
          draw_score run rng hist test
      with src f ep run rng policy hist and ())
