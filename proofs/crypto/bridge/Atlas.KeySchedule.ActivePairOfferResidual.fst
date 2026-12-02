module Atlas.KeySchedule.ActivePairOfferResidual

#set-options "--z3rlimit_factor 4"

open FStar.Real
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Reach = Atlas.KeySchedule.ActivePairOfferReach
module Resume = Atlas.KeySchedule.ActivePairOfferResume
module Early = Atlas.KeySchedule.ActivePairEarlyPeer
module J = Atlas.KeySchedule.ActivePairOfferJournal
module C = Atlas.KeySchedule.ActivePairCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module W = Atlas.KeySchedule.ActivePairOfferWait
module O = Atlas.KeySchedule.ActivePairOfferCursor
module P = Atlas.KeySchedule.ActivePairOfferSteps
module H = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Gate = Atlas.KeySchedule.ActivePairGate
module Pos = Atlas.KeySchedule.ActivePairPositions
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Cut = Atlas.KeySchedule.ActiveCut
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Chain = Atlas.KeySchedule.ActiveSessionChain
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

module Domain = Atlas.KeySchedule.ActivePairClientDomain
type kernel (p:U.profile) = k:N.kernel E.local{U.dispatch p k /\ Domain.admissible k}

let last_live (client:N.sid) (x:W.local) (st:T.state E.local) =
  x.progress == W.Prefix O.Closed ==> (match Chain.last client st.past with | Some (_,_,_,live) -> not live | None -> False)

let stop (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j:nat) (_:W.local) (z:J.boundary E.local) =
  match z with | J.Guess st ch r -> C.charged b k a h i j (C.Pending st ch r) | _ -> 0.0R

let reachable (client:N.sid) (i j:nat) (k:N.kernel E.local) (p:U.profile) (x:W.local) (skip:nat) (st:T.state E.local) =
  Reach.sound client i k st /\ U.tracked client p x st /\ last_live client x st /\ L.length st.past + skip == j

let good (client:N.sid) (i j limit:nat) (k:N.kernel E.local) (p:U.profile) (x:W.local) (z:J.boundary E.local) =
  let st = J.state_at z in Reach.sound client i k st /\ U.tracked client p x st /\ last_live client x st /\
  J.fits j limit z /\ (match z with | J.Drive _ o cap _ _ ->
    Atlas.KeySchedule.ActivePairInterleaving.target (Atlas.KeySchedule.ActivePairStartupCommit.mask client) st.world (N.Drive client o cap)
    | _ -> True)

let supported (client:N.sid) (i j:nat) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (p:U.profile)
  (x:W.local) (skip fuel:nat) (st:T.state E.local{reachable client i j k p x skip st}) :
  Lemma (D.supported (J.until client b k a skip fuel st) (good client i j (L.length st.past + fuel) k p x)) =
  let d = J.until client b k a skip fuel st in let limit = L.length st.past + fuel in
  let ok (z:J.boundary E.local) = Reach.sound client i k (J.state_at z) in
  Reach.reachable client i b k a skip fuel st; J.frame client b k a skip fuel st; J.ordinal client b k a skip fuel st;
  D.supported_conj d (J.holds client st) (J.fits j limit);
  D.supported_conj d ok (fun z -> J.holds client st z /\ J.fits j limit z);
  let one (z:J.boundary E.local) : Lemma (ok z /\ (J.holds client st z /\ J.fits j limit z) ==> good client i j limit k p x z) =
    match z with | J.Drive _ _ _ _ _ | J.Ended _ | J.Guess _ _ _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun z -> ok z /\ (J.holds client st z /\ J.fits j limit z)) (good client i j limit k p x)

private let rec zero (#s:Type0) (d:D.dist s) (f:s -> GTot bool) :
  Lemma (requires D.supported d (fun u -> not (f u))) (ensures G.probability d f == 0.0R) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> zero l f; zero r f | _ -> ()

private let terminal (client:N.sid) (i j:nat{i < j}) (limit:nat) (b:N.limits) (p:U.profile) (k:kernel p)
  (a:N.strategy) (h:H.hash) (x:W.local) (z:J.boundary E.local{good client i j limit k p x z}) :
  Lemma (requires J.Drive? z ==> (match x.progress with | W.Prefix (O.Live _ _ _) -> False | _ -> True))
    (ensures stop b k a h i j x z == Resume.resume client b k a (G.indicator (Hit.hit h (i,j))) x z) =
  match z with | J.Drive st o cap g r ->
    (match x.progress with | W.Received _ _ _ _ ->
      Proj.logs E.project st.past; Domain.historical k; Early.received client h i j b k a p x z
     | W.Prefix O.Closed ->
       assert (Chain.slot st.world st.past client);
       (match st.world.at client with | Some _ | None -> false_elim ())
     | _ -> false_elim ())
  | J.Ended st ->
    if Hit.hit h (i,j) st then (
      let Some (_,sid) = Guess.first_bad st.past in let Some raw = Cut.first sid st.past in
      let report = Proj.cut E.project raw in Guess.exact st.past; Proj.logs E.project raw.prior;
      assert (Pos.guard report sid i j); assert (Some? (Pos.at j report.prior)); Pos.within j report.prior)
  | J.Guess st ch r -> if not (Gate.eligible (i,j) st ch) then (
    Gate.negative b k a r h i j st ch; zero (T.follow b k st (T.run b k a r) ch) (Hit.hit h (i,j)))

private let rec ext (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun u -> f u == g u)) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> ext l f g; ext r f g | _ -> ()

private let ordinal (m n g j:nat) : Lemma (requires n == 1+m /\ m+1+g == j) (ensures n+g == j) = ()

private let driven (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile) (k:kernel p) (a:N.strategy) (h:H.hash)
  (u:T.state E.local{Reach.sound client i k u /\ u.world.work_left > 0})
  (c:N.cell E.local{u.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (phase:O.phase) (ticks:pos) (offer:TLS13.Spec.StateMachine.handshake_start{U.aligned p (P.live phase ticks offer c.local) c.local})
  (offered:nat) (cap:nat{cap <= u.world.output_left}) (g:nat{L.length u.past + 1 + g == j}) (r:nat)
  (next:(v:W.local{W.rank v.progress < W.rank (W.Prefix (O.Live phase ticks offer))} -> nat -> nat -> T.state E.local -> GTot real)) :
  Lemma (requires forall (v:W.local{W.rank v.progress < W.rank (W.Prefix (O.Live phase ticks offer))}) (st:T.state E.local).
    reachable client i j k p v g st ==> next v g r st == G.probability (T.run b k a r st) (Hit.hit h (i,j)))
    (ensures (let z = J.Drive u offered cap g r in U.visit client b k p (P.live phase ticks offer c.local) (stop b k a h i j) next z ==
      Resume.resume client b k a (G.indicator (Hit.hit h (i,j))) (P.live phase ticks offer c.local) z)) =
  let x = P.live phase ticks offer c.local in
  let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive u.world.work_left in
  let q = P.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear [] input cap p.width p.other p.net p.app in
  let act = N.Drive client offered cap in let after = T.driven k u client c n cap work act q in
  assert (k.drive N.Client c.local u.world.rng input cap work == D.Return q);
  T.driven_step b k u client offered cap c; assert (T.step b k u act == D.Return after);
  let Some (v,op) = W.turn p.cfg p.ser (FStar.SizeT.v p.network) cap p.width p.clear input x in
  Reach.step client i b k u act; assert (Reach.sound client i k after);
  assert (Chain.last client after.past == Some (N.Client,c.intended,q.local',q.outcome = N.Running));
  assert (last_live client v after);
  assert (P.aligned p.cfg (FStar.SizeT.v p.network) v q.local');
  assert (U.tracked client p v after);
  assert (L.length after.past == 1 + L.length u.past);
  ordinal (L.length u.past) (L.length after.past) g j;
  assert (reachable client i j k p v g after) by
    (FStar.Tactics.norm [delta_only [`%reachable]]; FStar.Tactics.smt ());
  assert (next v g r after == G.probability (T.run b k a r after) (Hit.hit h (i,j)));
  let run = T.run b k a r in
  assert (T.follow b k u run (Some act) == D.bind (T.step b k u act) run);
  assert (D.bind (D.Return after) run == run after);
  let z = J.Drive u offered cap g r in
  assert (J.resume client b k a z == run after);
  assert (U.visit client b k p x (stop b k a h i j) next z ==
    G.expect (T.step b k u act) (next v g r));
  assert (G.expect (D.Return after) (next v g r) == next v g r after) by (FStar.Tactics.trefl ())

let rec exact (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile) (k:kernel p) (a:N.strategy) (h:H.hash)
  (x:W.local) (skip fuel:nat) (st:T.state E.local{reachable client i j k p x skip st}) :
  Lemma (U.fold client b k a p (stop b k a h i j) x skip fuel st == G.probability (T.run b k a fuel st) (Hit.hit h (i,j)))
  (decreases W.rank x.progress) =
  let d = J.until client b k a skip fuel st in let limit = L.length st.past + fuel in
  let test = G.indicator (Hit.hit h (i,j)) in let stop = stop b k a h i j in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = U.fold client b k a p stop v g r u in
  let at = U.visit client b k p x stop next in
  let go z = G.expect (J.resume client b k a z) test in
  let one (z:J.boundary E.local) : Lemma (good client i j limit k p x z ==> at z == go z) =
    if good client i j limit k p x z then match z,x.progress with
    | J.Drive u offered cap g r,W.Prefix (O.Live phase ticks offer) ->
      let Some c = u.world.at client in assert (Chain.slot u.world u.past client);
      assert (U.tracked client p x u);
      let Some (N.Client,_,last,_) = Chain.last client u.past in
      assert (last == c.local /\ U.aligned p x last);
      assert (x == P.live phase ticks offer c.local /\ c.side == N.Client /\ c.live /\ cap <= u.world.output_left /\ u.world.work_left > 0);
      assert (Reach.sound client i k u /\ L.length u.past+1+g == j);
      let sub (v:W.local{W.rank v.progress < W.rank x.progress}) (u':T.state E.local) :
        Lemma (reachable client i j k p v g u' ==> next v g r u' == G.probability (T.run b k a r u') (Hit.hit h (i,j))) =
        if reachable client i j k p v g u' then exact client i j b p k a h v g r u' in
      FStar.Classical.forall_intro_2 sub;
      driven client i j b p k a h u c phase ticks offer offered cap g r next
    | _ -> terminal client i j limit b p k a h x z;
      (match z,x.progress with | J.Drive u _ _ _ _,_ -> (match u.world.at client with | Some _ | None -> ())
       | _,_ -> ()) in
  supported client i j b k a p x skip fuel st; FStar.Classical.forall_intro one;
  D.supported_mono d (good client i j limit k p x) (fun z -> at z == go z);
  assert (U.fold client b k a p stop x skip fuel st == G.expect (J.until client b k a skip fuel st)
    (U.visit client b k p x stop (fun v g r u -> U.fold client b k a p stop v g r u))) by
    (FStar.Tactics.norm [delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ());
  calc (==) {
    U.fold client b k a p stop x skip fuel st;
    == {} G.expect d (U.visit client b k p x stop (fun v g r u -> U.fold client b k a p stop v g r u));
    == {let f = U.visit client b k p x stop (fun v g r u -> U.fold client b k a p stop v g r u) in
        D.supported_all d (fun z -> f z == at z); ext d f at} G.expect d at;
    == {ext d at go} G.expect d go;
    == {G.bind d (J.resume client b k a) test} G.expect (D.bind d (J.resume client b k a)) test;
    == {J.exact client b k a skip fuel st} G.expect (T.run b k a fuel st) test;
  }

let budgeted (client:N.sid) (i j limit:nat) (k:N.kernel E.local) (p:U.profile) (v:W.local) (gap r:nat) (u:T.state E.local) =
  reachable client i j k p v gap u /\ L.length u.past+r == limit

let live_step (client:N.sid) (i j limit:nat) (b:N.limits) (p:U.profile) (k:kernel p)
  (x:W.local) (st:T.state E.local) (o c gap r:nat) :
  Lemma (requires good client i j limit k p x (J.Drive st o c gap r))
    (ensures (match st.world.at client with | None -> True | Some cell ->
      let input = B.take (min o (B.length cell.pending)) cell.pending in
      match W.turn p.cfg p.ser (FStar.SizeT.v p.network) c p.width p.clear input x with | None -> True | Some (v,_) ->
        D.supported (T.step b k st (N.Drive client o c)) (budgeted client i j limit k p v gap r))) =
  match x.progress with | W.Received _ _ _ _ | W.Prefix O.Closed -> ()
  | W.Prefix (O.Live phase ticks offer) ->
    let Some cell = st.world.at client in
    assert (Chain.slot st.world st.past client);
    assert (x == P.live phase ticks offer cell.local /\ cell.side == N.Client /\ cell.live /\ c <= st.world.output_left /\ st.world.work_left > 0);
    let n = min o (B.length cell.pending) in let input = B.take n cell.pending in let work = min b.per_drive st.world.work_left in
    let q = P.native p.cfg p.ser p.network phase ticks offer cell.local p.parser p.clear [] input c p.width p.other p.net p.app in
    let act = N.Drive client o c in let u = T.driven k st client cell n c work act q in
    assert (k.drive N.Client cell.local st.world.rng input c work == D.Return q);
    T.driven_step b k st client o c cell; assert (T.step b k st act == D.Return u);
    let Some (v,_) = W.turn p.cfg p.ser (FStar.SizeT.v p.network) c p.width p.clear input x in
    Reach.step client i b k st act;
    assert (Chain.last client u.past == Some (N.Client,cell.intended,q.local',q.outcome = N.Running));
    assert (last_live client v u /\ U.tracked client p v u);
    assert (L.length u.past == 1 + L.length st.past);
    ordinal (L.length st.past) (L.length u.past) gap j;
    assert (reachable client i j k p v gap u) by (FStar.Tactics.norm [delta_only [`%reachable]]; FStar.Tactics.smt ())

let rec upper (client:N.sid) (i j:nat{i < j}) (limit:nat) (b:N.limits) (p:U.profile) (k:kernel p) (a:N.strategy) (h:H.hash)
  (ok:T.state E.local -> prop) (test:U.private_test) (x:W.local) (skip fuel:nat)
  (st:T.state E.local{reachable client i j k p x skip st /\ ok st /\ L.length st.past+fuel == limit}) :
  Lemma (requires (forall u act. ok u ==> D.supported (T.step b k u act) ok) /\
    (forall v z. good client i j limit k p v z /\ ok (J.state_at z) ==> stop b k a h i j v z <=. test v z))
    (ensures G.probability (T.run b k a fuel st) (Hit.hit h (i,j)) <=. U.fold client b k a p test x skip fuel st)
    (decreases W.rank x.progress) =
  let d = J.until client b k a skip fuel st in let base = stop b k a h i j in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = U.fold client b k a p test v g r u in
  let native (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = U.fold client b k a p base v g r u in
  let l = U.visit client b k p x base native in let t = U.visit client b k p x test next in
  let valid z = good client i j limit k p x z /\ ok (J.state_at z) in
  let one (z:J.boundary E.local) : Lemma (valid z ==> l z <=. t z +. 0.0R) =
    if valid z then match z with | J.Ended _ | J.Guess _ _ _ -> ()
    | J.Drive u o c g r ->
      live_step client i j limit b p k x u o c g r;
      match u.world.at client with | None -> () | Some cell ->
      let input = B.take (min o (B.length cell.pending)) cell.pending in
      match W.turn p.cfg p.ser (FStar.SizeT.v p.network) c p.width p.clear input x with | None -> () | Some (v,_) ->
      let act = N.Drive client o c in let law = T.step b k u act in
      let reach = budgeted client i j limit k p v g r in
      D.supported_conj law reach ok;
      let sub after : Lemma (reach after /\ ok after ==> native v g r after <=. next v g r after +. 0.0R) =
        if reach after /\ ok after then (
          exact client i j b p k a h v g r after;
          upper client i j limit b p k a h ok test v g r after) in
      FStar.Classical.forall_intro sub;
      D.supported_mono law (fun after -> reach after /\ ok after) (fun after -> native v g r after <=. next v g r after +. 0.0R);
      G.plus law (native v g r) (next v g r) 0.0R in
  supported client i j b k a p x skip fuel st; Reach.cuts client b k a ok skip fuel st;
  D.supported_conj d (good client i j limit k p x) (fun z -> ok (J.state_at z));
  FStar.Classical.forall_intro one; D.supported_mono d valid (fun z -> l z <=. t z +. 0.0R); G.plus d l t 0.0R;
  exact client i j b p k a h x skip fuel st;
  assert (U.fold client b k a p base x skip fuel st == G.expect (J.until client b k a skip fuel st)
    (U.visit client b k p x base (fun v g r u -> U.fold client b k a p base v g r u))) by
    (FStar.Tactics.norm [delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ());
  assert (U.fold client b k a p test x skip fuel st == G.expect (J.until client b k a skip fuel st)
    (U.visit client b k p x test (fun v g r u -> U.fold client b k a p test v g r u))) by
    (FStar.Tactics.norm [delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ());
  let same (s:U.private_test) (at:J.boundary E.local -> GTot real) :
    Lemma (requires forall z. U.visit client b k p x s (fun v g r u -> U.fold client b k a p s v g r u) z == at z)
      (ensures G.expect d (U.visit client b k p x s (fun v g r u -> U.fold client b k a p s v g r u)) == G.expect d at) =
    let obs = U.visit client b k p x s (fun v g r u -> U.fold client b k a p s v g r u) in
    D.supported_all d (fun z -> obs z == at z); ext d obs at in
  same base l; same test t
