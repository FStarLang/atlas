module Atlas.KeySchedule.ActivePairOfferResume

open FStar.Real
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes

#set-options "--z3rlimit 10"

let resume (client:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (test:T.state E.local -> GTot real)
  (_:W.local) (z:J.boundary E.local) = G.expect (J.resume client b k a z) test

private let rec ext (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires forall z. f z == g z) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> ext l f g; ext r f g | _ -> ()

// Resume the *same* sampled action when a cursor stops early. This identity
// is unconditional on dispatch and does not discard an early peer hello.
let rec exact (client:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (p:U.profile)
  (test:T.state E.local -> GTot real) (x:W.local) (skip fuel:nat) (st:T.state E.local) :
  Lemma (U.fold client b k a p (resume client b k a test) x skip fuel st == G.expect (T.run b k a fuel st) test)
    (decreases W.rank x.progress) =
  let stop = resume client b k a test in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = U.fold client b k a p stop v g r u in
  let at = U.visit client b k p x stop next in let d = J.until client b k a skip fuel st in
  let ih (v:W.local{W.rank v.progress < W.rank x.progress}) g r u :
    Lemma (next v g r u == G.expect (T.run b k a r u) test) = exact client b k a p test v g r u in
  let one (z:J.boundary E.local) : Lemma (at z == G.expect (J.resume client b k a z) test) =
    match z with | J.Ended _ | J.Guess _ _ _ -> () | J.Drive u o cap g r ->
    match u.world.at client with | None -> () | Some cell ->
    let input = B.take (min o (B.length cell.pending)) cell.pending in
    match W.turn p.cfg p.ser (FStar.SizeT.v p.network) cap p.width p.clear input x with | None -> () | Some (v,_) ->
    let step = T.step b k u (N.Drive client o cap) in let run = T.run b k a r in
    FStar.Classical.forall_intro (ih v g r);
    ext step (next v g r) (fun t -> G.expect (run t) test);
    G.bind step run test in
  FStar.Classical.forall_intro one;
  ext d at (fun z -> G.expect (J.resume client b k a z) test);
  assert (U.fold client b k a p stop x skip fuel st ==
    G.expect (J.until client b k a skip fuel st) (U.visit client b k p x stop
      (fun v g r u -> U.fold client b k a p stop v g r u))) by
    (FStar.Tactics.norm [delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ());
  calc (==) {
    U.fold client b k a p stop x skip fuel st;
    == {} G.expect d (U.visit client b k p x stop (fun v g r u -> U.fold client b k a p stop v g r u));
    == {ext d (U.visit client b k p x stop (fun v g r u -> U.fold client b k a p stop v g r u)) at} G.expect d at;
    == {} G.expect d (fun z -> G.expect (J.resume client b k a z) test);
    == {G.bind d (J.resume client b k a) test} G.expect (D.bind d (J.resume client b k a)) test;
    == {J.exact client b k a skip fuel st} G.expect (T.run b k a fuel st) test;
  }
