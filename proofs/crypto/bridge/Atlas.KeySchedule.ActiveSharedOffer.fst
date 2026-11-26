module Atlas.KeySchedule.ActiveSharedOffer

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module J = Atlas.KeySchedule.ActivePairOfferJournal
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module SZ = FStar.SizeT

type frontier = W.local & J.boundary Local.local
type cont (x:W.local) = v:W.local{W.rank v.progress < W.rank x.progress} -> nat -> nat -> T.state Local.local -> D.dist frontier

let route (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (p:U.profile) (x:W.local)
  (next:cont x) (z:J.boundary Local.local) : D.dist frontier =
  match z with
  | J.Drive st offered cap gap rest ->
    (match st.world.at client with
     | None -> D.Return (x,z)
     | Some c ->
       let input = B.take (min offered (B.length c.pending)) c.pending in
       match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with
       | None -> D.Return (x,z)
       | Some (v,_) -> D.bind (T.step b k st (N.Drive client offered cap)) (next v gap rest))
  | _ -> D.Return (x,z)

let rec until (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (p:U.profile) (x:W.local) (gap fuel:nat) (st:T.state Local.local) :
  Tot (D.dist frontier) (decreases W.rank x.progress) =
  D.bind (J.until client b k a gap fuel st)
    (route client b k p x (fun v g r u -> until client b k a p v g r u))

private let expand (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (p:U.profile) (x:W.local) (gap fuel:nat) (st:T.state Local.local) :
  Lemma (until client b k a p x gap fuel st == D.bind (J.until client b k a gap fuel st)
    (route client b k p x (fun v g r u -> until client b k a p v g r u))) =
  assert_norm (until client b k a p x gap fuel st == D.bind (J.until client b k a gap fuel st)
    (route client b k p x (fun v g r u -> until client b k a p v g r u)))

let resume (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (v:frontier) =
  J.resume client b k a (snd v)

let rec preserve client b k a p (inv:T.state Local.local -> prop) x gap fuel (st:T.state Local.local{inv st}) :
  Lemma (requires forall u act. inv u ==> D.supported (T.step b k u act) inv)
    (ensures D.supported (until client b k a p x gap fuel st) (fun v -> inv (J.state_at (snd v))))
    (decreases W.rank x.progress) =
  let d = J.until client b k a gap fuel st in let pred (v:frontier) = inv (J.state_at (snd v)) in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = until client b k a p v g r u in
  let visit = route client b k p x next in
  let one (z:J.boundary Local.local{inv (J.state_at z)}) : Lemma (D.supported (visit z) pred) =
    match z with | J.Ended _ | J.Guess _ _ _ -> () | J.Drive u o cap g r ->
    match u.world.at client with | None -> () | Some c ->
      let input = B.take (min o (B.length c.pending)) c.pending in
      match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with | None -> () | Some (v,_) ->
        let act = N.Drive client o cap in let step = T.step b k u act in
        let ih (post:T.state Local.local{inv post}) : Lemma (D.supported (next v g r post) pred) =
          preserve client b k a p inv v g r post in
        FStar.Classical.forall_intro ih;
        eliminate forall u' e. inv u' ==> D.supported (T.step b k u' e) inv with u act;
        D.supported_mono step inv (fun post -> D.supported (next v g r post) pred); D.supported_bind step (next v g r) pred in
  J.preserve inv client b k a gap fuel st; FStar.Classical.forall_intro one;
  D.supported_mono d (fun z -> inv (J.state_at z)) (fun z -> D.supported (visit z) pred);
  D.supported_bind d visit pred; expand client b k a p x gap fuel st

let rec native (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (p:U.profile) (x:W.local) (gap fuel:nat) (st:T.state Local.local) :
  Lemma (D.bind (until client b k a p x gap fuel st) (resume client b k a) == T.run b k a fuel st)
    (decreases W.rank x.progress) =
  let d = J.until client b k a gap fuel st in let stop = resume client b k a in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = until client b k a p v g r u in
  let visit = route client b k p x next in
  let each (z:J.boundary Local.local) : Lemma (D.bind (visit z) stop == J.resume client b k a z) =
    match z with | J.Ended _ | J.Guess _ _ _ -> ()
    | J.Drive at o cap g r -> match at.world.at client with | None -> () | Some c ->
      let input = B.take (min o (B.length c.pending)) c.pending in
      match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with | None -> () | Some (v,op) ->
        let step = T.step b k at (N.Drive client o cap) in
        let ih u : Lemma (D.bind (next v g r u) stop == T.run b k a r u) = native client b k a p v g r u in
        FStar.Classical.forall_intro ih;
        D.bind_assoc step (next v g r) stop; D.bind_ext step (fun u -> D.bind (next v g r u) stop) (T.run b k a r) in
  FStar.Classical.forall_intro each; expand client b k a p x gap fuel st;
  D.bind_assoc d visit stop; D.bind_ext d (fun z -> D.bind (visit z) stop) (J.resume client b k a);
  J.exact client b k a gap fuel st

let rec observed (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (p:U.profile) (x:W.local) (gap fuel:nat) (st:T.state Local.local) (test:frontier -> Tot real) :
  Lemma (D.expect (until client b k a p x gap fuel st) test ==
    U.fold client b k a p (fun v z -> test (v,z)) x gap fuel st) (decreases W.rank x.progress) =
  let d = J.until client b k a gap fuel st in let stop v z = test (v,z) in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = until client b k a p v g r u in
  let f (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = U.fold client b k a p stop v g r u in
  let visit = route client b k p x next in let ghost = U.visit client b k p x stop f in
  let each (z:J.boundary Local.local) : Lemma (ghost z == D.expect (visit z) test) =
    match z with | J.Ended _ | J.Guess _ _ _ -> ()
    | J.Drive at o cap g r -> match at.world.at client with | None -> () | Some c ->
      let input = B.take (min o (B.length c.pending)) c.pending in
      match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with | None -> () | Some (v,op) ->
        let step = T.step b k at (N.Drive client o cap) in let score u = D.expect (next v g r u) test in
        let ih u : Lemma (f v g r u == score u) = observed client b k a p v g r u test in
        FStar.Classical.forall_intro ih;
        D.supported_all step (fun u -> f v g r u == score u); G.agrees step (f v g r) score;
        D.expect_bind step (next v g r) test in
  FStar.Classical.forall_intro each; expand client b k a p x gap fuel st; D.expect_bind d visit test;
  D.supported_all d (fun z -> ghost z == D.expect (visit z) test);
  G.agrees d ghost (fun z -> D.expect (visit z) test);
  assert (U.fold client b k a p stop x gap fuel st == G.expect (J.until client b k a gap fuel st)
    (U.visit client b k p x stop (fun v g r u -> U.fold client b k a p stop v g r u))) by
    (FStar.Tactics.norm [delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ())

module SW = Atlas.KeySchedule.ActiveSharedWait
module Start = Atlas.KeySchedule.ActivePairStartupGame
module F = Atlas.KeySchedule.ActiveFocusedStartup
module S = Atlas.KeySchedule.ClientStartupSampling
module Init = Atlas.KeySchedule.ActiveClientStart
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module V = Atlas.KeySchedule.ActivePairRefreshWait
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module O = SSProve.Oracle
module E = SSProve.Stopped
module Step = Atlas.KeySchedule.ActiveFocusedDH
module DB = TLS.Components
module Q = SSProve.QueryBound

type output = W.local & V.boundary Local.local
type ending = E.result (output & DB.state)
type path = S.outcome & frontier
let tagged (v:S.outcome) (z:frontier) : path = v,z
let report (client:N.sid) (blank:Local.local) (v:frontier) : output = fst v,U.leaf client blank (snd v)
private let same_test (client:N.sid) (blank:Local.local) (test:output -> Tot real) :
  Lemma (U.visible_test client blank test == (fun v z -> test (report client blank (v,z)))) =
  assert (U.visible_test client blank test == (fun v z -> test (report client blank (v,z))))
    by (FStar.Tactics.norm [delta_only [`%U.visible_test;`%report;`%fst;`%snd];iota;zeta]; FStar.Tactics.trefl ())

private let visible_score client blank b k a p x g r st (test:output -> Tot real) :
  Lemma (D.expect (until client b k a p x g r st) (fun cut -> test (report client blank cut)) ==
    U.score client blank b k a p test x g r st) =
  observed client b k a p x g r st (fun cut -> test (report client blank cut));
  same_test client blank test;
  assert (U.score client blank b k a p test x g r st == U.fold client b k a p (U.visible_test client blank test) x g r st)
    by (FStar.Tactics.trefl ())
let start #client #p (z:Cut.cut client p) (o:Start.receipt) : W.local =
  {progress=W.Prefix (Cursor.start o z.ticks);physical=z.ep.physical;ahead=Cut.ahead z}
let receipt #client #profile (z:Cut.cut client profile) (f:X.functions) (p:P.p256_public_function)
  (v:S.outcome) =
  let r,x,aux = Init.unpack v in Start.issued p profile.cfg r (F.pk f x) aux

let branch #client #profile (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (z:Cut.cut client profile)
  (f:X.functions) (p:P.p256_public_function) (v:S.outcome) =
  D.map #frontier #path (tagged v) (until client b k a profile (start z (receipt z f p v)) z.skip z.fuel (SW.after b k z f p v))
let joint #client #profile (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (z:Cut.cut client profile)
  (f:X.functions) (p:P.p256_public_function) (policy:RNG.failure_policy) =
  D.bind #S.outcome #path (Init.sample policy z.st.world.rng) (branch b k a z f p)
let core (client:N.sid) (blank:Local.local) (f:X.functions) (db:DB.state) (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:path) : ending =
  let r,x,aux = Init.unpack (fst path) in E.Normal (report client blank (snd path),F.state f db x)

let shadow (client:N.sid) (blank:Local.local) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (p:U.profile) (ticks:pos) (physical:B.bytes) (ahead:Atlas.KeySchedule.ActivePairReaderState.pending)
  (w:N.world Local.local) (c:N.cell Local.local{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= w.output_left}) (skip fuel:nat) (o:Start.receipt) : D.dist output =
  if N.Output? o.reply then W.wait client blank b k a p.cfg p.ser (SZ.v p.network) ticks p.width p.clear physical ahead
    w c offered cap skip fuel o else D.Abort

let program (cfg:TLS13.Spec.StateMachine.connection_config) (p:P.p256_public_function) (policy:RNG.failure_policy)
  (h:N.rng_history) (wait:Start.receipt -> D.dist output) : Step.code output =
  F.startup policy h (fun r pk aux -> O.sample (wait (Start.issued p cfg r pk aux)))

let bounded cfg p policy h wait : Lemma (Q.bounded (program cfg p policy h wait) 1) =
  introduce forall r pk aux. Q.bounded (O.sample #TLS.Core.request #TLS.Core.response (wait (Start.issued p cfg r pk aux))) 0
    with (Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response (wait (Start.issued p cfg r pk aux)));
  F.budget policy h (fun r pk aux -> O.sample (wait (Start.issued p cfg r pk aux))) 0

let sampled (client:N.sid) (blank:Local.local) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (profile:U.profile{U.dispatch profile k}) (z:Cut.cut client profile)
  (f:X.functions{X.realizes f}) (p:P.p256_public_function{P.realizes_p256 p})
  (policy:RNG.failure_policy) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state) :
  Lemma (let wait = shadow client blank b k a profile z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
    D.equivalent #ending (D.map #path #ending (core client blank f db ()) (joint b k a z f p policy))
      (E.run (program profile.cfg p policy z.st.world.rng wait) (Step.step pr f parse) db)) =
  let wait = shadow client blank b k a profile z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let h = z.st.world.rng in let cfg = profile.cfg in let pair = branch b k a z f p in
  let k' r pk aux : Step.code output = O.sample (wait (Start.issued p cfg r pk aux)) in
  let one (test:ending -> Tot real) : Lemma (D.expect (D.map #path #ending (core client blank f db ()) (joint b k a z f p policy)) test ==
    D.expect (E.run (program profile.cfg p policy z.st.world.rng
      (shadow client blank b k a profile z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel))
      (Step.step pr f parse) db) test) =
    let eval (path:path) = test (core client blank f db () path) in let score v = D.expect (pair v) eval in
    let leaf (r x aux:F.draw) : Lemma (let v = S.observed (S.classical_samples r x aux) in
      score v == D.expect (E.run (k' r (F.pk f x) aux) (Step.step pr f parse) (F.state f db x)) test) =
      let v = S.observed (S.classical_samples r x aux) in let db' = F.state f db x in
      let o = Start.issued p cfg r (F.pk f x) aux in let st = SW.after b k z f p v in
      assert (Init.unpack v == (r,x,aux));
      let obs (out:output) = test (E.Normal (out,db')) in let tr (y:frontier) = obs (report client blank y) in
      let loc = start z o in
      U.issued client blank b k a profile obs z.st z.ticks z.ep z.cell z.offered z.cap z.skip z.fuel f p r x aux;
      visible_score client blank b k a profile loc z.skip z.fuel st obs;
      let d = until client b k a profile loc z.skip z.fuel st in
      D.expect_map_as #frontier #path d (tagged v) eval tr;
      assert (N.Output? o.reply);
      D.supported_all (wait o) (fun u -> obs u == obs u); G.agrees (wait o) obs obs;
      E.run_sample (wait o) (Step.step pr f parse) db' test;
      same_test client blank obs;
      assert (score v == D.expect d tr);
      assert (D.expect d tr == U.score client blank b k a profile obs loc z.skip z.fuel st);
      assert (U.score client blank b k a profile obs loc z.skip z.fuel st == G.expect (wait o) obs);
      assert (D.expect (wait o) obs == D.expect (E.run (k' r (F.pk f x) aux) (Step.step pr f parse) db') test) in
    FStar.Classical.forall_intro_3 leaf;
    let hist = Init.representative h in
    F.exact pr f parse db (RNG.ideal_source policy) policy hist k' test score;
    Init.sampling (RNG.ideal_source policy) policy hist;
    eliminate forall t. D.expect (S.run (RNG.ideal_source policy) hist) t == D.expect (Init.sample policy h) t with score;
    D.expect_bind #S.outcome #path (Init.sample policy h) pair eval;
    assert (D.expect (joint b k a z f p policy) eval == D.expect (Init.sample policy h) score);
    D.expect_map_as #path #ending (joint b k a z f p policy) (core client blank f db ()) test eval in
  FStar.Classical.forall_intro one

let resumed (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (path:path) : D.dist (T.state Local.local) =
  resume client b k a (snd path)

let continued #client #profile (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (z:Cut.cut client profile)
  (f:X.functions) (p:P.p256_public_function) (policy:RNG.failure_policy) :
  Lemma (requires D.map #S.outcome #(T.state Local.local) (SW.after b k z f p) (Init.sample policy z.st.world.rng) ==
      T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures D.bind #path #(T.state Local.local) (joint b k a z f p policy) (resumed client b k a) ==
      D.bind #(T.state Local.local) #(T.state Local.local) (T.step b k z.st (N.Drive client z.offered z.cap)) (T.run b k a z.fuel)) =
  let finish = resumed client b k a in let next = SW.after b k z f p in let run = T.run b k a z.fuel in
  let d = Init.sample policy z.st.world.rng in
  let each (v:S.outcome) : Lemma (D.bind (branch b k a z f p v) finish == run (next v)) =
    let loc = start z (receipt z f p v) in let st = next v in let wait = until client b k a profile loc z.skip z.fuel st in
    SW.flatten wait (tagged v) finish;
    D.bind_ext wait (fun cut -> finish (tagged v cut)) (resume client b k a);
    native client b k a profile loc z.skip z.fuel st in
  FStar.Classical.forall_intro each;
  D.bind_assoc d (branch b k a z f p) finish;
  D.bind_ext d (fun v -> D.bind (branch b k a z f p v) finish) (fun v -> run (next v));
  SW.flatten #S.outcome #(T.state Local.local) #(T.state Local.local) (Init.sample policy z.st.world.rng) (SW.after b k z f p) (T.run b k a z.fuel);
  D.bind_ext #S.outcome #(T.state Local.local) d (fun v -> run (next v)) (fun v -> T.run b k a z.fuel (SW.after b k z f p v))
