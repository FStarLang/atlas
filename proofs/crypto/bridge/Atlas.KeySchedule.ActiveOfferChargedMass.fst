module Atlas.KeySchedule.ActiveOfferChargedMass

open FStar.Real
module G = Atlas.KeySchedule.ActiveGhostScore
module A = Atlas.KeySchedule.ActiveSharedOffer
module R = Atlas.KeySchedule.ActivePairOfferResidual
module J = Atlas.KeySchedule.ActivePairOfferJournal
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module B = TLS13.Bytes
module D = SSProve.Distribution
module SZ = FStar.SizeT

private let rec bind_as (#s #t:Type0) (d:D.dist s) (k:s -> D.dist t) (test:t -> GTot real) (f:s -> GTot real) :
  Lemma (requires D.supported d (fun v -> G.expect (k v) test == f v))
    (ensures G.expect (D.bind d k) test == G.expect d f) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> bind_as l k test f; bind_as r k test f | _ -> ()

let equal (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun u -> f u == g u)) (ensures G.expect d f == G.expect d g) =
  D.supported_mono d (fun u -> f u == g u) (fun u -> f u <=. g u +. 0.0R); G.plus d f g 0.0R;
  D.supported_mono d (fun u -> f u == g u) (fun u -> g u <=. f u +. 0.0R); G.plus d g f 0.0R

let rec fold client b k a (p:U.profile) (x:W.local) gap fuel (st:T.state E.local) (test:U.private_test) :
  Lemma (ensures G.expect (A.until client b k a p x gap fuel st) (fun v -> test (fst v) (snd v)) ==
    U.fold client b k a p test x gap fuel st) (decreases W.rank x.progress) =
  let law = J.until client b k a gap fuel st in let score (v:A.frontier) = test (fst v) (snd v) in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = A.until client b k a p v g r u in
  let f (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = U.fold client b k a p test v g r u in
  let visit = A.route client b k p x next in let old = U.visit client b k p x test f in
  let one (z:J.boundary E.local) : Lemma (G.expect (visit z) score == old z) =
    match z with | J.Guess _ _ _ | J.Ended _ -> () | J.Drive u o c g r ->
    match u.world.at client with | None -> () | Some cell ->
    let input = B.take (min o (B.length cell.pending)) cell.pending in
    match W.turn p.cfg p.ser (SZ.v p.network) c p.width p.clear input x with | None -> () | Some (v,_) ->
    let step = T.step b k u (N.Drive client o c) in
    let ih u : Lemma (G.expect (next v g r u) score == f v g r u) = fold client b k a p v g r u test in
    FStar.Classical.forall_intro ih; D.supported_all step (fun u -> G.expect (next v g r u) score == f v g r u);
    equal step (fun u -> G.expect (next v g r u) score) (f v g r); G.bind step (next v g r) score in
  FStar.Classical.forall_intro one;
  D.supported_all law (fun z -> G.expect (visit z) score == old z);
  equal law (fun z -> G.expect (visit z) score) old; G.bind law visit score;
  assert_norm (A.until client b k a p x gap fuel st == D.bind (J.until client b k a gap fuel st)
    (A.route client b k p x (fun v g r u -> A.until client b k a p v g r u)));
  assert (U.fold client b k a p test x gap fuel st == G.expect (J.until client b k a gap fuel st)
    (U.visit client b k p x test (fun v g r u -> U.fold client b k a p test v g r u))) by
    (FStar.Tactics.norm [delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ())

module Reach = Atlas.KeySchedule.ActiveOfferReachability
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module Start = Atlas.KeySchedule.ActivePairStartupResidual
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module Init = Atlas.KeySchedule.ActiveClientStart
module S = Atlas.KeySchedule.ClientStartupSampling
module SW = Atlas.KeySchedule.ActiveSharedWait
module Names = Atlas.KeySchedule.ActiveSessionNames
module Hit = Atlas.KeySchedule.ActivePairAuthentication

let score b k a hash i j (v:A.path) = R.stop b k a hash i j (fst (snd v)) (snd (snd v))

let exact client (i:nat) (j:nat{i < j}) b profile (k:R.kernel profile) a hash
  (z:Z.cut client profile{Start.viable client i j profile k z})
  (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) policy :
  Lemma (requires D.map #S.outcome #(T.state E.local) (SW.after b k z x p) (Init.sample policy z.st.world.rng) ==
    T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures G.probability (T.follow b k z.st (T.run b k a z.fuel) (Some (N.Drive client z.offered z.cap))) (Hit.hit hash (i,j)) ==
      G.expect (A.joint b k a z x p policy) (score b k a hash i j)) =
  let stop = R.stop b k a hash i j in let test = score b k a hash i j in
  let draws = Init.sample policy z.st.world.rng in let act = N.Drive client z.offered z.cap in
  let advance = SW.after b k z x p in let branch = A.branch b k a z x p in let step = T.step b k z.st act in
  let next = T.run b k a z.fuel in let prob u = G.probability (T.run b k a z.fuel u) (Hit.hit hash (i,j)) in
  let valid (u:T.state E.local) = T.invariant k u /\ Names.tracks k u.world in
  D.supported_mono step (fun u -> T.invariant k z.st ==> T.invariant k u) (T.invariant k);
  Names.step b k z.st.world act; Start.pull step (fun (u:T.state E.local) -> u.world) (Names.tracks k);
  D.supported_conj step (T.invariant k) (fun u -> Names.tracks k u.world);
  Start.pull #S.outcome #(T.state E.local) draws (SW.after b k z x p) valid;
  let one (v:S.outcome{valid (advance v)}) : Lemma (G.expect (branch v) test == prob (advance v)) =
    Reach.initial client i j b profile k z x p v;
    let pc = A.start z (A.receipt z x p v) in let post = advance v in
    let d = A.until client b k a profile pc z.skip z.fuel post in
    fold client b k a profile pc z.skip z.fuel post stop;
    R.exact client i j b profile k a hash pc z.skip z.fuel post;
    D.supported_all d (fun t -> G.expect (D.Return (A.tagged v t)) test == stop (fst t) (snd t));
    bind_as d (fun t -> D.Return (A.tagged v t)) test (fun t -> stop (fst t) (snd t));
    assert (A.branch b k a z x p v == D.map #A.frontier #A.path (A.tagged v)
      (A.until client b k a profile (A.start z (A.receipt z x p v)) z.skip z.fuel (SW.after b k z x p v))) by (FStar.Tactics.trefl ());
    assert (G.expect (branch v) test == G.expect d (fun t -> stop (fst t) (snd t)));
    assert (G.expect (branch v) test == U.fold client b k a profile stop pc z.skip z.fuel post) in
  FStar.Classical.forall_intro one;
  D.supported_mono draws (fun v -> valid (SW.after b k z x p v))
    (fun v -> G.expect (branch v) test == G.expect (D.Return (advance v)) prob);
  equal draws (fun v -> G.expect (branch v) test) (fun v -> G.expect (D.Return (advance v)) prob);
  G.bind draws branch test; G.bind draws (fun v -> D.Return (advance v)) prob;
  D.bind_ext draws (fun v -> D.Return (advance v)) (fun v -> D.Return (SW.after b k z x p v));
  assert (D.map (advance) draws == step);
  assert (G.expect (A.joint b k a z x p policy) test == G.expect step prob);
  D.supported_all step (fun u -> G.expect (next u) (G.indicator (Hit.hit hash (i,j))) == prob u);
  bind_as step next (G.indicator (Hit.hit hash (i,j))) prob;
  assert (T.follow b k z.st (T.run b k a z.fuel) (Some (N.Drive client z.offered z.cap)) ==
    D.bind (T.step b k z.st (N.Drive client z.offered z.cap)) (T.run b k a z.fuel)) by (FStar.Tactics.trefl ())

module V = Atlas.KeySchedule.ActiveOfferRefresh
module Native = Atlas.KeySchedule.ActiveOfferRefreshNative
module Gate = Atlas.KeySchedule.ActivePairGate
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Dispatch = Atlas.KeySchedule.ActiveEndpointStartup
module Client = Atlas.KeySchedule.ActivePairClientDomain
module L = FStar.List.Tot

let gated i j (t:A.path) = match snd (snd t) with
  | J.Guess st ch _ -> Gate.eligible (i,j) st ch | _ -> false

let after client b k a d f x p hash i j (v:V.path) =
  if gated i j (fst v) then G.probability (Native.resumed client b k a d f x p v) (Hit.hit hash (i,j)) else 0.0R

private let spread client blank d codec policy (t:A.path) :
  Lemma (D.supported (V.branch client blank d codec policy t) (fun v -> fst v == t)) =
  let law = V.draws (V.select client d codec (snd (A.report client blank (snd t)))) policy in
  D.supported_all law (fun s -> fst (V.tagged t s) == t);
  D.supported_map #V.sampled #V.path law (V.tagged t) (fun v -> fst v == t)

let refresh #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (b:N.limits) a hash (i j:nat) (prior:D.dist A.path) :
  Lemma (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let d = Alias.directory bs in
    G.expect prior (score b k a hash i j) ==
    G.expect (V.joint client blank d f.hello f.policy prior) (after client b k a d f.hello f.x f.p256 hash i j)) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in
  let visit = V.branch client blank d f.hello f.policy in let run = Native.resumed client b k a d f.hello f.x f.p256 in
  let charged = after client b k a d f.hello f.x f.p256 hash i j in let initial = score b k a hash i j in
  let one (t:A.path) : Lemma (G.expect (visit t) charged == initial t) =
    spread client blank d f.hello f.policy t;
    if gated i j t then (
      Native.native keys bs f clock tail () client blank b a (D.Return t);
      let law = visit t in let prob v = G.probability (run v) (Hit.hit hash (i,j)) in
      D.supported_mono law (fun v -> fst v == t) (fun v -> charged v == prob v); equal law charged prob;
      D.supported_all law (fun v -> G.expect (run v) (G.indicator (Hit.hit hash (i,j))) == prob v);
      bind_as law run (G.indicator (Hit.hit hash (i,j))) prob;
      let J.Guess st ch rem = snd (snd t) in
      assert (D.bind (visit t) run == A.resumed client b k a t);
      assert (initial t == G.probability (A.resumed client b k a t) (Hit.hit hash (i,j))))
    else (
      D.supported_mono (visit t) (fun v -> fst v == t) (fun v -> charged v == 0.0R);
      let rec zero (#s:Type0) (l:D.dist s) (h:s -> GTot real) :
        Lemma (requires D.supported l (fun v -> h v == 0.0R)) (ensures G.expect l h == 0.0R) (decreases l) =
        match l with | D.Choice x y | D.Weighted _ x y -> zero x h; zero y h | _ -> () in
      zero (visit t) charged;
      match snd (snd t) with | J.Guess _ _ _ | J.Drive _ _ _ _ _ | J.Ended _ -> ()) in
  FStar.Classical.forall_intro one; D.supported_all prior (fun t -> G.expect (visit t) charged == initial t);
  bind_as prior visit charged initial

let startup_law #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client b nm (z:Z.cut client (f.profiles nm){Dispatch.select z.ep /\ z.st.world.work_left > 0}) pr parse db :
  Lemma (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in
    D.map #S.outcome #(T.state E.local) (SW.after b k z f.x f.p256) (Init.sample f.policy z.st.world.rng) ==
    T.step b k z.st (N.Drive client z.offered z.cap)) =
  Atlas.KeySchedule.ActiveClassicalStartupCut.cut keys bs f clock tail b client z.offered z.cap z.st z.cell z.ticks z.ep pr parse db;
  D.bind_ext #S.outcome #(T.state E.local) (Init.sample f.policy z.st.world.rng)
    (fun v -> D.Return (Atlas.KeySchedule.ActiveSharedRefresh.advance b (EP.kernel keys bs f clock tail ()) client z.offered z.cap z.st z.cell
      (Atlas.KeySchedule.ActiveSharedStartup.quantum z.ticks z.ep f.x f.p256 (min z.offered (B.length z.cell.pending)) z.cap v)))
    (fun v -> D.Return (SW.after b (EP.kernel keys bs f clock tail ()) z f.x f.p256 v))

let classical #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (i:nat) (j:nat{i < j}) (b:N.limits) a hash nm
  (z:Z.cut client (f.profiles nm){Dispatch.select z.ep /\ z.st.world.work_left > 0}) pr parse db :
  Lemma (requires (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in
    U.dispatch (f.profiles nm) k /\ Client.admissible k /\ X.realizes f.x /\ P.realizes_p256 f.p256 /\
    L.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st /\ Names.tracks k z.st.world))
    (ensures (let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in
      G.probability (T.follow b k z.st (T.run b k a z.fuel) (Some (N.Drive client z.offered z.cap))) (Hit.hit hash (i,j)) ==
      G.expect (V.joint client blank d f.hello f.policy (A.joint b k a z f.x f.p256 f.policy))
        (after client b k a d f.hello f.x f.p256 hash i j))) =
  let k = EP.kernel keys bs f clock tail () in
  startup_law keys bs f clock tail () client b nm z pr parse db;
  exact client i j b (f.profiles nm) (EP.kernel keys bs f clock tail ()) a hash z f.x f.p256 f.policy;
  refresh keys bs f clock tail () client blank b a hash i j (A.joint b k a z f.x f.p256 f.policy)

// Restrict the *score*, not the distribution: a zero-weight draw can
// still belong to structural support and have a nonzero continuation.
let live_after client b k a d f x p hash i j (v:V.path) =
  if 0.0R <. score b k a hash i j (fst v) then after client b k a d f x p hash i j v else 0.0R

private let rec nonnegative (#s:Type0) (d:D.dist s) (test:s -> GTot bool) :
  Lemma (0.0R <=. G.probability d test) (decreases d) =
  match d with | D.Return x -> if test x then () else ()
  | D.Choice l r | D.Weighted _ l r -> nonnegative l test; nonnegative r test | D.Abort -> ()

let positive #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (b:N.limits) a hash i j (prior:D.dist A.path) :
  Lemma (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let d = Alias.directory bs in
    G.expect prior (score b k a hash i j) ==
    G.expect (V.joint client blank d f.hello f.policy prior) (live_after client b k a d f.hello f.x f.p256 hash i j)) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let initial = score b k a hash i j in
  let visit = V.branch client blank d f.hello f.policy in
  let before = after client b k a d f.hello f.x f.p256 hash i j in let live = live_after client b k a d f.hello f.x f.p256 hash i j in
  let one (t:A.path) : Lemma (G.expect (visit t) live == initial t) =
    refresh keys bs f clock tail () client blank b a hash i j (D.Return t);
    assert (G.expect (visit t) before == initial t);
    spread client blank d f.hello f.policy t;
    if 0.0R <. initial t then (
      D.supported_mono (visit t) (fun v -> fst v == t) (fun v -> live v == before v); equal (visit t) live before)
    else (
      let (_,cut) = snd t in
      (match cut with | J.Guess st ch rem ->
        nonnegative (T.follow b k st (T.run b k a rem) ch) (Hit.hit hash (i,j))
      | _ -> ());
      assert (initial t == 0.0R);
      D.supported_mono (visit t) (fun v -> fst v == t) (fun v -> live v == 0.0R);
      equal (visit t) live (fun _ -> 0.0R);
      let rec zero (#s:Type0) (law:D.dist s) : Lemma (G.expect law (fun _ -> 0.0R) == 0.0R) (decreases law) =
        match law with | D.Choice l r | D.Weighted _ l r -> zero l; zero r | _ -> () in
      zero (visit t)) in
  FStar.Classical.forall_intro one; D.supported_all prior (fun t -> G.expect (visit t) live == initial t);
  bind_as prior visit live initial
