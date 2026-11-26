module Atlas.KeySchedule.ActiveOfferReachability

module A = Atlas.KeySchedule.ActiveSharedOffer
module R = Atlas.KeySchedule.ActivePairOfferResidual
module J = Atlas.KeySchedule.ActivePairOfferJournal
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module B = TLS13.Bytes
module D = SSProve.Distribution
module SZ = FStar.SizeT

let good client i j limit k p (v:A.frontier) = R.good client i j limit k p (fst v) (snd v)

let rec frontier (client:N.sid) (i j limit:nat) (b:N.limits) (p:U.profile) (k:R.kernel p) (a:N.strategy)
  (x:W.local) (gap fuel:nat) (st:T.state E.local{R.budgeted client i j limit k p x gap fuel st}) :
  Lemma (ensures D.supported (A.until client b k a p x gap fuel st) (good client i j limit k p))
    (decreases W.rank x.progress) =
  let pred = good client i j limit k p in let d = J.until client b k a gap fuel st in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r u = A.until client b k a p v g r u in
  let visit = A.route client b k p x next in
  let one (z:J.boundary E.local{R.good client i j limit k p x z}) : Lemma (D.supported (visit z) pred) =
    match z with | J.Ended _ | J.Guess _ _ _ -> () | J.Drive u o cap g r ->
    R.live_step client i j limit b p k x u o cap g r;
    match u.world.at client with | None -> () | Some c ->
    let input = B.take (min o (B.length c.pending)) c.pending in
    match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with | None -> () | Some (v,_) ->
    let law = T.step b k u (N.Drive client o cap) in let reach = R.budgeted client i j limit k p v g r in
    let ih (post:T.state E.local{reach post}) : Lemma (D.supported (next v g r post) pred) =
      frontier client i j limit b p k a v g r post in
    FStar.Classical.forall_intro ih;
    D.supported_mono law reach (fun post -> D.supported (next v g r post) pred);
    D.supported_bind law (next v g r) pred in
  R.supported client i j b k a p x gap fuel st; FStar.Classical.forall_intro one;
  D.supported_mono d (R.good client i j limit k p x) (fun z -> D.supported (visit z) pred);
  D.supported_bind d visit pred;
  assert_norm (A.until client b k a p x gap fuel st == D.bind (J.until client b k a gap fuel st)
    (A.route client b k p x (fun v g r u -> A.until client b k a p v g r u)))

module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Start = Atlas.KeySchedule.ActivePairStartupResidual
module Native = Atlas.KeySchedule.ActiveSharedWait
module Init = Atlas.KeySchedule.ActiveClientStart
module S = Atlas.KeySchedule.ClientStartupSampling
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module Q = Atlas.KeySchedule.ActiveSharedStartup
module Gate = Atlas.KeySchedule.ActivePairGate
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Pos = Atlas.KeySchedule.ActivePairPositions
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module Reach = Atlas.KeySchedule.ActivePairOfferReach
module Names = Atlas.KeySchedule.ActiveSessionNames
module Log = Atlas.KeySchedule.ActiveCut
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let private_start (x:X.functions) (p:P.p256_public_function) cfg (v:S.outcome{not TLS13.KEX.client_offers_hybrid}) =
  match Init.unpack v with | Some r,Some sk,Some aux -> Some (Init.start x p cfg r sk aux) | _ -> None

let historical client i (s:option CS.handshake_start) (st:T.state E.local) =
  i < L.length st.past /\ Pos.start client i (Trace.trace E.project st.past) == s

private let stable client i s b k (st:T.state E.local{historical client i s st}) act :
  Lemma (D.supported (T.step b k st act) (historical client i s)) =
  Gate.suffix_step b k st act;
  let one (u:T.state E.local) : Lemma (Gate.extends st.past u ==> historical client i s u) =
    if Gate.extends st.past u then eliminate exists later. u.past == L.append later st.past with (
      LP.map_append (Trace.tick E.project) later st.past; LP.append_length later st.past;
      Trace.logs E.project st.past; Gate.fixed (Trace.trace E.project later) (Trace.trace E.project st.past) i) in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.step b k st act) (Gate.extends st.past) (historical client i s)

let initial client i j b profile (k:R.kernel profile) (z:Cut.cut client profile{Start.viable client i j profile k z})
  (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) (v:S.outcome) :
  Lemma (let post = Native.after b k z x p v in let loc = A.start z (A.receipt z x p v) in
    T.invariant k post /\ Names.tracks k post.world ==>
      R.budgeted client i j (i+1+z.fuel) k profile loc z.skip z.fuel post /\
      historical client i (private_start x p profile.cfg v) post) =
  let r,sk,aux = Init.unpack v in let n = Cut.available z in let work = min b.N.per_drive z.st.world.work_left in
  let q = Q.quantum z.ticks z.ep x p n z.cap v in let post = Native.after b k z x p v in
  let tick = Log.Ran client z.cell (B.take n z.cell.pending) z.cap work q in
  Trace.logs E.project z.st.past;
  assert (Pos.at i (Trace.trace E.project post.past) == Some (Trace.tick E.project tick));
  Steps.started profile.cfg z.ticks z.ep x p r sk aux (SZ.v profile.network) n z.cap;
  Atlas.KeySchedule.ActivePairStartupGame.agrees z.ticks z.ep x p n z.cap r sk aux;
  let loc = A.start z (A.receipt z x p v) in
  assert (L.length post.past == i+1 /\ Reach.born client i post);
  assert (Atlas.KeySchedule.ActiveSessionChain.last client post.past ==
    Some (N.Client,z.cell.intended,q.local',q.outcome = N.Running));
  assert (U.tracked client profile loc post);
  (match r,sk,aux with | Some _,Some _,Some _ -> () | _,_,_ -> ());
  assert (R.last_live client loc post);
  assert (T.invariant k post /\ Names.tracks k post.world ==> R.reachable client i j k profile loc z.skip post);
  match r,sk,aux with | Some _,Some _,Some _ -> () | _,_,_ -> ()

let tracked client i j limit k (profile:U.profile) x p (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:A.path) =
  good client i j limit k profile (snd path) /\
  historical client i (private_start x p profile.cfg (fst path)) (J.state_at (snd (snd path)))

let paths client i j b profile (k:R.kernel profile) a (z:Cut.cut client profile{Start.viable client i j profile k z})
  (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) policy :
  Lemma (requires D.map #S.outcome #(T.state E.local) (Native.after b k z x p) (Init.sample policy z.st.world.rng) ==
    T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures D.supported (A.joint b k a z x p policy) (tracked client i j (i+1+z.fuel) k profile x p ())) =
  let limit = i+1+z.fuel in let draws = Init.sample policy z.st.world.rng in let post = Native.after b k z x p in
  let valid (u:T.state E.local) = T.invariant k u /\ Names.tracks k u.world in
  let act = N.Drive client z.offered z.cap in let step = T.step b k z.st act in
  D.supported_mono step (fun u -> T.invariant k z.st ==> T.invariant k u) (T.invariant k);
  Names.step b k z.st.world act; Start.pull step (fun (u:T.state E.local) -> u.world) (Names.tracks k);
  D.supported_conj step (T.invariant k) (fun u -> Names.tracks k u.world);
  Start.pull #S.outcome #(T.state E.local) draws (Native.after b k z x p) valid;
  let pred = tracked client i j limit k profile x p () in let branch = A.branch b k a z x p in
  let one (v:S.outcome{valid (post v)}) : Lemma (D.supported (branch v) pred) =
    let loc = A.start z (A.receipt z x p v) in let d = A.until client b k a profile loc z.skip z.fuel (post v) in
    let s = private_start x p profile.cfg v in let inv = historical client i s in
    initial client i j b profile k z x p v;
    frontier client i j limit b profile k a loc z.skip z.fuel (post v);
    introduce forall u act. inv u ==> D.supported (T.step b k u act) inv with (if inv u then stable client i s b k u act);
    A.preserve client b k a profile inv loc z.skip z.fuel (post v);
    D.supported_conj d (good client i j limit k profile) (fun t -> inv (J.state_at (snd t)));
    D.supported_mono d (fun t -> good client i j limit k profile t /\ inv (J.state_at (snd t))) (fun t -> pred (A.tagged v t));
    D.supported_map #A.frontier #A.path d (A.tagged v) pred in
  FStar.Classical.forall_intro one;
  D.supported_mono draws (fun v -> valid (Native.after b k z x p v)) (fun v -> D.supported (branch v) pred);
  D.supported_bind draws branch pred

module Refresh = Atlas.KeySchedule.ActiveOfferRefresh
module Sel = Atlas.KeySchedule.ActivePairRefreshWait
module Pair = Atlas.KeySchedule.ActivePairCut
module H = Atlas.KeySchedule.ActivePairHello
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Material = Atlas.KeySchedule.ActivePairRefreshMaterial
open FStar.Real

let charged client i j (limit:nat) b profile (k:R.kernel profile) a hash blank directory codec (x:X.functions) p
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:A.path) =
  let v,(prior,z) = path in
  0.0R <. R.stop b k a hash i j prior z ==>
    (match Init.unpack v,z with | (Some random,Some sk,Some aux),J.Guess st (Some (N.Drive server o cap)) rem ->
      let ts = Trace.trace E.project st.past in let raw = Init.start x p profile.cfg random sk aux in
      Pos.start client i ts == Some raw /\ Pos.ticket i ts == Some (x.X.public sk) /\
      (forall (out:Flight.receipt). Some? out.issued ==> Setup.initial out prior == Setup.Offer prior) /\
      (match Refresh.select client directory codec (U.leaf client blank z) with | None -> True | Some plan ->
        plan.peer == x.public sk)
    | _ -> False)

let charged_at client (i:nat) (j:nat{i < j}) limit b profile (k:R.kernel profile) a hash blank directory codec
  (x:X.functions{X.realizes x}) p (_:unit{not TLS13.KEX.client_offers_hybrid})
  (path:A.path{tracked client i j limit k profile x p () path}) :
  Lemma (charged client i j limit b profile k a hash blank directory codec x p () path) =
  let v,(prior,z) = path in
  if 0.0R <. R.stop b k a hash i j prior z then (
    let J.Guess st ch rem = z in assert (Gate.eligible (i,j) st ch);
    let Some (N.Drive server o cap) = ch in let Some c = st.world.at server in
    let ts = Trace.trace E.project st.past in
    assert (Reach.born client i st);
    let Some (Log.Ran sid cell data n work q) = Pos.at i ts in assert (sid == client);
    assert (Pos.gate (Pos.ticket i ts) c.side c.local.conn);
    assert (Some? (Pos.ticket i ts));
    let Some random,Some sk,Some aux = Init.unpack v in
    assert (Pos.ticket i ts == Some (x.public sk));
    assert (Pos.start client i ts == Some (Init.start x p profile.cfg random sk aux));
    Pos.selected c.local.conn sk;
    Material.live_prefix client i j b profile k a hash prior limit st server o cap rem;
    Refresh.visible_plan client blank directory codec z;
    assert (Refresh.select client directory codec (U.leaf client blank z) == Refresh.select client directory codec (J.project z));
    (match Refresh.select client directory codec (J.project z) with | None -> () | Some plan ->
      Refresh.selected_flight client directory codec st.world server o cap rem plan;
      assert (H.peer_selected c.local.conn plan.peer /\ H.classical c.local.conn sk);
      (match c.local.conn.cs_model.model_handshake.hs_client_hello with | Some _ -> () | None -> false_elim ());
      assert (plan.peer == x.public sk));
    assert (charged client i j limit b profile k a hash blank directory codec x p () path) by
      (FStar.Tactics.norm [delta_only [`%charged]; iota; zeta]; FStar.Tactics.smt ()))

let consistent b k a hash i j x (path:Refresh.path) =
  let (_, (loc,z)),sample = path in
  match sample with | Refresh.Skipped -> True | Refresh.Attempt plan draw ->
    0.0R <. R.stop b k a hash i j loc z ==> not (Flight.probe_mismatch x plan.peer draw)

private let attempted (plan:Refresh.plan) policy (pred:Refresh.sampled -> prop) :
  Lemma (requires forall draw. pred (Refresh.Attempt plan draw))
    (ensures D.supported (Refresh.draws (Some plan) policy) pred) =
  D.supported_all #Atlas.KeySchedule.ActiveSharedRefresh.draw
    (Atlas.KeySchedule.RandomTrace.ideal_source policy (Init.representative plan.hist) 128)
    (fun draw -> pred (Refresh.Attempt plan draw));
  D.supported_map #Atlas.KeySchedule.ActiveSharedRefresh.draw #Refresh.sampled
    (Atlas.KeySchedule.RandomTrace.ideal_source policy (Init.representative plan.hist) 128) (Refresh.Attempt plan) pred;
  assert (Refresh.draws (Some plan) policy == D.map #Atlas.KeySchedule.ActiveSharedRefresh.draw #Refresh.sampled
    (Refresh.Attempt plan) (Atlas.KeySchedule.RandomTrace.ideal_source policy (Init.representative plan.hist) 128))
    by (FStar.Tactics.trefl ())

let joint client (i:nat) (j:nat{i < j}) b profile (k:R.kernel profile) a hash blank directory codec
  (z:Cut.cut client profile{Start.viable client i j profile k z})
  (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) policy :
  Lemma (requires D.map #S.outcome #(T.state E.local) (Native.after b k z x p) (Init.sample policy z.st.world.rng) ==
    T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures D.supported (Refresh.joint client blank directory codec policy (A.joint b k a z x p policy))
      (consistent b k a hash i j x)) =
  let prior = A.joint b k a z x p policy in let visit = Refresh.branch client blank directory codec policy in
  let ok = consistent b k a hash i j x in let limit = i+1+z.fuel in
  let reach = tracked client i j limit k profile x p () in
  paths client i j b profile k a z x p policy;
  let one (t:A.path{reach t}) : Lemma (D.supported (visit t) ok) =
    charged_at client i j limit b profile k a hash blank directory codec x p () t;
    let sel = Refresh.select client directory codec (snd (A.report client blank (snd t))) in
    let test s = ok (Refresh.tagged t s) in
    (match sel with | None -> assert (D.supported (Refresh.draws sel policy) test) | Some plan ->
      let no draw : Lemma (test (Refresh.Attempt plan draw)) =
        let v,(prior,z) = t in
        if 0.0R <. R.stop b k a hash i j prior z then (
          let Some _,Some sk,Some _ = Init.unpack v in
          let J.Guess _ (Some (N.Drive _ _ _)) _ = z in
          assert (sel == Refresh.select client directory codec (U.leaf client blank z));
          assert (plan.peer == x.public sk); Flight.honest_probe x sk draw) in
      FStar.Classical.forall_intro no;
      attempted plan policy test);
    D.supported_mono (Refresh.draws sel policy) test (fun s -> ok (Refresh.tagged t s));
    D.supported_map #Refresh.sampled #Refresh.path (Refresh.draws sel policy) (Refresh.tagged t) ok in
  FStar.Classical.forall_intro one;
  D.supported_mono prior reach (fun t -> D.supported (visit t) ok); D.supported_bind prior visit ok

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Domain = Atlas.KeySchedule.ActivePairClientDomain
module Dispatch = Atlas.KeySchedule.ActiveEndpointStartup

let classical #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail
  (_:unit{not TLS13.KEX.client_offers_hybrid}) client (i:nat) (j:nat{i < j}) (b:N.limits) a hash blank nm
  (z:Cut.cut client (f.profiles nm){Dispatch.select z.ep /\ z.st.world.work_left > 0}) pr parse db :
  Lemma (requires (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in
    U.dispatch (f.profiles nm) k /\ Domain.admissible k /\ X.realizes f.x /\ P.realizes_p256 f.p256 /\
    L.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st /\ Names.tracks k z.st.world))
    (ensures (let k = EP.kernel keys bs f clock tail () in
      D.supported (Refresh.joint client blank (Alias.directory bs) f.hello f.policy (A.joint b k a z f.x f.p256 f.policy))
        (consistent b k a hash i j f.x))) =
  let k = EP.kernel keys bs f clock tail () in
  Atlas.KeySchedule.ActiveClassicalStartupCut.cut keys bs f clock tail b client z.offered z.cap z.st z.cell z.ticks z.ep pr parse db;
  D.bind_ext #S.outcome #(T.state E.local) (Init.sample f.policy z.st.world.rng)
    (fun v -> D.Return (Atlas.KeySchedule.ActiveSharedRefresh.advance b (EP.kernel keys bs f clock tail ()) client z.offered z.cap z.st z.cell
      (Q.quantum z.ticks z.ep f.x f.p256 (min z.offered (B.length z.cell.pending)) z.cap v)))
    (fun v -> D.Return (Native.after b (EP.kernel keys bs f clock tail ()) z f.x f.p256 v));
  joint client i j b (f.profiles nm) (EP.kernel keys bs f clock tail ()) a hash blank (Alias.directory bs) f.hello z f.x f.p256 f.policy
