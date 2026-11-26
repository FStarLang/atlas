module Atlas.KeySchedule.ActiveOfferRefreshNative

module R = Atlas.KeySchedule.ActiveOfferRefresh
module A = Atlas.KeySchedule.ActiveSharedOffer
module SW = Atlas.KeySchedule.ActiveSharedWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module V = Atlas.KeySchedule.ActivePairRefreshWait
module N = Atlas.KeySchedule.ActiveHandshake
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module F = Atlas.KeySchedule.ActiveClassicalFlight
module S = Atlas.KeySchedule.ActiveSharedRefresh
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module B = TLS13.Bytes
module SZ = FStar.SizeT
module RNG = Atlas.KeySchedule.RandomTrace
module Init = Atlas.KeySchedule.ActiveClientStart
module D = SSProve.Distribution
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module Hello = Atlas.KeySchedule.ActivePairHello
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module DH = Atlas.KeySchedule.DH
module K = Atlas.KeySchedule.ActiveServerClock

let reply (directory:N.directory) (f:F.functions) (x:X.functions{X.realizes x})
  (p:P.p256_public_function{P.realizes_p256 p}) (ep:L.local{F.selected directory ep})
  (peer:TLS13.Crypto.Spec.x25519_public{Hello.peer_selected ep.conn peer}) (av cap:nat)
  (draw:S.draw) :
  Lemma (requires not (Flight.probe_mismatch x peer draw))
    (ensures (let L.Server (K.Tick ticks) = ep.pc in let q = F.emit directory f x p ep av cap draw in
      let build = R.builder f ep.conn in let receipt:Flight.receipt = match draw with | None -> Flight.failed | Some v ->
        Flight.finish build (Flight.probe x peer) (SH.send_room ep.conn) cap ticks (FStar.Seq.slice v 0 32)
          (DH.encode (x.public (Flight.exponent v))) in
      receipt.reply == N.Output q.emitted q.outcome /\
      (match receipt.issued with | None -> True | Some (_,raw) -> q.local'.conn.cs_model.model_handshake.hs_transcript == raw))) =
  let st = ep.conn in let L.Server (K.Tick ticks) = ep.pc in
  let pc,base = F.result directory f x p st ticks av cap draw in
  let q = F.emit directory f x p ep av cap draw in
  assert (q.emitted == base.emitted /\ q.outcome == base.outcome /\ q.local'.conn == base.local');
  assert (SH.refresh st draw ticks av cap == Some (pc,base));
  match Atlas.KeySchedule.ServerHelloSampling.decide true draw with
  | Some why -> (match draw with | None | Some _ -> ())
  | None -> let Some v = draw in let seed = Flight.exponent v in
    if None? (x.shared seed peer) then (
      Hello.rejected_peer st peer x v cap av ticks;
      assert (Some? (SH.selection st v)))
    else (
      Hello.accepted_peer st peer x v cap av ticks;
      let Some (_,sent) = SH.quantum st v ticks av cap in
      let build = R.builder f st in let random = FStar.Seq.slice v 0 32 in
      DH.roundtrip (x.public seed);
      assert (build random (x.public seed) == Hello.produce (Hello.header_of st) random (x.public seed));
      if SH.send_room st then assert (sent == base))

private let replay_law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel L.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:L.local{F.selected (Alias.directory bs) ep})
  (h:N.rng_history) (input:B.bytes) (av:nat{av == B.length input}) (cap:nat) (work:pos) :
  Lemma (D.map #S.draw #(N.quantum L.local N.Server av cap) (F.emit (Alias.directory bs) f.hello f.x f.p256 ep av cap)
    (RNG.ideal_source f.policy (Init.representative h) 128) ==
    (EP.kernel keys bs f clock tail ()).drive N.Server ep h input cap work) =
  Atlas.KeySchedule.ActiveClassicalPreplay.dispatch_law keys bs f clock tail () ep h input cap work;
  Atlas.KeySchedule.ActiveClassicalRefreshCut.draw_map #(N.quantum L.local N.Server (B.length input) cap)
    (F.emit (Alias.directory bs) f.hello f.x f.p256 ep (B.length input) cap)
    (RNG.ideal_source f.policy) f.policy (Init.representative h);
  assert (D.map #S.draw #(N.quantum L.local N.Server av cap) (F.emit (Alias.directory bs) f.hello f.x f.p256 ep av cap)
    (RNG.ideal_source f.policy (Init.representative h) 128) == (EP.kernel keys bs f clock tail ()).drive N.Server ep h input cap work)
    by (FStar.Tactics.grewrite (quote av) (quote (B.length input)); FStar.Tactics.smt ())

let classical (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel L.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (i o cap:nat)
  (st:T.state L.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:N.cell L.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server /\ F.selected (Alias.directory bs) c.local}) :
  Lemma (let run = F.emit (Alias.directory bs) f.hello f.x f.p256 c.local (min o (B.length c.pending)) cap in
     D.map #S.draw #(T.state L.local) (fun draw -> S.advance b (EP.kernel keys bs f clock tail ()) i o cap st c (run draw))
       (RNG.ideal_source f.policy (Init.representative st.world.rng) 128) == T.step b (EP.kernel keys bs f clock tail ()) st (N.Drive i o cap)) =
    match c.side with | N.Client -> false_elim () | N.Server ->
    assert (D.map #S.draw #(N.quantum L.local c.side (min o (B.length c.pending)) cap)
      (F.emit (Alias.directory bs) f.hello f.x f.p256 c.local (min o (B.length c.pending)) cap)
      (RNG.ideal_source f.policy (Init.representative st.world.rng) 128) ==
      (EP.kernel keys bs f clock tail ()).drive c.side c.local st.world.rng (B.take (min o (B.length c.pending)) c.pending)
        cap (min b.per_drive st.world.work_left))
      by (FStar.Tactics.grewrite (quote c.side) (quote N.Server);
          FStar.Tactics.exact (quote (replay_law keys bs f clock tail () c.local st.world.rng
            (B.take (min o (B.length c.pending)) c.pending) (min o (B.length c.pending)) cap (min b.per_drive st.world.work_left))));
    S.native_marginal #S.draw b (EP.kernel keys bs f clock tail ()) i o cap st c
      (F.emit (Alias.directory bs) f.hello f.x f.p256 c.local (min o (B.length c.pending)) cap)
      (RNG.ideal_source f.policy (Init.representative st.world.rng) 128)

let successor (b:N.limits) (k:N.kernel L.local) (d:N.directory) (f:F.functions)
  (x:X.functions) (p:P.p256_public_function) (i o cap:nat)
  (st:T.state L.local{cap <= st.world.output_left})
  (c:N.cell L.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server /\ F.selected d c.local})
  (v:S.draw) =
  S.advance b k i o cap st c (F.emit d f x p c.local (min o (B.length c.pending)) cap v)

let replay (client:N.sid) (b:N.limits) (k:N.kernel L.local) (a:N.strategy)
  (d:N.directory) (f:F.functions) (x:X.functions) (p:P.p256_public_function)
  (z:J.boundary L.local) (v:R.sampled) : D.dist (T.state L.local) =
  match v, z with
  | R.Attempt _ draw, J.Guess st (Some (N.Drive i o cap)) rem ->
    (match st.world.at i with | Some c -> if c.live && c.side = N.Server && cap <= st.world.output_left && F.selected d c.local then
      T.run b k a rem (successor b k d f x p i o cap st c draw)
      else J.resume client b k a z | None -> J.resume client b k a z)
  | _ -> J.resume client b k a z

let turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel L.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (client:N.sid) (blank:L.local) (b:N.limits) (a:N.strategy) (z:J.boundary L.local) :
  Lemma (let d = Alias.directory bs in let k = EP.kernel keys bs f clock tail () in
    D.bind (R.draws (R.select client d f.hello (V.visible client blank (J.project z))) f.policy)
      (replay client b k a d f.hello f.x f.p256 z) == J.resume client b k a z) =
  let d = Alias.directory bs in let k = EP.kernel keys bs f clock tail () in
  let sel = R.select client d f.hello (J.project z) in let go = replay client b k a d f.hello f.x f.p256 z in
  R.visible_plan client blank d f.hello z;
  match sel with | None -> () | Some plan ->
  let J.Guess st (Some (N.Drive i o cap)) rem = z in
  R.selected_cell client d f.hello st.world i o cap rem plan;
  let Some c = st.world.at i in
  assert (c.live /\ c.side == N.Server /\ cap <= st.world.output_left /\ st.world.work_left > 0 /\ F.selected d c.local /\ plan.hist == st.world.rng);
  let dist = RNG.ideal_source f.policy (Init.representative st.world.rng) 128 in
  let next = successor b k d f.hello f.x f.p256 i o cap st c in let run = T.run b k a rem in
  classical keys bs f clock tail () b i o cap st c;
  D.bind_ext #S.draw #(T.state L.local) dist (fun v -> D.Return (next v))
    (fun v -> D.Return (S.advance b (EP.kernel keys bs f clock tail ()) i o cap st c
      (F.emit (Alias.directory bs) f.hello f.x f.p256 c.local (min o (B.length c.pending)) cap v)));
  assert (D.map #S.draw #(T.state L.local) next dist == T.step b k st (N.Drive i o cap));
  assert (J.resume client b k a z == D.bind (T.step b k st (N.Drive i o cap)) run);
  assert (R.draws (Some plan) f.policy == D.map #S.draw #R.sampled (R.Attempt plan)
    (RNG.ideal_source f.policy (Init.representative plan.hist) 128))
    by (FStar.Tactics.norm [delta_only [`%R.draws];iota;zeta]; FStar.Tactics.trefl ());
  SW.flatten #S.draw #R.sampled #(T.state L.local) dist (R.Attempt plan) go;
  SW.flatten #S.draw #(T.state L.local) #(T.state L.local) dist next run;
  D.bind_ext #S.draw #(T.state L.local) dist (fun v -> go (R.Attempt plan v)) (fun v -> run (next v))

let resumed client b k a d f x p (path:R.path) =
  replay client b k a d f x p (snd (snd (fst path))) (snd path)

let agrees client blank d f (x:X.functions) (p:P.p256_public_function) db (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) =
  let a,v = path in let stop = R.projection client blank x db () path in
  match v,stop with
  | R.Skipped,SSProve.Stopped.Normal ((_,None),_) -> True
  | R.Attempt plan draw,SSProve.Stopped.Normal ((_,Some receipt),_) ->
    Flight.probe_mismatch x plan.peer draw \/
    (match snd (snd a) with | J.Guess st (Some (N.Drive i o cap)) _ ->
      (match st.world.at i with | Some c -> if F.selected d c.local then
        (let q = F.emit d f x p c.local (min o (B.length c.pending)) cap draw in
         receipt.Flight.reply == N.Output q.emitted q.outcome /\ (match receipt.Flight.issued with | None -> True
           | Some (_,raw) -> q.local'.conn.cs_model.model_handshake.hs_transcript == raw))
        else False | _ -> False)
     | _ -> False)
  | _ -> False

let replies client blank d f (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p})
  policy db (_:unit{not TLS13.KEX.client_offers_hybrid}) (prior:D.dist A.path) :
  Lemma (D.supported (R.joint client blank d f policy prior) (agrees client blank d f x p db ())) =
  let each (path:R.path) : Lemma (R.selected_on client blank d f path ==> agrees client blank d f x p db () path) =
    if R.selected_on client blank d f path then (
      let a,v = path in let z = snd (snd a) in R.visible_plan client blank d f z;
      match v with | R.Skipped -> () | R.Attempt plan draw ->
      let J.Guess st (Some (N.Drive i o cap)) rem = z in
      R.selected_cell client d f st.world i o cap rem plan;
      R.selected_flight client d f st.world i o cap rem plan;
      let Some c = st.world.at i in
      if not (Flight.probe_mismatch x plan.peer draw) then (
        reply d f x p c.local plan.peer (min o (B.length c.pending)) cap draw;
        match draw with | None | Some _ -> ())) in
  FStar.Classical.forall_intro each; R.selection client blank d f policy prior;
  D.supported_mono (R.joint client blank d f policy prior) (R.selected_on client blank d f) (agrees client blank d f x p db ())

let native (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel L.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (client:N.sid) (blank:L.local) (b:N.limits) (a:N.strategy) (prior:D.dist A.path) :
  Lemma (let d = Alias.directory bs in let k = EP.kernel keys bs f clock tail () in
    D.bind (R.joint client blank d f.hello f.policy prior) (resumed client b k a d f.hello f.x f.p256) ==
    D.bind prior (A.resumed client b k a)) =
  let d = Alias.directory bs in let k = EP.kernel keys bs f clock tail () in
  let draws (z:A.path) = R.draws (R.select client d f.hello (snd (A.report client blank (snd z)))) f.policy in
  let branch = R.branch client blank d f.hello f.policy in let finish = resumed client b k a d f.hello f.x f.p256 in
  let each (z:A.path) : Lemma (D.bind (branch z) finish == A.resumed client b k a z) =
    let journal = snd (snd z) in let go = replay client b k a d f.hello f.x f.p256 journal in
    turn keys bs f clock tail () client blank b a journal;
    SW.flatten #R.sampled #R.path #(T.state L.local) (draws z) (R.tagged z) finish;
    D.bind_ext (draws z) (fun draw -> finish (R.tagged z draw)) go in
  FStar.Classical.forall_intro each;
  assert (R.joint client blank d f.hello f.policy prior == D.bind prior branch);
  D.bind_assoc prior branch finish;
  D.bind_ext prior (fun z -> D.bind (branch z) finish) (A.resumed client b k a)

module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Startup = Atlas.KeySchedule.ActiveClassicalStartupCut
module InitDispatch = Atlas.KeySchedule.ActiveEndpointStartup
module Start = Atlas.KeySchedule.ActiveSharedStartup
module Sample = Atlas.KeySchedule.ClientStartupSampling
module Q = SSProve.QueryBound
module E = SSProve.Stopped
module Step = Atlas.KeySchedule.ActiveFocusedDH

let prefix (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel L.local{X.realizes f.x /\ P.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (client:N.sid) (blank:L.local) (b:N.limits) (a:N.strategy) (name:B.bytes)
  (z:Cut.cut client (f.profiles name){InitDispatch.select z.ep /\ z.st.world.work_left > 0})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:TLS.Components.state) :
  Lemma (let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles name in
    let prior = A.joint b k a z f.x f.p256 f.policy in let paths = R.joint client blank d f.hello f.policy prior in
    let wait = A.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
    let prog = R.program client d f.hello f.x f.policy (A.program pf.cfg f.p256 f.policy z.st.world.rng wait) in
    Q.bounded prog 2 /\
    D.supported paths (agrees client blank d f.hello f.x f.p256 db ()) /\
    D.bind paths (resumed client b k a d f.hello f.x f.p256) ==
      D.bind (T.step b k z.st (N.Drive client z.offered z.cap)) (T.run b k a z.fuel) /\
    D.equivalent #R.ending (D.map #R.path #R.ending (R.projection client blank f.x db ()) paths)
      (E.run prog (Step.step pr f.x parse) db)) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles name in
  let prior = A.joint b k a z f.x f.p256 f.policy in
  let wait = A.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let prog = A.program pf.cfg f.p256 f.policy z.st.world.rng wait in
  EP.dispatch keys bs f clock tail () name;
  A.bounded pf.cfg f.p256 f.policy z.st.world.rng wait;
  R.budget client d f.hello f.x f.policy prog 1;
  A.sampled client blank b k a pf z f.x f.p256 f.policy pr parse db;
  R.composed client blank d f.hello f.x f.policy pr parse db () prog prior;
  replies client blank d f.hello f.x f.p256 f.policy db () prior;
  Startup.cut keys bs f clock tail b client z.offered z.cap z.st z.cell z.ticks z.ep pr parse db;
  D.bind_ext #Sample.outcome #(T.state L.local) (Init.sample f.policy z.st.world.rng)
    (fun v -> D.Return (S.advance b (EP.kernel keys bs f clock tail ()) client z.offered z.cap z.st z.cell
      (Start.quantum z.ticks z.ep f.x f.p256 (min z.offered (B.length z.cell.pending)) z.cap v)))
    (fun v -> D.Return (SW.after b (EP.kernel keys bs f clock tail ()) z f.x f.p256 v));
  A.continued b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy;
  native keys bs f clock tail () client blank b a prior
