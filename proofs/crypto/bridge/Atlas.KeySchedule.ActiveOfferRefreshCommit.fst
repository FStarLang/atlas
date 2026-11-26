module Atlas.KeySchedule.ActiveOfferRefreshCommit

module St = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Native = Atlas.KeySchedule.ActiveOfferRefreshNative
module R = Atlas.KeySchedule.ActiveOfferRefresh
module A = Atlas.KeySchedule.ActiveSharedOffer
module S = Atlas.KeySchedule.ActiveSharedRefresh
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes
module F = Atlas.KeySchedule.ActiveClassicalFlight
module H = Atlas.KeySchedule.ActivePairHelloGame
module V = Atlas.KeySchedule.ActivePairRefreshWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Commit = Atlas.KeySchedule.ActivePairFlightCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module I = Atlas.KeySchedule.ActivePairInterleaving
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module E = SSProve.Stopped

let committed (b:N.limits) (blank:L.local) (v:St.output) : option (N.world L.local & nat) =
  let ((out,opt),bit) = v in match snd out,opt,bit with
  | V.Guessed w (Some (N.Drive server offered cap)) rem,Some receipt,Some drawn ->
    (match w.at server,receipt.H.reply with
     | Some c,N.Output _ _ -> if cap <= w.output_left then
       Some (Commit.commit w server c offered cap (min b.per_drive w.work_left) blank drawn receipt.H.reply,rem)
       else None
     | _ -> None)
  | _ -> None

let frame client server (blank:L.local) (b:N.limits) (k:N.kernel L.local) (offered cap:nat)
  (st:T.state L.local{cap <= st.world.output_left}) (c:N.cell L.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (d:N.directory) (f:F.functions) (x:X.functions) (p:P.p256_public_function)
  (_:unit{client <> server /\ F.selected d c.local}) (draw:S.draw) :
  Lemma (let q = F.emit d f x p c.local (min offered (B.length c.pending)) cap draw in
    let real = Native.successor b k d f x p server offered cap st c draw in
    let w = Mask.table client client blank (Mon.erase st.world) in
    let copy = Commit.commit w server c offered cap (min b.per_drive w.work_left) blank (Some? draw) (N.Output q.emitted q.outcome) in
    w.at server == Some c /\ I.agrees (Mask.pair client server) (Mon.erase real.world) copy) =
  let q = F.emit d f x p c.local (min offered (B.length c.pending)) cap draw in
  let real = Native.successor b k d f x p server offered cap st c draw in
  let w = Mask.table client client blank (Mon.erase st.world) in
  let copy = Commit.commit w server c offered cap (min b.per_drive w.work_left) blank (Some? draw) (N.Output q.emitted q.outcome) in
  let L.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = c.local.pc in
  let _,base = F.result d f x p c.local.conn ticks (min offered (B.length c.pending)) cap draw in
  assert (q.consumed == 0 /\ q.attempts == [] /\ q.draws == [(128,Some? draw)] /\ q.milestones == []);
  (match c.intended with | Some _ | None -> ()); FStar.List.Tot.Properties.append_l_nil st.world.signatures;
  let one (i:N.sid) : Lemma ((Mon.erase real.world).first_keys i == copy.first_keys i /\
    I.slot (Mask.pair client server i) (real.world.at i) (copy.at i)) =
    if i <> server then match st.world.at i with | Some _ | None -> () in
  FStar.Classical.forall_intro one

let exact client blank b k d f (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) db
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path{R.selected_on client blank d f path /\ Native.agrees client blank d f x p db () path}) :
  Lemma (match snd path with | R.Skipped -> True | R.Attempt plan draw -> not (H.probe_mismatch x plan.peer draw) ==>
    (match St.projection client blank x db () path,snd (snd (fst path)) with
    | E.Normal (out,_),J.Guess st (Some (N.Drive i o cap)) rem ->
      (match committed b blank out,st.world.at i with | Some (w,r),Some c ->
        if cap <= st.world.output_left && c.N.live && c.N.side = N.Server && F.selected d c.N.local then
          r == rem /\ I.agrees (Mask.pair client i) (Mon.erase (Native.successor b k d f x p i o cap st c draw).world) w
        else False | _ -> False)
    | _ -> False)) =
  let a,v = path in match v with | R.Skipped -> () | R.Attempt plan draw ->
  let z = snd (snd a) in R.visible_plan client blank d f z;
  let J.Guess st (Some (N.Drive i o cap)) rem = z in
  R.selected_cell client d f st.world i o cap rem plan;
  let Some c = st.world.at i in
  if not (H.probe_mismatch x plan.peer draw) then (
    assert (i <> client);
    frame client i blank b k o cap st c d f x p () draw;
    let E.Normal ((out,Some receipt),_) = R.projection client blank x db () path in
    let q = F.emit d f x p c.local (min o (B.length c.pending)) cap draw in
    assert (receipt.H.reply == N.Output q.emitted q.outcome))

module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
open FStar.Real

let redact client server blank (z:I.boundary L.local) =
  Mon.boundary (Mask.redact client server blank z)

let wait client server blank b k a fuel (w:N.world L.local) =
  D.map (redact client server blank) (I.until (Mask.pair client server) b k a fuel w)

let interleave client server blank b k a fuel (native copy:N.world L.local)
  (test:I.boundary L.local -> Tot real) :
  Lemma (requires I.agrees (Mask.pair client server) (Mon.erase native) copy)
    (ensures D.expect (wait client server blank b k a fuel native) test ==
      D.expect (wait client server blank b k a fuel copy) test) =
  let mask = Mask.pair client server in let erased = Mon.erase native in
  let score z = test (redact client server blank z) in
  introduce forall (z t:I.boundary L.local). Mon.boundary z == Mon.boundary t ==> score z == score t
    with (if Mon.boundary z == Mon.boundary t then Mon.redacted client server blank z t);
  Mon.until mask b k a fuel native erased score score;
  introduce forall (z t:I.boundary L.local). I.aligned mask z t ==> score z == score t
    with (if I.aligned mask z t then Mask.same client server blank z t);
  I.masked mask b k a fuel erased copy score score;
  let connect (w:N.world L.local) : Lemma (D.expect (wait client server blank b k a fuel w) test ==
    G.expect (I.until mask b k a fuel w) score) =
    let dist = I.until mask b k a fuel w in
    D.expect_map_as dist (redact client server blank) test score;
    D.supported_all dist (fun z -> score z == score z); G.agrees dist score score in
  connect native; connect copy

// Compare the next public boundary, using the remaining fuel of this very
// drive, not a new experiment started at a guessed acceptance point.
let resumes client blank b k a d f (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) db
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (test:I.boundary L.local -> Tot real) (path:R.path) =
  match snd path with | R.Skipped -> True | R.Attempt plan draw -> not (H.probe_mismatch x plan.peer draw) ==>
    (match St.projection client blank x db () path,snd (snd (fst path)) with
    | E.Normal (out,_),J.Guess st (Some (N.Drive i o cap)) rem ->
      (match committed b blank out,st.world.at i with | Some (w,r),Some c ->
        if cap <= st.world.output_left && c.N.live && c.N.side = N.Server && F.selected d c.N.local then
          r == rem /\ D.expect (wait client i blank b k a rem (Native.successor b k d f x p i o cap st c draw).world) test ==
            D.expect (wait client i blank b k a r w) test
        else False | _ -> False)
    | _ -> False)

private let rec together (#a:Type0) (d:D.dist a) (l r:a -> prop) :
  Lemma (requires D.supported d l /\ D.supported d r) (ensures D.supported d (fun v -> l v /\ r v)) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice u v | D.Weighted _ u v -> together u l r; together v l r

let supported client blank b k a d f (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) policy db
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (prior:D.dist A.path) (test:I.boundary L.local -> Tot real) :
  Lemma (D.supported (R.joint client blank d f policy prior) (resumes client blank b k a d f x p db () test)) =
  let paths = R.joint client blank d f policy prior in
  let sel = R.selected_on client blank d f in let agree = Native.agrees client blank d f x p db () in
  let one (path:R.path{sel path /\ agree path}) : Lemma (resumes client blank b k a d f x p db () test path) =
    exact client blank b k d f x p db () path;
    match snd path with | R.Skipped -> () | R.Attempt plan draw -> if not (H.probe_mismatch x plan.peer draw) then (
      let E.Normal (out,_) = St.projection client blank x db () path in
      let J.Guess st (Some (N.Drive i o cap)) rem = snd (snd (fst path)) in
      let Some (w,r) = committed b blank out in let Some c = st.world.at i in
      interleave client i blank b k a rem (Native.successor b k d f x p i o cap st c draw).world w test) in
  R.selection client blank d f policy prior; Native.replies client blank d f x p policy db () prior;
  together paths sel agree; FStar.Classical.forall_intro one;
  D.supported_mono paths (fun path -> sel path /\ agree path) (resumes client blank b k a d f x p db () test)

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module InitDispatch = Atlas.KeySchedule.ActiveEndpointStartup
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Q = SSProve.QueryBound

let prefix #pub #time #n #count keys bs (f:EP.parameters pub time n) clock
  (tail:N.kernel L.local{X.realizes f.x /\ P.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank b a name (z:Cut.cut client (f.profiles name){InitDispatch.select z.ep /\ z.st.world.work_left > 0})
  pr parse db (test:I.boundary L.local -> Tot real) :
  Lemma (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles name in
    let prior = A.joint b k a z f.x f.p256 f.policy in let paths = R.joint client blank d f.hello f.policy prior in
    let shadow = A.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
    let prog = St.program client d f.hello f.x f.policy (A.program pf.cfg f.p256 f.policy z.st.world.rng shadow) in
    Q.bounded prog 2 /\
    D.equivalent #St.ending (D.map #R.path #St.ending (St.projection client blank f.x db ()) paths)
      (E.run prog (Step.step pr f.x parse) db) /\
    D.bind paths (Native.resumed client b k a d f.hello f.x f.p256) ==
      D.bind (T.step b k z.st (N.Drive client z.offered z.cap)) (T.run b k a z.fuel) /\
    D.supported paths (resumes client blank b k a d f.hello f.x f.p256 db () test)) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles name in
  let prior = A.joint b k a z f.x f.p256 f.policy in
  let shadow = A.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let offer = A.program pf.cfg f.p256 f.policy z.st.world.rng shadow in
  Native.prefix keys bs f clock tail () client blank b a name z pr parse db;
  EP.dispatch keys bs f clock tail () name;
  A.sampled client blank b k a pf z f.x f.p256 f.policy pr parse db;
  A.bounded pf.cfg f.p256 f.policy z.st.world.rng shadow;
  St.bounded client d f.hello f.x f.policy offer 1;
  St.composed client blank d f.hello f.x f.policy pr parse db () offer prior;
  supported client blank b k a d f.hello f.x f.p256 f.policy db () prior test
