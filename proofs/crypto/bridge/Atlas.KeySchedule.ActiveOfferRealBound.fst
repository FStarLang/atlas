module Atlas.KeySchedule.ActiveOfferRealBound

open FStar.Real
module P = Atlas.KeySchedule.ActiveOfferIssuedProgram
module Entry = Atlas.KeySchedule.ActiveOfferIssuedEntry
module Reach = Atlas.KeySchedule.ActiveOfferReachability
module Cov = Atlas.KeySchedule.ActiveOfferCoverage
module Mass = Atlas.KeySchedule.ActiveOfferChargedMass
module Table = Atlas.KeySchedule.ActiveOfferHandlers
module Target = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module A = Atlas.KeySchedule.ActiveSharedOffer
module R = Atlas.KeySchedule.ActiveOfferRefresh
module J = Atlas.KeySchedule.ActivePairOfferJournal
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module Alias = Atlas.KeySchedule.ActiveAliases
module Client = Atlas.KeySchedule.ActivePairClientDomain
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Cfg = Atlas.KeySchedule.ActiveNamedConfiguration
module Pre = Atlas.KeySchedule.ActivePreplay
module Bounds = Atlas.KeySchedule.ActiveClassicalPreplay
module SD = Atlas.KeySchedule.ActivePairServerDomain
module Spec = Atlas.KeySchedule.ActiveTraceProjection
module Name = Atlas.KeySchedule.ActivePairCutName
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module O = SSProve.Oracle
module Run = SSProve.Stopped
module DB = TLS.Components
module S = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Step = Atlas.KeySchedule.ActiveFocusedDH
module F = Atlas.KeySchedule.ActivePairRoundFuel
module Rep = Atlas.KeySchedule.ActivePairControllerReplay
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module H = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Compare = Atlas.KeySchedule.ActivePairIssuedComparison
module Q = SSProve.QueryBound
module Max = TLS13.Impl.ConnectionState.Bounds
module Public = Atlas.KeySchedule.ActiveOfferPublicPeer
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module Schedule = Atlas.KeySchedule.ActiveOfferSchedule
module Commit = Atlas.KeySchedule.ActiveOfferRefreshCommit
module Route = Atlas.KeySchedule.ActiveOfferBoundaryRoute
module Tail = Atlas.KeySchedule.ActivePairServerTail
module SZ = FStar.SizeT

private let measure client blank d codec x (_:unit{not TLS13.KEX.client_offers_hybrid}) step
  (prefix:Step.code S.output) (go:S.output -> Atlas.KeySchedule.Adaptive.code) (law:D.dist R.path) (q:nat) :
  Lemma (requires Q.bounded prefix 2 /\ (forall o. Q.bounded (go o) (10+q)) /\
    D.equivalent #S.ending (D.map #R.path #S.ending (S.projection client blank x DB.initial ()) law)
      (Run.run prefix step DB.initial))
    (ensures Target.measured client blank x DB.initial () step prefix (Public.guard client d codec go) law (D.indicator Rep.real_bit) q) =
  [@@FStar.Attributes.inline_let_vc] let after = Public.guard client d codec go in
  [@@FStar.Attributes.inline_let_vc] let test = D.indicator Rep.real_bit in
  let each (o:S.output) : Lemma (Q.bounded (after o) (10+q)) =
    if Public.accepted client d codec o then eliminate forall o. Q.bounded (go o) (10+q) with o in
  FStar.Classical.forall_intro each; Q.bind prefix after 2 (10+q);
  Bind.bound_run prefix after step DB.initial test;
  [@@FStar.Attributes.inline_let_vc] let proj = S.projection client blank x DB.initial () in
  [@@FStar.Attributes.inline_let_vc] let score = Bind.scored after step test in
  Schedule.marginal #S.ending (D.map #R.path #S.ending proj law) (Run.run prefix step DB.initial) score;
  D.expect_map_as #R.path #S.ending law proj score (fun v -> score (proj v));
  Target.measure client blank x DB.initial () step prefix after law test q () ()

private let budget client blank (pf:U.profile) (b:N.limits) k a d codec policy capacity hash turns mac fallback miss
  (q:nat{(forall o. Q.bounded (miss o) q) /\ (forall o keys cut. Q.bounded (fallback o keys cut) q)}) (out:S.output) :
  Lemma (Q.bounded (P.code client blank pf b k a d codec policy capacity hash turns mac fallback miss out) (10+q)) =
  let rd = Table.decoders () in let fin = Tail.finished_builder () in
  let tools = Table.provision client pf.cfg.config_server_name k pf.cfg capacity b.actions policy in
  let next = Target.after client blank b k a (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (SZ.v pf.other)
    rd fin tools hash turns (Table.expansions ()) mac fallback in
  let each keys cut : Lemma (Q.bounded (next out keys cut) q) =
    Target.after_budget client blank b k a (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy
      (SZ.v pf.other) rd fin tools hash turns (Table.expansions ()) mac fallback out keys cut q in
  FStar.Classical.forall_intro_2 each; Route.budget client blank b k a d codec next miss out q

private let lift client blank d codec policy (prior:D.dist A.path) (ok:A.path -> prop) :
  Lemma (requires D.supported prior ok)
    (ensures D.supported (R.joint client blank d codec policy prior) (fun v -> ok (fst v))) =
  let visit = R.branch client blank d codec policy in let pred (v:R.path) = ok (fst v) in
  let each (t:A.path{ok t}) : Lemma (D.supported (visit t) pred) =
    let draws = R.draws (R.select client d codec (snd (A.report client blank (snd t)))) policy in
    D.supported_all draws (fun s -> pred (R.tagged t s)); D.supported_map #R.sampled #R.path draws (R.tagged t) pred in
  FStar.Classical.forall_intro each; D.supported_mono prior ok (fun t -> D.supported (visit t) pred);
  D.supported_bind prior visit pred

private let named_on client nm k (path:A.path) = Cov.named client nm k (J.state_at (snd (snd path)))

private let support #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (i:nat) (j:nat{i < j}) (b:N.limits) a nm
  (z:Z.cut client (f.profiles nm){Atlas.KeySchedule.ActiveEndpointStartup.select z.ep /\ z.st.world.work_left > 0 /\ i+1+z.fuel <= b.actions})
  spec pr parse :
  Lemma (requires (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let pf = f.profiles nm in
    U.dispatch pf k /\ Client.admissible k /\ Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\
    Atlas.KeySchedule.ActivePairStartupResidual.viable client i j pf k z /\ Cov.named client nm k z.st /\ Pre.covers b k /\ Cfg.directory k /\
    Spec.setup E.project k spec /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes spec /\
    Atlas.KeySchedule.ActiveSigningSource.initializes spec /\ SD.admissible k spec))
    (ensures (let k = EP.kernel keys bs f clock tail () in let pf = f.profiles nm in
      let prior = A.joint b k a z f.x f.p256 f.policy in
      D.supported prior (Reach.tracked client i j (i+1+z.fuel) k pf f.x f.p256 ()) /\
      D.supported prior (Entry.available client i j b k a (H.concrete ()) blank f.hello f.policy f.x ()) /\
      D.supported prior (named_on client nm k))) =
  let k = EP.kernel keys bs f clock tail () in let inv = Cov.named client nm k in
  introduce forall u act. inv u ==> D.supported (T.step b k u act) inv with (if inv u then Cov.step client nm b k u act);
  Mass.startup_law keys bs f clock tail () client b nm z pr parse DB.initial;
  Cov.invariant b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy
    (Cov.named client nm (EP.kernel keys bs f clock tail ()));
  D.supported_mono (A.joint b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy)
    (fun path -> Cov.named client nm (EP.kernel keys bs f clock tail ()) (J.state_at (snd (snd path))))
    (named_on client nm (EP.kernel keys bs f clock tail ()));
  Reach.paths client i j b (f.profiles nm) (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy;
  Entry.supported client i j b (f.profiles nm) (EP.kernel keys bs f clock tail ()) spec a (H.concrete ()) blank f.hello f.policy z f.x f.p256

private let observe client blank x (_:unit{not TLS13.KEX.client_offers_hybrid}) step prefix go law q
  (h:squash (Target.measured client blank x DB.initial () step prefix go law (D.indicator Rep.real_bit) q)) :
  squash (Q.bounded (O.bind prefix go) (12+q) /\
      D.probability (Run.run (O.bind prefix go) step DB.initial) Rep.real_bit ==
      D.expect law (fun v -> Atlas.KeySchedule.ActiveAppPlanBind.scored go step (D.indicator Rep.real_bit)
        (S.projection client blank x DB.initial () v))) =
  assert (Target.measured client blank x DB.initial () step prefix go law (D.indicator Rep.real_bit) q ==
    (Q.bounded (O.bind prefix go) (12+q) /\
     D.probability (Run.run (O.bind prefix go) step DB.initial) Rep.real_bit ==
     D.expect law (fun v -> Atlas.KeySchedule.ActiveAppPlanBind.scored go step (D.indicator Rep.real_bit)
       (S.projection client blank x DB.initial () v)))) by (FStar.Tactics.trefl ());
  h

let native client (b:N.limits) k a #pf (z:Z.cut client pf) hash i j =
  G.probability (T.follow b k z.st (T.run b k a z.fuel) (Some (N.Drive client z.offered z.cap))) (Hit.hit hash (i,j))

let real #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (i:nat) (j:nat{i < j}) (b:N.limits) a nm
  (z:Z.cut client (f.profiles nm){Atlas.KeySchedule.ActiveEndpointStartup.select z.ep /\ z.st.world.work_left > 0 /\ i+1+z.fuel <= b.actions})
  (spec:N.kernel TLS13.Spec.StateMachine.connection_state)
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees Max.max_transcript_len pr})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees Max.max_transcript_len parse})
  fallback miss (q:nat{(forall o. Q.bounded (miss o) q) /\ (forall o keys cut. Q.bounded (fallback o keys cut) q)}) :
  Lemma (requires (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let pf = f.profiles nm in
    U.dispatch pf k /\ Client.admissible k /\ Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\
    pf.cfg.config_server_name == nm /\ Cov.named client nm k z.st /\ Some? (N.lookup nm k.credentials) /\ Bounds.bounded_directory k.credentials /\
    FStar.List.Tot.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st /\ Pre.covers b k /\ Cfg.directory k /\
    Spec.setup E.project k spec /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes spec /\
    Atlas.KeySchedule.ActiveSigningSource.initializes spec /\ SD.admissible k spec /\
    (forall start. Compare.provisioned client blank pf b k a i j start f.x f.room f.policy)))
    (ensures (let k = EP.kernel keys bs f clock tail () in let pf = f.profiles nm in let d = Alias.directory bs in
      let shadow = A.shadow client blank b k a pf z.ticks z.ep.physical (Z.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
      let prefix = S.program client d f.hello f.x f.policy (A.program pf.cfg f.p256 f.policy z.st.world.rng shadow) in
      let go = P.guarded_code client blank pf b k a d f.hello f.policy f.room (H.concrete ()) (F.reader b.actions) (Mac.concrete ()) fallback miss in
      let program = O.bind prefix go in Q.bounded program (12+q) /\
      native client b k a z (H.concrete ()) i j <=.
      D.probability (Run.run program (Step.step pr f.x parse) DB.initial) Rep.real_bit)) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles nm in
  let hash = H.concrete () in let mac = Mac.concrete () in let lim = i+1+z.fuel in let turns = F.reader b.actions in
  let prior = A.joint b k a z f.x f.p256 f.policy in let law = R.joint client blank d f.hello f.policy prior in
  let track = Reach.tracked client i j lim k pf f.x f.p256 () in
  let avail = Entry.available client i j b k a hash blank f.hello f.policy f.x () in
  let covered = Cov.usable client nm blank k pf.cfg f.room b.actions d f.hello f.policy in
  let named = named_on client nm k in
  support keys bs f clock tail () client blank i j b a nm z spec pr parse;
  Cov.covered keys bs f clock tail () client blank b a nm z spec pr parse DB.initial;
  let live = Public.from_start f.x () in Public.joint b k a z f.x f.p256 f.policy ();
  let good (t:A.path) = ((track t /\ avail t) /\ (covered t /\ named t)) /\ live t in
  D.supported_conj prior track avail; D.supported_conj prior covered named;
  D.supported_conj prior (fun t -> track t /\ avail t) (fun t -> covered t /\ named t);
  D.supported_conj prior (fun t -> (track t /\ avail t) /\ (covered t /\ named t)) live;
  lift client blank d f.hello f.policy prior good;
  let sel = R.selected_on client blank d f.hello in
  R.selection client blank d f.hello f.policy prior; D.supported_conj law (fun v -> good (fst v)) sel;
  let left = Entry.issued_score client b k a d f.hello f.x f.p256 hash i j in
  let original = P.code client blank pf b k a d f.hello f.policy f.room hash turns mac fallback miss in
  let go = Public.guard client d f.hello original in
  let right (v:R.path) = Atlas.KeySchedule.ActiveAppPlanBind.scored go (Step.step pr f.x parse) (D.indicator Rep.real_bit)
    (S.projection client blank f.x DB.initial () v) in
  let each (v:R.path{good (fst v) /\ sel v}) : Lemma (left v <=. right v +. 0.0R) =
    P.point client blank i j b lim pf k a f.hello f.policy f.room f.x f.p256 pr parse hash mac turns fallback miss () v;
    P.guarded_point client blank i j lim b pf k a f.hello f.x f.p256 hash () v original (Step.step pr f.x parse) in
  FStar.Classical.forall_intro each;
  D.supported_mono law (fun v -> good (fst v) /\ sel v) (fun v -> left v <=. right v +. 0.0R);
  G.plus law left right 0.0R;
  D.supported_all law (fun v -> right v == right v); G.agrees law right right;
  Entry.classical keys bs f clock tail () client blank i j b a hash nm z spec pr parse DB.initial;
  Commit.prefix keys bs f clock tail () client blank b a nm z pr parse DB.initial (fun _ -> 0.0R);
  let shadow = A.shadow client blank b k a pf z.ticks z.ep.physical (Z.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let prefix = S.program client d f.hello f.x f.policy (A.program pf.cfg f.p256 f.policy z.st.world.rng shadow) in
  let program = O.bind prefix go in let step = Step.step pr f.x parse in
  introduce forall o. Q.bounded (original o) (10+q) with
    (budget client blank pf b k a d f.hello f.policy f.room hash turns mac fallback miss q o);
  measure client blank d f.hello f.x () step prefix original law q;
  assert (Target.measured client blank f.x DB.initial () step prefix go law (D.indicator Rep.real_bit) q);
  let observed v = Atlas.KeySchedule.ActiveAppPlanBind.scored go step (D.indicator Rep.real_bit)
    (S.projection client blank f.x DB.initial () v) in
  observe client blank f.x () step prefix go law q ();
  D.expect_ext law right observed;
  assert (Q.bounded program (12+q));
  calc (<=.) {
    native client b k a z hash i j;
    == {} G.expect law left;
    <=. {} G.expect law right;
    == {} D.expect law right;
    == {} D.probability (Run.run program step DB.initial) Rep.real_bit;
  };
  ()
