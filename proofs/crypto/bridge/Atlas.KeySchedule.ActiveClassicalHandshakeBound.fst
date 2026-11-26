module Atlas.KeySchedule.ActiveClassicalHandshakeBound

open FStar.Real
module S = Atlas.KeySchedule.ActiveClassicalSampled
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module Local = Atlas.KeySchedule.ActiveClassicalPairLocal
module Disp = Atlas.KeySchedule.ActiveClassicalPairDispatch
module I = Atlas.KeySchedule.ActivePairIssuedComparison
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module Cert = Atlas.KeySchedule.ClientCertificate
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module A = Atlas.KeySchedule.ActiveAliases
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module B = TLS13.Bytes
module SZ = FStar.SizeT

noeq type settings = {
  blank:E.local; rest:N.kernel E.local; decoder:Read.decoder; width:nat -> nat; other:v:SZ.t{SZ.v v > 0}
}

let configured (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t)
  (x:S.provision p time fuel TB.limit) (s:settings) (q:Sec.parameters) =
  let f = x.tools in x.tail == Read.kernel f.protected.installs s.decoder f.mac s.width s.other s.rest /\
  f.x == q.m.f /\ f.p256 == q.pub /\ Cert.wire_bound <= f.leaf_bound /\
  (forall name. (f.profiles name).width == s.width /\ (f.profiles name).other == s.other) /\
  (forall name cred. N.lookup name (A.directory x.aliases) == Some cred ==> B.length name <= f.names) /\
  None? f.read_budget

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Finish = Atlas.KeySchedule.ActiveServerFinishedInterpreter
module Client = Atlas.KeySchedule.ActiveClientInterpreter
module Interpreter = Atlas.KeySchedule.ActiveEndpointInterpreter
module Refresh = Atlas.KeySchedule.ActiveRefreshInterpreter
module Write = Atlas.KeySchedule.ActiveWriteInterpreter
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Scheduler = Atlas.KeySchedule.ActiveCredentialScheduler
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module Sig = Atlas.KeySchedule.ActiveSignatureGame
module Live = Atlas.KeySchedule.ActiveGuardedLiveSource
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module P = Atlas.KeySchedule.ActiveTraceProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Offer = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Source = Atlas.KeySchedule.ActiveSigningSource
module CS = TLS13.Spec.StateMachine

let provision (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    p.names pub == FStar.List.Tot.map (Scheduler.publish keys) bs /\ pub.certificates == N.public_directory (A.directory bs) /\
    Sig.verifiers bs (Pub.monitor p keys (Audit.signed keys))})
  (s:settings) (f:EP.parameters pub time TB.limit{f.protected.signing == p.input /\ f.x == q.m.f /\ f.p256 == q.pub /\
    Cert.wire_bound <= f.leaf_bound /\ None? f.read_budget /\
    (forall name. (f.profiles name).width == s.width /\ (f.profiles name).other == s.other) /\
    (forall name cred. N.lookup name (A.directory bs) == Some cred ==> B.length name <= f.names)})
  (client:Client.client_drive) (spec:N.kernel CS.connection_state) (rest:Mon.drive E.local c) :
  Pure (x:S.checked p time fuel TB.limit (){configured x s q /\ x.pub == pub /\ x.keys == keys /\ x.aliases == bs})
    (requires (let tail = Read.kernel f.protected.installs s.decoder f.mac s.width s.other s.rest in
      Client.matches client s.rest /\ Audit.fits_kernel s.rest /\ Guard.implements Offer.domain s.rest E.project Check.spec /\
      P.setup E.project (EP.kernel keys bs f fuel tail ()) spec /\
      Guard.implements (Server.domain spec) s.rest E.project (Source.contract spec) /\
      Mon.raw_law (Live.guard (Server.domain spec) E.project spec) keys s.rest p.input p.verify (Audit.signed keys) rest /\
      p.run pub == Interpreter.run f (p.names pub) (Refresh.leaves (A.directory bs)) client
        (Write.drive (Finish.op f s.decoder s.width s.other) rest) ()))
    (ensures fun _ -> True) =
  let tail = Read.kernel f.protected.installs s.decoder f.mac s.width s.other s.rest in
  let run = Write.drive (Finish.op f s.decoder s.width s.other) rest in
  Finish.interpret f s.decoder s.width s.other client s.rest (Live.guard (Server.domain spec) E.project spec) keys p.verify rest;
  Finish.projections f s.decoder s.width s.other spec s.rest;
  S.provision_endpoint p time fuel pub keys bs f client tail () spec run

let reductions (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t)
  (x:S.provision p time fuel TB.limit) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (s:settings) (q:Sec.parameters) (b:N.limits) (a:N.strategy) =
  forall name client (z:Cut.cut client (x.tools.profiles name)) startup.
    Sec.crypto q (Sec.program q client s.blank b (S.endpoint x ()) a (x.tools.profiles name) z x.tools.policy startup x.tools.room)

module Real = Atlas.KeySchedule.ActiveOfferRealBound
module CP = Atlas.KeySchedule.ActiveOfferIssuedProgram
module OfferLaw = Atlas.KeySchedule.ActiveSharedOffer
module Stamp = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Cov = Atlas.KeySchedule.ActiveOfferCoverage

let checked_real (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:S.checked p time fuel TB.limit ())
  (q:Sec.parameters) (s:settings{configured x s q}) (b:N.limits) (a:N.strategy)
  client name (i:nat) (j:nat{i < j})
  (z:Cut.cut client (x.tools.profiles name){Atlas.KeySchedule.ActiveEndpointStartup.select z.ep /\
    z.st.world.work_left > 0 /\ i+1+z.fuel <= b.actions})
  fallback miss (extra:nat{(forall o. SSProve.QueryBound.bounded (miss o) extra) /\
    (forall o keys cut. SSProve.QueryBound.bounded (fallback o keys cut) extra)}) :
  Lemma (requires (let k = S.endpoint x () in Cov.named client name k z.st /\ Some? (N.lookup name k.credentials) /\
    FStar.List.Tot.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st))
    (ensures (let f = x.tools in let k = S.endpoint x () in let pf = f.profiles name in let d = A.directory x.aliases in
      let shadow = OfferLaw.shadow client s.blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world
        z.cell z.offered z.cap z.skip z.fuel in
      let prefix = Stamp.program client d f.hello f.x f.policy (OfferLaw.program pf.cfg f.p256 f.policy z.st.world.rng shadow) in
      let hash = Atlas.KeySchedule.ActiveCollisionReport.concrete () in
      let go = CP.guarded_code client s.blank pf b k a d f.hello f.policy f.room hash (Atlas.KeySchedule.ActivePairRoundFuel.reader b.actions)
        (Atlas.KeySchedule.ActiveFinished.concrete ()) fallback miss in
      let program = SSProve.Oracle.bind prefix go in SSProve.QueryBound.bounded program (12+extra) /\
      Real.native client b k a z hash i j <=.
      D.probability (SSProve.Stopped.run program (Atlas.KeySchedule.ActiveFocusedDH.step q.m.pr f.x q.m.parse) TLS.Components.initial)
        Atlas.KeySchedule.ActivePairControllerReplay.real_bit)) =
  let f = x.tools in let k = S.endpoint x () in
  Local.local x.keys x.aliases q f fuel x.tail () b x.spec;
  introduce forall start. I.provisioned client s.blank (f.profiles name) b k a i j start f.x f.room f.policy
    with (Disp.provisioned x.keys x.aliases f fuel s.rest () s.decoder s.width s.other name client s.blank b a i j start);
  Atlas.KeySchedule.ActiveEndpointStartup.initial x.pub (A.directory x.aliases) fuel time (EP.rest x.keys x.aliases f x.tail)
    f.policy f.x f.p256 ();
  introduce forall nm cred. N.lookup nm k.credentials == Some cred ==>
    Atlas.KeySchedule.ActiveNamedConfiguration.identity (k.init_server nm cred).conn.cs_model.model_config cred with ();
  Real.real x.keys x.aliases f fuel x.tail () client s.blank i j b a name z x.spec q.m.pr q.m.parse fallback miss extra

module Ideal = Atlas.KeySchedule.ActiveOfferIdealWait
module Score = Atlas.KeySchedule.ActivePairAdaptiveScore
module Bit = Atlas.KeySchedule.ActivePairControllerReplay
module Run = SSProve.Stopped
module O = SSProve.Oracle
module DB = TLS.Components
module DH = Atlas.KeySchedule.DH
module Table = Atlas.KeySchedule.ActiveOfferHandlers
module Round = Atlas.KeySchedule.ActivePairRoundFuel
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module MAC = Atlas.KeySchedule.ActiveFinished

let guarded_program client blank (b:N.limits) k a #pf (z:Cut.cut client pf) d f x pub policy capacity =
  let wait = OfferLaw.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let pre = Stamp.program client d f x policy (OfferLaw.program pf.cfg pub policy z.st.world.rng wait) in
  O.bind pre (CP.guarded_code client blank pf b k a d f policy capacity (Hash.concrete ()) (Round.reader b.actions)
    (MAC.concrete ()) Ideal.fallback Ideal.miss)

private let hop (q:Sec.parameters) (prog:Atlas.KeySchedule.Adaptive.code{SSProve.QueryBound.bounded prog 12 /\ Sec.crypto q prog})
  (ideal:real) :
  Lemma (requires Score.score q.m prog TLS.OutputSimulator.initial TLS.OutputFunctionality.initial <=. ideal)
    (ensures D.probability (Run.run prog (Atlas.KeySchedule.ActiveFocusedDH.step q.m.pr q.m.f q.m.parse) DB.initial) Bit.real_bit <=.
      ideal +. ((TLS.DPatternReduction.cost q.pre +. TLS.RealHybrid.chain_cost q.m.limit q.entry q.sodh q.xtr q.xpd q.hash_cost) +.
        (q.endpoint_hash +. (q.early +. q.outputs)))) =
  let m = q.m in let dh = DH.completion m.f in let yes (b:bool) = b in
  let linked = O.link prog (TLS.Check.implementation m.parse dh false 0) in
  let law = Run.run linked (DB.step m.pr TLS.Core.real_policy) DB.initial in
  Run.observe_return linked (DB.step m.pr TLS.Core.real_policy) DB.initial false;
  D.expect_map_as law (Run.resolve false) (D.indicator yes) (D.indicator Bit.real_bit);
  Atlas.KeySchedule.Plan.interpret_checked m.pr m.parse dh DB.initial prog (D.indicator Bit.real_bit);
  assert (TLS.Check.observe m.pr m.parse dh TLS.Core.real_policy false 0 prog false ==
    Run.observe (O.link prog (TLS.Check.implementation m.parse dh false 0)) (DB.step m.pr TLS.Core.real_policy) (D.Return DB.initial) false)
    by (FStar.Tactics.trefl ());
  let actual = TLS.Check.observe m.pr m.parse dh TLS.Core.real_policy false 0 prog false in
  D.expect_ext actual (D.indicator yes) (D.indicator (fun b -> b));
  assert (D.probability actual yes == D.probability law Bit.real_bit);
  assert (D.probability actual yes == D.probability (Run.run prog (Atlas.KeySchedule.Plan.checked_handler m.pr m.parse dh) DB.initial) Bit.real_bit);
  assert (Atlas.KeySchedule.ActiveFocusedDH.step m.pr m.f m.parse == Atlas.KeySchedule.Plan.checked_handler m.pr m.parse dh);
  Atlas.KeySchedule.ActivePairAdaptiveHop.observed m prog;
  TLS.Security.bound m.pr m.parse dh 0 m.limit 12 prog false q.pre q.entry q.sodh q.xtr q.xpd q.hash_cost q.endpoint_hash q.early q.outputs

let checked_cut (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:S.checked p time fuel TB.limit ())
  (q:Sec.parameters) (s:settings{configured x s q}) (b:N.limits{q.turns == Round.reader b.actions})
  (a:N.strategy) client name (i:nat) (j:nat{i < j})
  (z:Cut.cut client (x.tools.profiles name){Atlas.KeySchedule.ActiveEndpointStartup.select z.ep /\
    z.st.world.work_left > 0 /\ i+1+z.fuel <= b.actions}) :
  Lemma (requires (let f = x.tools in let k = S.endpoint x () in Cov.named client name k z.st /\ Some? (N.lookup name k.credentials) /\
    FStar.List.Tot.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st /\
    Atlas.KeySchedule.ActiveTrafficPRF.prf q.prf 3 q.label /\ MAC.prf (MAC.concrete ()) (q.turns+1) q.tag /\
    0.0R <=. Atlas.KeySchedule.ActivePairControllerFinished.cost q.turns q.label q.tag /\
    Sec.crypto q (guarded_program client s.blank b k a z (A.directory x.aliases) f.hello f.x f.p256 f.policy f.room)))
    (ensures Real.native client b (S.endpoint x ()) a z (Hash.concrete ()) i j <=. Sec.cost q) =
  let f = x.tools in let k = S.endpoint x () in let pf = f.profiles name in let d = A.directory x.aliases in
  let prog = guarded_program client s.blank b k a z d f.hello f.x f.p256 f.policy f.room in
  checked_real () x q s b a client name i j z Ideal.fallback Ideal.miss 0;
  EP.dispatch x.keys x.aliases f fuel x.tail () name;
  Ideal.ideal q.m client s.blank b k a pf z f.p256 d f.hello f.policy (Table.decoders ())
    (Atlas.KeySchedule.ActivePairServerTail.finished_builder ())
    (Table.provision client pf.cfg.config_server_name k pf.cfg f.room b.actions f.policy) (Hash.concrete ()) (Round.reader b.actions)
    (Table.expansions ()) q.prf (MAC.concrete ()) q.label q.tag ();
  hop q prog (Atlas.KeySchedule.ActivePairControllerFinished.cost q.turns q.label q.tag)

module PC = Atlas.KeySchedule.ActivePairCut
module SC = Atlas.KeySchedule.ActivePairStartupCut
module Named = Atlas.KeySchedule.ActivePairNamedStartup
module Names = Atlas.KeySchedule.ActiveSessionNames
module Once = Atlas.KeySchedule.ActiveClientOnce

let primitive_cost (q:Sec.parameters) =
  Atlas.KeySchedule.ActiveTrafficPRF.prf q.prf 3 q.label /\ MAC.prf (MAC.concrete ()) (q.turns+1) q.tag /\
  0.0R <=. Atlas.KeySchedule.ActivePairControllerFinished.cost q.turns q.label q.tag /\ 0.0R <=. Sec.cost q

let guarded_reductions (#c:pos) (#p:Pub.implementation E.local c) (#time #fuel:SZ.t)
  (x:S.provision p time fuel TB.limit) (_:unit{not TLS13.KEX.client_offers_hybrid}) (s:settings)
  (q:Sec.parameters) (b:N.limits) (a:N.strategy) =
  let f = x.tools in let k = S.endpoint x () in
  forall name client (z:Cut.cut client (f.profiles name)).
    Sec.crypto q (guarded_program client s.blank b k a z (A.directory x.aliases) f.hello f.x f.p256 f.policy f.room)

private let skip (i:nat) (j:nat{i < j}) : n:nat{i+1+n == j} = j-i-1

private let live_start (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:S.checked p time fuel TB.limit ())
  (q:Sec.parameters{primitive_cost q}) (s:settings{configured x s q}) (b:N.limits{q.turns == Round.reader b.actions})
  (a:N.strategy) (i:nat) (j:nat{i < j}) (st:T.state E.local{Named.valid (S.endpoint x ()) st /\
    FStar.List.Tot.length st.past == i /\ st.world.work_left > 0}) client offered (cap:nat{cap <= st.world.output_left})
  (r:nat{i+1+r == b.actions}) (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client}) :
  Lemma (requires guarded_reductions x () s q b a /\ Sec.local q b (S.endpoint x ()) x.spec x.tools.profiles)
    (ensures SC.charged b (S.endpoint x ()) a (Hash.concrete ()) i j (PC.Pending st (Some (N.Drive client offered cap)) r) <=. Sec.cost q) =
  let k = S.endpoint x () in let f = x.tools in let h = Hash.concrete () in
  assert (Names.slot k st.world client); let Some name = Names.name N.Client client st.world.public_log in
  let pf = f.profiles name in
  if None? (N.lookup name k.credentials) then
    Atlas.KeySchedule.ActivePairRefreshClient.unprotected_start client i j b k a h st offered cap r cell
  else if Once.started cell.local then (
    let val_at = SC.after b k a r h i j st client offered cap cell in
    let n = min offered (B.length cell.pending) in
    let d = k.drive N.Client cell.local st.world.rng (B.take n cell.pending) cap (min b.per_drive st.world.work_left) in
    D.supported_all d (fun v -> val_at v <=. 0.0R); G.upper d val_at 0.0R)
  else (
    Sec.ready k f.profiles st.world client cell name;
    let ep = E.initial_client pf.cfg fuel in
    assert (cell.local == ep /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep);
    let gap = skip i j in
    let z:Cut.cut client pf = {st;ticks=SZ.v fuel;ep;cell;offered;cap;skip=gap;fuel=r} in
    assert (z.skip == gap /\ i+1+gap == j);
    checked_cut () x q s b a client name i j z;
    SC.pending b k a h i j (PC.Pending st (Some (N.Drive client offered cap)) r))

let checked_pair (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:S.checked p time fuel TB.limit ())
  (q:Sec.parameters{primitive_cost q}) (s:settings{configured x s q}) (b:N.limits{q.turns == Round.reader b.actions})
  (a:N.strategy) (i:nat) (j:nat{i < j}) :
  Lemma (requires guarded_reductions x () s q b a)
    (ensures G.probability (T.experiment b (S.endpoint x ()) a) (Hit.hit (Hash.concrete ()) (i,j)) <=. Sec.cost q) =
  [@@FStar.Attributes.inline_let_vc] let k = S.endpoint x () in
  [@@FStar.Attributes.inline_let_vc] let h = Hash.concrete () in
  [@@FStar.Attributes.inline_let_vc] let st:T.state E.local = {world=N.initial b;past=[]} in
  [@@FStar.Attributes.inline_let_vc] let d = PC.before b k a i b.actions st in
  Local.local x.keys x.aliases q x.tools fuel x.tail () b x.spec;
  Atlas.KeySchedule.ActivePairContinuationDomain.from_history k st;
  Named.entry b k a i; Sec.cuts b k a i b.actions b.actions st;
  let valid z = Named.at_cut k z /\ PC.ordinal i z in let score = SC.charged b k a h i j in
  D.supported_conj d valid (Sec.budget b.actions);
  let one (z:PC.boundary E.local{valid z /\ Sec.budget b.actions z}) : Lemma (score z <=. Sec.cost q) =
    match z with | PC.Pending u (Some (N.Drive client o cap)) r -> (match u.world.at client with
      | Some cell -> if cell.live && cell.side = N.Client && cap <= u.world.output_left && u.world.work_left > 0 then
          live_start () x q s b a i j u client o cap r cell
      | None -> ())
    | _ -> () in
  FStar.Classical.forall_intro one; D.supported_mono d (fun z -> valid z /\ Sec.budget b.actions z) (fun z -> score z <=. Sec.cost q);
  G.upper d score (Sec.cost q); SC.score b k a h i j;
  calc (<=.) {
    G.probability (T.experiment b k a) (Hit.hit h (i,j));
    == {} G.expect d (SC.charged b k a h i j);
    == {} G.expect d score;
    <=. {} Sec.cost q;
  }

let fixed (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:S.checked p time fuel TB.limit ())
  (q:Sec.parameters) (s:settings{configured x s q}) (b:N.limits{Sec.usable q b})
  (a:N.adversary{reductions x () s q b a.act}) :
  Lemma (S.cost x () q.hash b a <=. S.cost_with_pair x () q.hash b a (Sec.cost q)) =
  let f = x.tools in let k = S.endpoint x () in
  Local.local x.keys x.aliases q f fuel x.tail () b x.spec;
  let one (i j:nat) : Lemma (i < j /\ j < b.actions ==>
    G.probability (T.experiment b k a.act) (Hit.hit q.hash (i,j)) <=. Sec.cost q) =
    if i < j /\ j < b.actions then (
      introduce forall name client start. I.provisioned client s.blank (f.profiles name) b k a.act i j start f.x f.room f.policy
        with (Disp.provisioned x.keys x.aliases f fuel s.rest () s.decoder s.width s.other name client s.blank b a.act i j start);
      Sec.pair q s.blank b k x.spec a.act f.profiles f.policy f.room i j) in
  FStar.Classical.forall_intro_2 one;
  Sec.picked_bound b.actions q.hash (T.experiment b k a.act) (Sec.cost q);
  S.bound_pair x () q.hash b a (Sec.cost q)

private let average (#s #t:Type0) (d:N.law s) (coins:N.law t) (before after:s -> t -> GTot real)
  (ok:s -> prop) (bad:real) :
  Lemma (requires D.supported d ok /\ (forall x rho. ok x ==> before x rho <=. after x rho) /\
    bad <=. G.expect d (fun x -> G.expect coins (fun rho -> before x rho)))
    (ensures bad <=. G.expect d (fun x -> G.expect coins (fun rho -> after x rho))) =
  let outer x : Lemma (ok x ==> G.expect coins (fun rho -> before x rho) <=. G.expect coins (fun rho -> after x rho) +. 0.0R) =
    if ok x then (D.supported_all coins (fun rho -> before x rho <=. after x rho +. 0.0R);
      G.plus coins (fun rho -> before x rho) (fun rho -> after x rho) 0.0R) in
  FStar.Classical.forall_intro outer;
  D.supported_mono d ok (fun x -> G.expect coins (fun rho -> before x rho) <=. G.expect coins (fun rho -> after x rho) +. 0.0R);
  G.plus d (fun x -> G.expect coins (fun rho -> before x rho)) (fun x -> G.expect coins (fun rho -> after x rho)) 0.0R

let guarded_sampled (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters{primitive_cost q}) (b:N.limits{q.turns == Round.reader b.actions})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\
    (forall rho. guarded_reductions x () (cfg x) q b (f x.pub rho).act)))
    (ensures D.probability (N.experiments b (S.setup () d) coins f N.Authentication) Atlas.KeySchedule.ActiveFirstReport.yes <=.
      G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () (Hash.concrete ()) b (f x.pub rho) (Sec.cost q)))) =
  [@@FStar.Attributes.inline_let_vc] let h = Hash.concrete () in S.sampled p time fuel TB.limit () h b d coins f;
  let ok (x:S.checked p time fuel TB.limit ()) = configured x (cfg x) q /\
    (forall rho. guarded_reductions x () (cfg x) q b (f x.pub rho).act) in
  let one (x:S.checked p time fuel TB.limit ()) (rho:t) : Lemma (ok x ==>
    S.cost x () h b (f x.pub rho) <=. S.cost_with_pair x () h b (f x.pub rho) (Sec.cost q)) =
    if ok x then (
      [@@FStar.Attributes.inline_let_vc] let a = f x.pub rho in
      [@@FStar.Attributes.inline_let_vc] let k = S.endpoint x () in
      let pair (i j:nat) : Lemma (i < j /\ j < b.actions ==>
        G.probability (T.experiment b k a.act) (Hit.hit h (i,j)) <=. Sec.cost q) =
        if i < j && j < b.actions then checked_pair () x q (cfg x) b a.act i j in
      FStar.Classical.forall_intro_2 pair;
      Sec.picked_bound b.actions h (T.experiment b k a.act) (Sec.cost q);
      S.bound_pair x () h b a (Sec.cost q)) in
  FStar.Classical.forall_intro_2 one;
  average d coins (fun x rho -> S.cost x () h b (f x.pub rho))
    (fun x rho -> S.cost_with_pair x () h b (f x.pub rho) (Sec.cost q)) ok
    (D.probability (N.experiments b (S.setup () d) coins f N.Authentication) Atlas.KeySchedule.ActiveFirstReport.yes)

let sampled (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\
    (forall rho. reductions x () (cfg x) q b (f x.pub rho).act)))
    (ensures D.probability (N.experiments b (S.setup () d) coins f N.Authentication) Atlas.KeySchedule.ActiveFirstReport.yes <=.
      G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q)))) =
  S.sampled p time fuel TB.limit () q.hash b d coins f;
  let ok (x:S.checked p time fuel TB.limit ()) = configured x (cfg x) q /\ (forall rho. reductions x () (cfg x) q b (f x.pub rho).act) in
  let one (x:S.checked p time fuel TB.limit ()) (rho:t) : Lemma (ok x ==>
    S.cost x () q.hash b (f x.pub rho) <=. S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q)) =
    if ok x then fixed () x q (cfg x) b (f x.pub rho) in
  FStar.Classical.forall_intro_2 one;
  average d coins (fun x rho -> S.cost x () q.hash b (f x.pub rho))
    (fun x rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q)) ok
    (D.probability (N.experiments b (S.setup () d) coins f N.Authentication) Atlas.KeySchedule.ActiveFirstReport.yes)

module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Nom = Atlas.KeySchedule.ActiveAppNomination
module Hop = Atlas.KeySchedule.ActiveKeyAuthenticationHop
module Filter = Atlas.KeySchedule.TerminalFilter

let indexed_application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (eps:nat -> Tot real) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\ (forall rho. reductions x () (cfg x) q b (f x.pub rho).act)) /\
      (forall j. j < b.actions ==> SSProve.Game.gap_le (Index.per_index b (S.setup () d) coins f false j)
        (Index.per_index b (S.setup () d) coins f true j) (eps j)))
    (ensures (let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q))) in
      N.meets_budget b (S.setup () d) coins f auth (auth +. Index.sum eps b.actions))) =
  sampled p time fuel () q b d cfg coins f;
  let setup = S.setup () d in
  let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q))) in
  D.expect_ext (N.experiments b setup coins f N.Authentication) (D.indicator Atlas.KeySchedule.ActiveFirstReport.yes) (D.indicator Filter.accepts);
  Index.budget b setup coins f eps; Nom.exact b setup coins f; Hop.budget b setup coins f auth (Index.sum eps b.actions)

module Reports = Atlas.KeySchedule.ActiveAppReportBudget

let application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (eps:N.setup E.local -> t -> Reports.charges E.local) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\ (forall rho. reductions x () (cfg x) q b (f x.pub rho).act)) /\
      (forall j. j < b.actions ==> D.supported (S.setup () d) (Reports.certificates b coins f eps j)))
    (ensures (let setup = S.setup () d in
      let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q))) in
      N.meets_budget b setup coins f auth (auth +. Index.sum (Reports.sampled_charge b setup coins f eps) b.actions))) =
  let setup = S.setup () d in
  let one (j:nat) : Lemma (j < b.actions ==> SSProve.Game.gap_le (Index.per_index b setup coins f false j)
    (Index.per_index b setup coins f true j) (Reports.sampled_charge b setup coins f eps j)) =
    if j < b.actions then Reports.sampled_index b setup coins f eps j in
  FStar.Classical.forall_intro one; indexed_application p time fuel () q b d cfg coins f (Reports.sampled_charge b setup coins f eps)

module KeyTest = Atlas.KeySchedule.ActiveAppCoreTest

let computational_application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t #u:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (r:KeyTest.reductions E.local t u) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\ (forall rho. reductions x () (cfg x) q b (f x.pub rho).act)) /\
    (forall j. j < b.actions ==> D.supported (S.setup () d) (KeyTest.at_setup b coins f r j)))
    (ensures (let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q))) in
      N.meets_budget b (S.setup () d) coins f auth (auth +. Index.sum (KeyTest.sampled_cost (S.setup () d) coins r) b.actions))) =
  let one (j:nat) : Lemma (j < b.actions ==> SSProve.Game.gap_le (Index.per_index b (S.setup () d) coins f false j)
    (Index.per_index b (S.setup () d) coins f true j) (KeyTest.sampled_cost (S.setup () d) coins r j)) =
    if j < b.actions then KeyTest.sampled_bound b (S.setup () d) coins f r j in
  FStar.Classical.forall_intro one; indexed_application p time fuel () q b d cfg coins f (KeyTest.sampled_cost (S.setup () d) coins r)

let charged_application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t #u #w:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (r:KeyTest.reductions E.local t u) (v:KeyTest.traces E.local t w) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\ (forall rho. reductions x () (cfg x) q b (f x.pub rho).act)) /\
    (forall j. j < b.actions ==> D.supported (S.setup () d) (fun z -> D.supported coins (KeyTest.coupled_at b f r v j z))))
    (ensures (let setup = S.setup () d in
      let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.hash b (f x.pub rho) (Sec.cost q))) in
      N.meets_budget b setup coins f auth (auth +. Index.sum (KeyTest.sampled_charge setup coins r v) b.actions))) =
  let setup = S.setup () d in
  let one (j:nat) : Lemma (j < b.actions ==> SSProve.Game.gap_le (Index.per_index b setup coins f false j)
    (Index.per_index b setup coins f true j) (KeyTest.sampled_charge setup coins r v j)) =
    if j < b.actions then KeyTest.sampled_charged_bound b setup coins f r v j in
  FStar.Classical.forall_intro one; indexed_application p time fuel () q b d cfg coins f (KeyTest.sampled_charge setup coins r v)

let guarded_application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters{primitive_cost q}) (b:N.limits{q.turns == Round.reader b.actions})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> settings)
  (#t #u #w:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (r:KeyTest.reductions E.local t u) (v:KeyTest.traces E.local t w) :
  Lemma (requires D.supported d (fun x -> configured x (cfg x) q /\ (forall rho. guarded_reductions x () (cfg x) q b (f x.pub rho).act)) /\
      (forall j. j < b.actions ==> D.supported (S.setup () d) (fun z -> D.supported coins (KeyTest.coupled_at b f r v j z))))
    (ensures (let setup = S.setup () d in
      let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () (Hash.concrete ()) b (f x.pub rho) (Sec.cost q))) in
      N.meets_budget b setup coins f auth (auth +. Index.sum (KeyTest.sampled_charge setup coins r v) b.actions))) =
  let setup = S.setup () d in let eps = KeyTest.sampled_charge setup coins r v in
  let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () (Hash.concrete ()) b (f x.pub rho) (Sec.cost q))) in
  guarded_sampled p time fuel () q b d cfg coins f;
  let one (j:nat) : Lemma (j < b.actions ==> SSProve.Game.gap_le (Index.per_index b setup coins f false j)
    (Index.per_index b setup coins f true j) (eps j)) =
    if j < b.actions then KeyTest.sampled_charged_bound b setup coins f r v j in
  FStar.Classical.forall_intro one;
  D.expect_ext (N.experiments b setup coins f N.Authentication) (D.indicator Atlas.KeySchedule.ActiveFirstReport.yes) (D.indicator Filter.accepts);
  Index.budget b setup coins f eps; Nom.exact b setup coins f; Hop.budget b setup coins f auth (Index.sum eps b.actions)
