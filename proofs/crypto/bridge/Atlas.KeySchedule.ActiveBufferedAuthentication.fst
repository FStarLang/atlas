module Atlas.KeySchedule.ActiveBufferedAuthentication

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Sig = Atlas.KeySchedule.ActiveSampledSignature
module Origin = Atlas.KeySchedule.ActiveOriginBound
module Pre = Atlas.KeySchedule.ActivePreplay
module H = Atlas.KeySchedule.ActiveCollisionReport
module Collision = Atlas.KeySchedule.ActiveCollisionGame
module Report = Atlas.KeySchedule.ActiveFirstReport
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss
module Score = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module P = Atlas.KeySchedule.ActiveTraceProjection
module S = Atlas.KeySchedule.ActiveSigningSource
module CS = TLS13.Spec.StateMachine
module Client = Atlas.KeySchedule.ActiveClientSession
module Hop = Atlas.KeySchedule.ActiveKeyAuthenticationHop
module Filter = Atlas.KeySchedule.TerminalFilter

let cost (#c:pos) (#p:Sig.implementation E.local c) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash) =
  let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
  D.expect d (Sig.averaged b coins f) +. D.probability (Collision.game E.project h traces) (Collision.valid h) +.
    Score.probability traces (Origin.remaining h) +. of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256

let authentication (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h})
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ D.supported d (fun z -> Pre.refresh_phase z.spec z.kernel))
    (ensures D.probability (N.experiments b (Sig.setup d) coins f N.Authentication) Report.yes <=. cost b d coins f h) =
  let one (z:Sig.provisioned p) : Lemma (Pre.refresh_phase z.spec z.kernel ==> Origin.ready (Sig.tls z)) =
    if Pre.refresh_phase z.spec z.kernel then
      introduce exists (v:N.kernel CS.connection_state). S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
        Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm)) /\
        P.setup E.project z.kernel v /\ P.implements z.kernel E.project (S.contract v) /\
        P.implements z.kernel E.project Client.contract /\ Pre.refresh_phase v z.kernel with z.spec and () in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun z -> Pre.refresh_phase z.spec z.kernel) (fun z -> Origin.ready (Sig.tls z));
  D.supported_map d Sig.tls Origin.ready;
  let native = Sig.setup d in
  Sig.sampled p b d coins f h;
  Origin.finished h b native coins f

let application_budget (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h}) (good:real)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ D.supported d (fun z -> Pre.refresh_phase z.spec z.kernel) /\
    (let game = Hop.filtered_experiment b (Sig.setup d) coins f in
      SSProve.Game.gap_le (Filter.win (game false)) (Filter.win (game true)) good))
    (ensures (let auth = cost b d coins f h in N.meets_budget b (Sig.setup d) coins f auth (auth +. good))) =
  authentication p b d coins f h;
  let native = Sig.setup d in
  D.expect_ext (N.experiments b native coins f N.Authentication) (D.indicator Report.yes) (D.indicator Filter.accepts);
  Hop.budget b native coins f (cost b d coins f h) good

module Startup = Atlas.KeySchedule.ActiveStartupOrigin
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module T = Atlas.KeySchedule.ActiveChronology

let ordered_cost (#c:pos) (#p:Sig.implementation E.local c) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash) =
  let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
  D.expect d (Sig.averaged b coins f) +. D.probability (Collision.game E.project h traces) (Collision.valid h) +.
    Score.probability traces (fun st -> Origin.remaining h st && not (Replay.alarm st)) +.
    of_int (2 * Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256

private let phase (z:N.setup E.local) = let (|_,k|) = z in
  P.implements k E.project Client.contract /\ Startup.startup_phase k

private let sampled_alarm (#t:Type0) (b:N.limits) (setup:N.law (N.setup E.local){D.supported setup phase})
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  : Lemma (Score.probability (D.bind setup (Report.trace_at b coins f)) Replay.alarm <=.
    of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256) =
  let cost = of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256 in
  SSProve.Word.point_mass_bounds 256;
  assert (0.0R <=. cost);
  let at = Report.trace_at b coins f in
  let one (z:N.setup E.local) : Lemma (phase z ==> Score.probability (at z) Replay.alarm <=. cost) =
    if phase z then (
      let (|pub,k|) = z in
      let law (rho:t) = T.experiment b k (f pub rho).act in
      let each (rho:t) : Lemma (Score.probability (law rho) Replay.alarm <=. cost) =
        Startup.security b k (f pub rho).act in
      FStar.Classical.forall_intro each;
      D.supported_all coins (fun rho -> Score.probability (law rho) Replay.alarm <=. cost);
      Score.upper coins (fun rho -> Score.probability (law rho) Replay.alarm) cost;
      Score.bind coins law (Score.indicator Replay.alarm);
      Report.trace_at_eq b coins f pub k;
      assert (z == (|pub,k|));
      D.bind_ext coins (fun rho -> T.experiment b k (f pub rho).act) law;
      assert (at z == D.bind coins law)) in
  FStar.Classical.forall_intro one;
  D.supported_mono setup phase (fun z -> Score.probability (at z) Replay.alarm <=. cost);
  Score.upper setup (fun z -> Score.probability (at z) Replay.alarm) cost;
  Score.bind setup at (Score.indicator Replay.alarm)

let phases (#c:pos) (#p:Sig.implementation E.local c) (z:Sig.provisioned p) =
  Pre.refresh_phase z.spec z.kernel /\ Startup.startup_phase z.kernel

private let twice (n:nat) (p:real) : Lemma (of_int n *. p +. of_int n *. p == of_int (2*n) *. p) = ()

let ordered_authentication (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p){D.supported d phases}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h})
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.probability (N.experiments b (Sig.setup d) coins f N.Authentication) Report.yes <=. ordered_cost b d coins f h) =
  let native = Sig.setup d in let traces = D.bind native (Report.trace_at b coins f) in
  D.supported_mono d phases (fun z -> Pre.refresh_phase z.spec z.kernel);
  D.supported_mono d phases (fun z -> phase (Sig.tls z));
  D.supported_map d Sig.tls phase;
  authentication p b d coins f h;
  sampled_alarm b native coins f;
  Score.split traces (Origin.remaining h) Replay.alarm;
  twice (Loss.pairs 0 b.actions) (SSProve.Word.point_mass 256)

let ordered_application_budget (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p){D.supported d phases}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h}) (good:real)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\
    (let game = Hop.filtered_experiment b (Sig.setup d) coins f in
      SSProve.Game.gap_le (Filter.win (game false)) (Filter.win (game true)) good))
    (ensures (let auth = ordered_cost b d coins f h in N.meets_budget b (Sig.setup d) coins f auth (auth +. good))) =
  ordered_authentication p b d coins f h;
  let native = Sig.setup d in
  D.expect_ext (N.experiments b native coins f N.Authentication) (D.indicator Report.yes) (D.indicator Filter.accepts);
  Hop.budget b native coins f (ordered_cost b d coins f h) good

module Pair = Atlas.KeySchedule.ActiveOrderedPair

let native_initial (#c:pos) (#p:Sig.implementation E.local c) (z:Sig.provisioned p) =
  forall name. Startup.stored (z.spec.init_client name) == None

let sampled_pair (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p){D.supported d native_initial}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h})
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (D.bind (Sig.setup d) (Report.trace_at b coins f)) (Pair.certified h)) =
  let good = Pair.certified h in let at = Report.trace_at b coins f in
  let one (z:Sig.provisioned p) : Lemma (native_initial z ==> D.supported (at (Sig.tls z)) good) =
    if native_initial z then (
      let law (rho:t) = T.experiment b z.kernel (f z.pub rho).act in
      let each (rho:t) : Lemma (D.supported (law rho) good) = Pair.experiment b h z.spec z.kernel (f z.pub rho).act in
      FStar.Classical.forall_intro each;
      D.supported_all coins (fun rho -> D.supported (law rho) good);
      D.supported_bind coins law good;
      Report.trace_at_eq b coins f z.pub z.kernel;
      D.bind_ext coins (fun rho -> T.experiment b z.kernel (f z.pub rho).act) law;
      assert (Sig.tls z == ((|z.pub,z.kernel|) <: N.setup E.local)) by (FStar.Tactics.trefl ());
      assert (at (Sig.tls z) == D.bind coins law)) in
  FStar.Classical.forall_intro one;
  D.supported_mono d native_initial (fun z -> D.supported (at (Sig.tls z)) good);
  D.supported_map d Sig.tls (fun z -> D.supported (at z) good);
  D.supported_bind (Sig.setup d) at good

module Frontier = Atlas.KeySchedule.ActiveIssuanceFrontier
module Ex = Atlas.KeySchedule.ActiveExponentPrefix
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module Cut = Atlas.KeySchedule.ActiveCut
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Address = Atlas.KeySchedule.ActiveReportHandle
module X = Atlas.KeySchedule.X25519
module L = FStar.List.Tot
module HTrace = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Index = Atlas.KeySchedule.ActiveIssuanceIndex

let classified_after (f:X.functions) (base:TLS.Components.state) (h:Atlas.KeySchedule.ActiveFinishedInstall.handle)
  (prefix:list Atlas.KeySchedule.ActiveFinishedCut.tick) =
  forall later tick a b. Ex.issuance_at (Ex.replay f base (tick::L.append later prefix)) tick =!=
    Ex.NeedsPeerClassification h a b

let boundary (f:X.functions) (base:TLS.Components.state) (r:Cut.cut CS.connection_state) =
  Some? (Address.report_address r) /\
  (let h = Some?.v (Address.report_address r) in
   exists later t past sid. r.prior == L.append later (t::past) /\
     HR.emitted t == Some {HR.handle=h;side=N.Server;sid} /\ HR.replay past h == None /\
     Ex.issuance_at (Ex.replay f base (t::past)) t == Ex.Honest h /\
     classified_after f base h (t::past) /\
     (forall s. Frontier.tracks past s ==> Index.fresh h s))

private let locate (f:X.functions{X.realizes f}) (base:TLS.Components.state)
  (client:N.sid) (r:Cut.cut CS.connection_state{Pair.ordered r client})
  : Lemma (boundary f base r) =
  let h = Some?.v (Address.report_address r) in let v = Some?.v (Startup.stored r.after) in
  eliminate exists later server mid startup old sid (src:Auth.source) (op:HTrace.step) (d:TLS13.Bytes.bytes_of_len 128) out.
    r.prior == L.append later (server::L.append mid (startup::old)) /\
    r.intended == Some (src.cred.verification_point <: N.point) /\ HR.matches sid op server /\
    HTrace.valid src.cred.identity src.cred.scalar op /\ op.action == HTrace.Flight BH.ServerFlightOk d out /\
    HR.emitted server == Some {HR.handle=h;side=N.Server;sid} /\ HR.replay (L.append mid (startup::old)) h == None /\
    Startup.at client v startup /\ Pair.derives v d op h with (
      let past = L.append mid (startup::old) in
      Ex.matched_request f base client sid startup server mid old v op src.cred.identity src.cred.scalar d out h;
      let each later tick a b = Ex.later_issuance f base client sid startup server mid old v op
        src.cred.identity src.cred.scalar d out h later tick a b in
      FStar.Classical.forall_intro (fun later -> FStar.Classical.forall_intro (fun tick ->
        FStar.Classical.forall_intro (fun a -> FStar.Classical.forall_intro (each later tick a))));
      introduce exists l t p j. r.prior == L.append l (t::p) /\
        HR.emitted t == Some {HR.handle=h;side=N.Server;sid=j} /\ HR.replay p h == None /\
        Ex.issuance_at (Ex.replay f base (t::p)) t == Ex.Honest h /\
        classified_after f base h (t::p) /\
        (forall s. Frontier.tracks p s ==> Index.fresh h s)
      with later server past sid and (
        introduce forall s. Frontier.tracks past s ==> Index.fresh h s with (
          if Frontier.tracks past s then assert (Atlas.KeySchedule.ActiveFirstIssuance.absent h s))))

module Material = Atlas.KeySchedule.ActiveTargetMaterial
module Route = Atlas.KeySchedule.ActiveProducerRoute

let target_check (r:Cut.cut CS.connection_state) (h:H.hash) (st:T.state E.local) =
  Some? r.observed /\ Some? (Address.report_address r) /\
  (let target = Some?.v (Address.report_address r) in let sht = (Some?.v r.observed).server_hs in
   (forall endpoint. Material.uses target sht endpoint) /\
   (match Report.report E.project h st with
   | Report.Finished msg v -> TLS13.Bytes.length msg <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
      v == TLS13.Crypto.Spec.hmac_sha256 (TLS13.Keys.finished_key sht) (h msg) /\
      not (L.mem (h msg) (Route.seen target r.prior))
   | _ -> False))

let at_boundary (f:X.functions) (base:TLS.Components.state) (h:H.hash) (st:T.state E.local) =
  Origin.remaining h st /\ not (Replay.alarm st) ==>
    (exists n client raw. Guess.first_bad st.past == Some (n,client) /\ Cut.first client st.past == Some raw /\
      boundary f base (P.cut E.project raw) /\ Pair.diagnosed h st (P.cut E.project raw) /\
      target_check (P.cut E.project raw) h st)

let sampled_boundary (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p){D.supported d native_initial}) (coins:N.law t) (strategy:N.public_setup -> t -> N.adversary)
  (h:H.hash{H.realizes h}) (f:X.functions{X.realizes f}) (base:TLS.Components.state)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (D.bind (Sig.setup d) (Report.trace_at b coins strategy)) (at_boundary f base h)) =
  sampled_pair p b d coins strategy h;
  let one (st:T.state E.local) : Lemma (Pair.certified h st ==> at_boundary f base h st) =
    if Pair.certified h st /\ Origin.remaining h st /\ not (Replay.alarm st) then (
      let Some (n,i) = Guess.first_bad st.past in let Some raw = Cut.first i st.past in
      let r = P.cut E.project raw in
      locate f base i r;
      let Report.Finished msg v = Report.report E.project h st in
      Route.reported r msg v;
      Material.reported r i msg v;
      assert (h msg == TLS13.Crypto.Spec.sha256 msg);
      introduce exists m j a. Guess.first_bad st.past == Some (m,j) /\ Cut.first j st.past == Some a /\
        boundary f base (P.cut E.project a) /\ Pair.diagnosed h st (P.cut E.project a) /\
        target_check (P.cut E.project a) h st with n i raw and ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono (D.bind (Sig.setup d) (Report.trace_at b coins strategy)) (Pair.certified h) (at_boundary f base h)
