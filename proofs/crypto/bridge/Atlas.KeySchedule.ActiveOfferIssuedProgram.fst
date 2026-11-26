module Atlas.KeySchedule.ActiveOfferIssuedProgram

open FStar.Real
module A = Atlas.KeySchedule.ActiveSharedOffer
module Init = Atlas.KeySchedule.ActiveClientStart
module S = Atlas.KeySchedule.ClientStartupSampling
module J = Atlas.KeySchedule.ActivePairOfferJournal
module R = Atlas.KeySchedule.ActiveOfferRefresh
module C = Atlas.KeySchedule.ActiveOfferRefreshCommit
module St = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Native = Atlas.KeySchedule.ActiveOfferRefreshNative
module Entry = Atlas.KeySchedule.ActiveOfferIssuedEntry
module Cut = Atlas.KeySchedule.ActiveOfferAcceptanceBoundary
module Keys = Atlas.KeySchedule.ActiveOfferKeyBoundary
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Route = Atlas.KeySchedule.ActiveOfferBoundaryRoute
module Target = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module Compare = Atlas.KeySchedule.ActivePairIssuedComparison
module Ind = Atlas.KeySchedule.ActivePairInstalledInduction
module Pen = Atlas.KeySchedule.ActivePairPendingKeys
module Ker = Atlas.KeySchedule.ActivePairInstalledKernel
module Joint = Atlas.KeySchedule.ActivePairJointState
module Replay = Atlas.KeySchedule.ActivePairControllerReplay
module H = Atlas.KeySchedule.ActivePairHelloGame
module Hdr = Atlas.KeySchedule.ActivePairHello
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Pos = Atlas.KeySchedule.ActivePairPositions
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module B = TLS13.Bytes
module X = Atlas.KeySchedule.X25519
module Pub = Atlas.KeySchedule.ClientHelloSampling
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module I = Atlas.KeySchedule.ActivePairInterleaving
module Frame = Atlas.KeySchedule.ActivePairRefreshEntry
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Ref = Atlas.KeySchedule.ActivePairRefresh
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module On = Atlas.KeySchedule.ActivePairOnlineFlight
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module Max = TLS13.Impl.ConnectionState.Bounds
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Sch = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Ex = Atlas.KeySchedule.DHExecution
module Plan = Atlas.KeySchedule.Plan
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module SZ = FStar.SizeT
module RD = Atlas.KeySchedule.RecordRead
module Fin = Atlas.KeySchedule.Finished
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore

private let work (b w:nat) : Lemma (0 <= min b w /\ min b w <= w) =
  if b <= w then () else ()

private let fuel (bound:nat) (rem:nat{rem <= bound}) (t:nat{Fuel.reader bound <= t}) :
  Lemma (Fuel.reader rem <= t+1 /\ t+1-1 == t) =
  if rem < bound then Fuel.reader_next bound rem

private let probability_eq (#s:Type0) (d e:D.dist s{d == e}) (p q:s -> GTot bool) :
  Lemma (requires p == q) (ensures G.probability d p == G.probability e q) = ()

private let visible client blank (st:T.state E.local) (act:N.action) rem (prior:W.local) out flag :
  Lemma (let z = J.Guess st (Some act) rem in
    let stamp:St.output = ((A.report client blank (prior,z),out),flag) in
    snd (fst (fst stamp)) == Atlas.KeySchedule.ActivePairRefreshWait.Guessed
      (Atlas.KeySchedule.ActivePairFlightSuffix.table client client blank (Atlas.KeySchedule.ActivePairMonitorErase.erase st.world))
      (Some act) rem) = ()

private let controller (#g:Joint.issued) (y:Pen.online g) blank b k a :
  v:(Atlas.KeySchedule.ActivePairFlightBoundary.boundary E.local ->
    Atlas.KeySchedule.ActiveTargetInteraction.turn g.handle g.alg
      (Atlas.KeySchedule.ActivePairFlightMachine.state E.local g.client)){
    v == On.tail g.client blank b k a g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc} =
    On.tail g.client blank b k a g.profile.width y.plan (SZ.v g.profile.other)
      y.tools.decoder y.tools.builder y.nodes y.kc

private let selected client blank d codec policy z (p:R.plan) s :
  Lemma (requires Target.plan_at client blank d codec policy z == Some (p,s))
    (ensures R.select client d codec z == Some p) =
  match R.select client d codec z,z with | Some _,Atlas.KeySchedule.ActivePairRefreshWait.Guessed _ (Some (N.Drive _ _ _)) _ -> ()
  | _ -> false_elim ()

private let commit client (server:N.sid{client <> server}) blank b k d codec (x:X.functions{X.realizes x})
  (pub:Pub.p256_public_function{Pub.realizes_p256 pub}) (st:T.state E.local) (cell:Ref.cell st server)
  o (cap:nat{cap <= st.world.output_left}) rem prior (src:Src.source) ticks
  (ep:Mix.endpoint src ticks{ep == cell.local /\ Flight.selected d ep}) draw :
  Lemma (let n = min o (B.length cell.pending) in let out = H.native src ticks ep n cap draw in
    let z = J.Guess st (Some (N.Drive server o cap)) rem in let stamp:St.output = (((prior,U.leaf client blank z),Some out),Some (Some? draw)) in
    let q = Mix.issue src ticks ep n cap draw in let post = T.driven k st server cell n cap (min b.N.per_drive st.world.work_left) (N.Drive server o cap) q in
    match C.committed b blank stamp with | None -> False | Some (copy,r) -> r == rem /\
      I.agrees (Atlas.KeySchedule.ActivePairFlightSuffix.pair client server) (Atlas.KeySchedule.ActivePairMonitorErase.erase post.world) copy) =
  let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o cell.pending in
  let q = Mix.issue src ticks ep n cap draw in
  Atlas.KeySchedule.ActiveClassicalPreplay.equal_draw d codec x pub src ticks ep n cap draw;
  C.frame client server blank b k o cap st cell d codec x pub () draw;
  let z = J.Guess st (Some (N.Drive server o cap)) rem in
  let w = Atlas.KeySchedule.ActivePairFlightSuffix.table client client blank (Atlas.KeySchedule.ActivePairMonitorErase.erase st.world) in
  assert (U.leaf client blank z == Atlas.KeySchedule.ActivePairRefreshWait.Guessed w (Some (N.Drive server o cap)) rem);
  assert ((H.native src ticks ep n cap draw).reply == N.Output q.emitted q.outcome)

let real (client server:N.sid{client <> server}) blank (pf:U.profile) (b:N.limits)
  (k:N.kernel E.local{Domain.admissible k}) a (i j:nat{i < j}) (start:CS.handshake_start)
  (st:T.state E.local{Domain.ready k st /\ FStar.List.Tot.length st.past == j /\ st.world.work_left > 0 /\
    Pos.start client i (Trace.trace E.project st.past) == Some start /\ Peer.owner client i (Trace.trace E.project st.past)})
  (prior:W.local{U.tracked client pf prior st}) (cell:Ref.cell st server) o (cap:nat{cap <= st.world.output_left})
  (rem:nat{j+1+rem <= b.actions}) d codec policy (src:Src.source)
  (p:R.plan) (s:Sel.plan{s.server == server /\ s.ticks == p.ticks /\
    s.cut == I.DriveAt (Frame.shadow client server blank st.world) server o cap rem})
  (ep:Mix.endpoint src p.ticks{ep == cell.local /\ Flight.selected d ep /\ SH.ready ep.conn /\
    not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\ p.room == SH.send_room ep.conn /\
    p.cap == cap /\ p.build == R.builder codec ep.conn /\ s.header == Hdr.header_of ep.conn /\
    s.ingress.physical == ep.physical /\ s.ingress.ahead == ep.ahead})
  (x:X.functions{X.realizes x}) (pub:Pub.p256_public_function{Pub.realizes_p256 pub})
  (sk:Cr.x25519_private{Hdr.classical ep.conn sk /\ p.peer == x.public sk /\
    start.start_client_key_share_public == x.public sk /\ start.start_client_key_share_private == Some sk})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (coins:S.outcome{let _,v,_ = Init.unpack coins in v == Some sk})
  (draw:B.bytes_of_len 128{Some? (Entry.receipt p x draw).issued /\ not (Setup.Closed? (Setup.initial (Entry.receipt p x draw) prior))})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees Max.max_transcript_len pr})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees Max.max_transcript_len parse})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (turns:pos{Fuel.reader rem <= turns})
  (rd:(alg:Cr.aead_alg -> RD.message_decoder){forall alg. RD.message_realizes Atlas.KeySchedule.ActiveServerInput.capacity alg 0 (rd alg)})
  (builder:Fin.builder{Fin.realizes Atlas.KeySchedule.ActiveTranscriptBounds.limit builder})
  (expand:(alg:Cr.aead_alg -> Tr.expand alg){forall alg key l. expand alg key l == Tr.native alg key l})
  (tools:Target.handlers) (m:Tools.material{Atlas.KeySchedule.Signing.concrete m.server.identity m.server.scalar == src.signer /\
    (match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == m.chain | None -> False)})
  capacity (fallback:Route.after) miss :
  Lemma (requires (let z = J.Guess st (Some (N.Drive server o cap)) rem in
    Target.plan_at client blank d codec policy (U.leaf client blank z) == Some (p,s) /\
    tools s == Some (Tools.provision (CS.aead_alg_of_cipher_suite s.header.suite) pf.cfg capacity b.actions m policy) /\
    (forall (g:Joint.issued) (ctx:Ind.context g TLS.OutputFunctionality.state) (y:Pen.online g).
      Compare.configured ctx y client server pf src (Entry.receipt p x draw) k b i j a start blank s prior m
        (rd (CS.aead_alg_of_cipher_suite s.header.suite)) builder capacity policy ==> Compare.dispatches ctx y x rem)))
    (ensures (let z = J.Guess st (Some (N.Drive server o cap)) rem in let path:R.path = (coins,(prior,z)),R.Attempt p (Some draw) in
      let go = Target.after client blank b k a (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (SZ.v pf.other)
        rd builder tools hash (turns-1) expand mac fallback in
      G.probability (Native.resumed client b k a d codec x pub path) (Hit.hit hash (i,j)) <=.
      Bind.scored (Route.route client blank b k a d codec go miss) (Step.step pr x parse) (D.indicator Replay.real_bit)
        (St.projection client blank x TLS.Components.initial () path))) =
  let z = J.Guess st (Some (N.Drive server o cap)) rem in let before:A.path = coins,(prior,z) in
  let path:R.path = before,R.Attempt p (Some draw) in let out = Entry.receipt p x draw in
  let stamp:St.output = ((A.report client blank (snd before),Some out),Some true) in
  let alg = CS.aead_alg_of_cipher_suite s.header.suite in let dec = rd alg in
  let go = Target.after client blank b k a (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy
    (SZ.v pf.other) rd builder tools hash (turns-1) expand mac fallback in
  let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o cell.pending in
  work b.per_drive st.world.work_left;
  let q = Mix.issue src p.ticks ep n cap (Some draw) in
  let post = T.driven k st server cell n cap (min b.per_drive st.world.work_left) (N.Drive server o cap) q in
  let g = Entry.issued client server pf b k st prior cell o cap src p.ticks ep codec x sk p draw in
  let pk,raw = Some?.v out.issued in let tr = Enc.from_bytes raw in let u = DH.encode p.peer in
  assert (pk == DH.encode (x.public (H.exponent draw)));
  let secret = Some?.v (x.shared sk (x.public (H.exponent draw))) in
  let m0 = Mat.atlas secret raw raw in let row = Sch.make_nodes u pk tr tr in let nodes = Sch.make_nodes u pk tr [] in
  let kc,ks = HK.answers row m0 in let db = Plan.finish pr (Ex.combined x sk (H.exponent draw)) (Sch.handshake_witnesses row m0) in
  let t:Ker.tools g = {chain=m.chain;decoder=dec;builder} in
  assert (Sc.server nodes == g.handle);
  let y:Pen.online g = {tools=t;prior;plan=s;out;nodes;kc} in
  let other = controller y blank b k a in
  let ctx:Ind.context g TLS.OutputFunctionality.state = {blank;b;k;adv=a;i;j;start;hash;mac;
    tools=Tools.provision alg pf.cfg capacity b.actions m policy;key=Tr.native alg g.ks Tr.RecordKey;
    iv=Tr.native alg g.ks Tr.RecordIV;fin=Tr.native alg g.ks Tr.Finished;other;
    handler=TLS.OutputFunctionality.step;store=Replay.recorded nodes kc ks} in
  Compare.encoded row m0;
  assert (ctx.blank == blank /\ ctx.b == b /\ ctx.k == k /\ ctx.adv == a /\ ctx.hash == hash /\ ctx.mac == mac /\
    ctx.i == i /\ ctx.j == j /\ g.client == client /\ g.profile == pf /\ y.tools.builder == builder /\ y.kc == kc);
  assert (ctx.other == other /\ y.tools == t /\ y.nodes == nodes /\ y.plan == s);
  Ker.provision ctx t m capacity policy s nodes kc;
  assert (Compare.configured ctx y client server pf src out k b i j a start blank s prior m dec builder capacity policy) by
    (FStar.Tactics.norm [delta_only [`%Compare.configured]; iota; zeta]; FStar.Tactics.smt ());
  eliminate forall (g':Joint.issued) (x':Ind.context g' TLS.OutputFunctionality.state) (y':Pen.online g').
    Compare.configured x' y' client server pf src out k b i j a start blank s prior m dec builder capacity policy ==>
      Compare.dispatches x' y' x rem with g ctx y;
  Cut.prepared ctx y st cell o cap rem ep draw x sk;
  Entry.draw_score client server i j b k a hash d codec x pub st cell o cap rem prior coins src p.ticks ep sk p (Some draw);
  selected client blank d codec policy (U.leaf client blank z) p s;
  Keys.native_keys client blank b k a d codec pr x parse () before sk p draw go miss (D.indicator Replay.real_bit);
  commit client server blank b k d codec x pub st cell o cap rem prior src p.ticks ep (Some draw);
  let Some (copy,_) = C.committed b blank stamp in
  visible client blank st (N.Drive server o cap) rem prior (Some out) (Some true);
  let go' = Target.after g.client ctx.blank ctx.b ctx.k ctx.adv (SZ.v g.profile.network)
    g.profile.ser g.profile.clear g.profile.cfg g.profile.width d codec policy (SZ.v g.profile.other)
    rd y.tools.builder tools ctx.hash (turns-1) expand ctx.mac fallback in
  assert (go' == go);
  assert (Hit.hit ctx.hash (ctx.i,ctx.j) == Hit.hit hash (i,j));
  assert (T.run ctx.b ctx.k ctx.adv rem post == T.run b k a rem post);
  assert (Route.resume g.client ctx.blank ctx.b ctx.k ctx.adv go' miss stamp (Some (y.kc,ks)) ==
    Route.resume client blank b k a go miss stamp (Some (kc,ks)));
  Cut.resumed ctx y ks rem turns post copy d codec policy tools rd expand fallback miss stamp p (Step.step pr x parse) db;
  calc (<=.) {
    G.probability (Native.resumed client b k a d codec x pub path) (Hit.hit hash (i,j));
    == {} Ref.after b k a rem hash i j server o cap st cell q;
    == {} G.probability (T.run b k a rem post) (Hit.hit hash (i,j));
    == {probability_eq (T.run b k a rem post) (T.run ctx.b ctx.k ctx.adv rem post)
          (Hit.hit hash (i,j)) (Hit.hit ctx.hash (ctx.i,ctx.j))}
       G.probability (T.run ctx.b ctx.k ctx.adv rem post) (Hit.hit ctx.hash (ctx.i,ctx.j));
    <=. {} D.probability (SSProve.Stopped.run (Route.resume g.client ctx.blank ctx.b ctx.k ctx.adv go' miss stamp (Some (y.kc,ks))) (Step.step pr x parse) db) Replay.real_bit;
    == {} D.probability (SSProve.Stopped.run (Route.resume client blank b k a go miss stamp (Some (kc,ks))) (Step.step pr x parse) db) Replay.real_bit;
    == {} Bind.scored (Route.route client blank b k a d codec go miss) (Step.step pr x parse) (D.indicator Replay.real_bit)
      (St.projection client blank x TLS.Components.initial () path);
  }

module Table = Atlas.KeySchedule.ActiveOfferHandlers
module Cover = Atlas.KeySchedule.ActiveOfferCoverage
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Reach = Atlas.KeySchedule.ActiveOfferReachability
module Res = Atlas.KeySchedule.ActivePairOfferResidual
module Material = Atlas.KeySchedule.ActivePairRefreshMaterial
module Names = Atlas.KeySchedule.ActiveSessionNames
module Named = Atlas.KeySchedule.ActivePairCutName
module Mass = Atlas.KeySchedule.ActiveOfferChargedMass
module Flag = Atlas.KeySchedule.ActiveNamedConfiguration

private let live_score client b k a d codec x pub hash i j (path:R.path) :
  Lemma (requires Entry.issued_path x path /\ 0.0R <. Mass.score b k a hash i j (fst path) /\ Mass.gated i j (fst path))
    (ensures Entry.issued_score client b k a d codec x pub hash i j path ==
      G.probability (Native.resumed client b k a d codec x pub path) (Hit.hit hash (i,j))) = ()

let code client blank (pf:U.profile) (b:N.limits) k a d codec policy capacity hash turns mac fallback miss =
  let go = Target.after client blank b k a (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (SZ.v pf.other)
    (Table.decoders ()) (Tail.finished_builder ()) (Table.provision client pf.cfg.config_server_name k pf.cfg capacity b.actions policy)
    hash turns (Table.expansions ()) mac fallback in
  Route.route client blank b k a d codec go miss

let value client blank (pf:U.profile) b k a d codec policy capacity hash turns mac fallback miss pr x parse
  (_:unit{not TLS13.KEX.client_offers_hybrid}) path =
  Bind.scored (code client blank pf b k a d codec policy capacity hash turns mac fallback miss)
    (Step.step pr x parse) (D.indicator Replay.real_bit) (St.projection client blank x TLS.Components.initial () path)

private let rec nonnegative (#t:Type0) (law:D.dist t) (win:t -> bool) :
  Lemma (0.0R <=. D.probability law win) (decreases law) =
  match law with | D.Return v -> if win v then () else ()
  | D.Weighted _ l r | D.Choice l r -> nonnegative l win; nonnegative r win | D.Abort -> ()

let point client blank (i:nat) (j:nat{i < j}) (b:N.limits) (limit:nat{limit <= b.actions})
  (pf:U.profile) (k:Res.kernel pf) a codec policy capacity
  (x:X.functions{X.realizes x}) (pub:Pub.p256_public_function{Pub.realizes_p256 pub})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees Max.max_transcript_len pr})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees Max.max_transcript_len parse})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (turns:nat{Fuel.reader b.actions <= turns})
  fallback miss (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) :
  Lemma (requires (let t = fst path in let nm = pf.cfg.config_server_name in
    Reach.tracked client i j limit k pf x pub () t /\ Named.named client nm (J.state_at (snd (snd t))).world /\
    Entry.available client i j b k a hash blank codec policy x () t /\
    Cover.usable client nm blank k pf.cfg capacity b.actions k.credentials codec policy t /\
    R.selected_on client blank k.credentials codec path /\
    (forall start. Compare.provisioned client blank pf b k a i j start x capacity policy)))
    (ensures Entry.issued_score client b k a k.credentials codec x pub hash i j path <=.
      value client blank pf b k a k.credentials codec policy capacity hash turns mac fallback miss pr x parse () path) =
  let t,sample = path in let coins,(prior,z) = t in let d = k.credentials in let nm = pf.cfg.config_server_name in
  let go = code client blank pf b k a d codec policy capacity hash turns mac fallback miss in
  let ending = St.projection client blank x TLS.Components.initial () path in
  (match ending with | SSProve.Stopped.Win -> () | SSProve.Stopped.Normal (stamp,db) ->
    nonnegative (SSProve.Stopped.run (go stamp) (Step.step pr x parse) db) Replay.real_bit);
  if Entry.issued_path x path && 0.0R <. Mass.score b k a hash i j t && Mass.gated i j t then (
    Reach.charged_at client i j limit b pf k a hash blank d codec x pub () t;
    let Some random,Some sk,Some aux = Init.unpack coins in let start = Init.start x pub pf.cfg random sk aux in
    let J.Guess st (Some (N.Drive server o cap)) rem = z in
    let R.Attempt p (Some draw) = sample in
    let Some (selected,s) = Target.plan_at client blank d codec policy (U.leaf client blank z) in
    assert (selected == p);
    R.visible_plan client blank d codec z; R.selected_cell client d codec st.world server o cap rem p;
    let Some cell = st.world.at server in let Some sn = Names.name N.Server server st.world.public_log in
    let Some cred = N.lookup sn d in let cfg = cell.local.conn.cs_model.model_config in let src = Material.credential_source cred cfg in
    let table = Table.provision client nm k pf.cfg capacity b.actions policy in
    assert (Some? (table s) /\ table s == Tools.selected client k s pf.cfg capacity b.actions policy);
    let Some m = Tools.resolve client k s in
    let world = Frame.shadow client server blank st.world in
    assert (s.cut == I.DriveAt world server o cap rem /\ world.public_log == st.world.public_log);
    assert (N.lookup nm d == Some m.client /\ m.server == cred);
    let alg = CS.aead_alg_of_cipher_suite s.header.suite in let rd = Table.decoders () in let builder = Tail.finished_builder () in
    let out = Entry.receipt p x draw in
    eliminate forall start. Compare.provisioned client blank pf b k a i j start x capacity policy with start;
    let dispatch (g:Joint.issued) (ctx:Ind.context g TLS.OutputFunctionality.state) (y:Pen.online g) :
      Lemma (Compare.configured ctx y client server pf src out k b i j a start blank s prior m (rd alg) builder capacity policy ==>
        Compare.dispatches ctx y x rem) =
      eliminate forall srv prefix r (plan:Sel.plan) (material:Tools.material) (c:N.cell E.local) (h:H.receipt{Some? h.issued})
        (g':Joint.issued) (ctx':Ind.context g' TLS.OutputFunctionality.state) (y':Pen.online g').
        let source = Material.credential_source material.server c.local.conn.cs_model.model_config in
        let decoder = Tail.record_decoder (CS.aead_alg_of_cipher_suite plan.header.suite) in
        r <= b.actions /\ Tools.resolve client k plan == Some material /\ N.lookup nm d == Some material.client /\
        Flag.identity source.cfg material.server /\
        Compare.configured ctx' y' client srv pf source h k b i j a start blank plan prefix material decoder builder capacity policy ==>
        Compare.dispatches ctx' y' x r with server prior rem s m cell out g ctx y in
    FStar.Classical.forall_intro_3 dispatch;
    Domain.from_history k st;
    assert (j+1+rem <= limit);
    fuel b.actions rem turns;
    live_score client b k a d codec x pub hash i j path;
    let next = Target.after client blank b k a (SZ.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy
      (SZ.v pf.other) rd builder table hash turns (Table.expansions ()) mac fallback in
    assert (go == Route.route client blank b k a d codec next miss);
    assert (value client blank pf b k a d codec policy capacity hash turns mac fallback miss pr x parse () path ==
      Bind.scored (Route.route client blank b k a d codec next miss) (Step.step pr x parse) (D.indicator Replay.real_bit) ending);
    eliminate exists (ep:Mix.endpoint src p.ticks). ep == cell.local /\ Hdr.classical ep.conn sk /\ SH.ready ep.conn /\
      not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)
    with (real client server blank pf b k a i j start st prior cell o cap rem d codec policy src p s ep x pub sk () coins draw
      pr parse hash mac (turns+1) rd builder (Table.expansions ()) table m capacity fallback miss))

module Public = Atlas.KeySchedule.ActiveOfferPublicPeer
module Stop = SSProve.Stopped

let guarded_code client blank pf b k a d codec policy capacity hash turns mac fallback miss =
  Public.guard client d codec (code client blank pf b k a d codec policy capacity hash turns mac fallback miss)

let guarded_point client blank (i:nat) (j:nat{i < j}) (limit:nat) (b:N.limits{limit <= b.actions})
  (pf:U.profile) (k:Res.kernel pf) a codec (x:X.functions{X.realizes x}) pub hash
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) (go:St.output -> Atlas.KeySchedule.Adaptive.code)
  (step:Stop.handler TLS.Core.request TLS.Core.response TLS.Components.state) :
  Lemma (requires (let t = fst path in Public.from_start x () t /\ Reach.tracked client i j limit k pf x pub () t /\
    R.selected_on client blank k.credentials codec path /\
    Entry.issued_score client b k a k.credentials codec x pub hash i j path <=.
    Bind.scored go step (D.indicator Replay.real_bit) (St.projection client blank x TLS.Components.initial () path)))
    (ensures Entry.issued_score client b k a k.credentials codec x pub hash i j path <=.
      Bind.scored (Public.guard client k.credentials codec go) step (D.indicator Replay.real_bit)
        (St.projection client blank x TLS.Components.initial () path)) =
  let d = k.credentials in let t = fst path in
  match St.projection client blank x TLS.Components.initial () path with | Stop.Win -> ()
  | Stop.Normal (stamp,db) ->
    if Entry.issued_path x path && 0.0R <. Mass.score b k a hash i j t then
      Public.preserves client blank i j limit b pf k a hash d codec x pub () path
    else nonnegative (Stop.run (Public.guard client d codec go stamp) step db) Replay.real_bit
