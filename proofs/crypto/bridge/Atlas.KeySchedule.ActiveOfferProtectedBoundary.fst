module Atlas.KeySchedule.ActiveOfferProtectedBoundary

module On = Atlas.KeySchedule.ActivePairOnlineFlight
module Machine = Atlas.KeySchedule.ActivePairFlightMachine
module Check = Atlas.KeySchedule.ActivePairCheckedMachine
module Cut = Atlas.KeySchedule.ActivePairFlightBoundary
module Wait = Atlas.KeySchedule.ActivePairOfferWait
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Trial = Atlas.KeySchedule.ActivePairIdealTrial
module Replay = Atlas.KeySchedule.ActivePairControllerReplay
module Router = Atlas.KeySchedule.ActiveFinishedRouter
module Target = Atlas.KeySchedule.ActiveTargetInteraction
module Game = Atlas.KeySchedule.ActiveTargetReplay
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module N = Atlas.KeySchedule.ActiveHandshake
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module H = Atlas.KeySchedule.ActivePairHelloGame
module KS = Atlas.KeySchedule.NoPSKExecution
module Enc = Atlas.KeySchedule.Encoding
module Ans = Atlas.KeySchedule.ActivePairIdealReads
module E = SSProve.Stopped
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module F = TLS.OutputFunctionality
open FStar.Real

let start client cfg (local:Wait.local) ticks (o:H.receipt) (cut:I.boundary L.local) (kc:Ans.answer) : On.state client =
  let boundary = Cut.server_next (Wait.prior cfg local) (Cut.after_hello ticks o) cut in
  Some (Setup.initial o local),(kc,Machine.Boundary boundary)

let choose client blank b k a network ser clear cfg width (plan:Sel.plan) ticks rd fin
  (tools:Tools.handlers (CS.aead_alg_of_cipher_suite plan.header.suite)) =
  let other = On.tail client blank b k a width plan ticks rd fin in
  let checked = Check.checked client plan.server blank b k a width tools.parser tools.checks tools.opener tools.writer other in
  On.online_choose client plan.server blank b k a network ser clear cfg width checked

let continuation client blank b k a network ser clear cfg width (plan:Sel.plan) ticks rd fin tools
  (local:Wait.local) (out:H.receipt) (nodes:KS.nodes) cut hash turns expand mac =
  Trial.continuation (choose client blank b k a network ser clear cfg width plan ticks rd fin tools out nodes)
    hash turns (start client cfg local plan.ticks out cut) expand mac

let program client blank b k a network ser clear cfg width (plan:Sel.plan) ticks rd fin tools
  (local:Wait.local) (out:H.receipt) (nodes:KS.nodes) cut hash turns expand mac kc ks =
  Replay.replay nodes (continuation client blank b k a network ser clear cfg width plan ticks rd fin tools
    local out nodes cut hash turns expand mac) kc ks

let real client blank b k a network ser clear cfg width (plan:Sel.plan) ticks rd fin tools
  (local:Wait.local) (out:H.receipt) (nodes:KS.nodes) cut hash turns
  (expand:Traffic.expand (CS.aead_alg_of_cipher_suite plan.header.suite)) (mac:Atlas.KeySchedule.ActiveFinished.mac) (kc ks:Ans.answer)
  (key:Atlas.KeySchedule.ActiveFinished.word{key == Enc.decode (fst ks).TLS.Store.value})
  (step:E.handler TLS.Core.request TLS.Core.response TLS.Components.state) db :
  Lemma (requires snd ks /\ (fst ks).TLS.Store.algorithm == Some TLS.Types.SHA256 /\ FStar.List.Tot.length (fst ks).TLS.Store.value == 256)
    (ensures (let dispatch = choose client blank b k a network ser clear cfg width plan ticks rd fin tools out nodes in
      let init = start client cfg local plan.ticks out cut kc in
      D.probability (E.run (program client blank b k a network ser clear cfg width plan ticks rd fin tools
        local out nodes cut hash turns expand mac kc ks) step db) Replay.real_bit ==
      Router.run (Target.run dispatch hash (expand key Traffic.RecordKey) (expand key Traffic.RecordIV) turns init)
        F.step (Replay.recorded nodes kc ks) (mac (expand key Traffic.Finished)) [])) =
  let dispatch = choose client blank b k a network ser clear cfg width plan ticks rd fin tools out nodes in
  let init = start client cfg local plan.ticks out cut kc in
  let go = continuation client blank b k a network ser clear cfg width plan ticks rd fin tools local out nodes cut hash turns expand mac in
  let p = Target.run dispatch hash (expand key Traffic.RecordKey) (expand key Traffic.RecordIV) turns init in
  let tag = mac (expand key Traffic.Finished) in let store = Replay.recorded nodes kc ks in
  Replay.real_leaf nodes go kc ks step db;
  assert (go kc ks == Game.replay p tag []);
  assert (D.probability (E.run (go kc ks) F.step store) Atlas.KeySchedule.ActivePairIdealPrefix.bit ==
    D.probability (E.run (go kc ks) F.step store) Game.event) by (FStar.Tactics.trefl ());
  Game.exact p tag [] store

module R = Atlas.KeySchedule.ActiveOfferRefresh
module V = Atlas.KeySchedule.ActivePairRefreshWait
module St = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Route = Atlas.KeySchedule.ActiveOfferBoundaryRoute
module B = TLS13.Bytes
module CM = TLS13.Impl.ConnectionState.Model
module Hello = Atlas.KeySchedule.ActivePairHello
module DH = Atlas.KeySchedule.DH

let plan_at client blank d f (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (v:V.boundary L.local) : option (R.plan & Sel.plan) =
  match R.select client d f v,v with
  | Some p,V.Guessed w (Some (N.Drive server offered cap)) rem ->
    (match w.at server with | None -> None | Some c ->
      let ep:L.local = c.N.local in let st = ep.L.conn in
      let header:Hello.header = {prior=st.cs_model.model_handshake.hs_transcript;
        session_id=CM.stored_client_hello_session_id st;suite=CM.server_selected_suite st} in
      let cut = Atlas.KeySchedule.ActiveOfferRefreshCommit.redact client server blank (I.DriveAt w server offered cap rem) in
      Some (p,{Sel.server=server;ticks=p.R.ticks;header;build=p.R.build;certificate=Sel.certificate st;
        ready=Atlas.KeySchedule.ActiveClassicalFlight.ready d st;room=p.R.room;weight=policy w.rng 128;cut;
        ingress={physical=ep.physical;ahead=ep.ahead}}))
  | _ -> None

type handlers = p:Sel.plan -> option (Tools.handlers (CS.aead_alg_of_cipher_suite p.header.suite))
let after client blank b k a network ser clear cfg width d f policy ticks rd fin (tools:handlers)
  hash turns (expand:(alg:C.aead_alg -> Traffic.expand alg)) mac (fallback:Route.after) : Route.after =
  fun stamp keys cut ->
    let ((prefix,receipt),_) = stamp in
    match keys,receipt,plan_at client blank d f policy (snd prefix) with
    | Some (kc,ks),Some out,Some (p,plan) ->
      (match out.H.issued,tools plan with | Some (y,raw),Some t ->
        let nodes = KS.make_nodes (DH.encode p.R.peer) y (Enc.from_bytes raw) [] in
        let decoder = rd (CS.aead_alg_of_cipher_suite plan.Sel.header.Hello.suite) in
        program client blank b k a network ser clear cfg width plan ticks decoder fin t (fst prefix) out nodes cut
          hash turns (expand (CS.aead_alg_of_cipher_suite plan.Sel.header.Hello.suite)) mac kc ks
      | _ -> fallback stamp keys cut)
    | _ -> fallback stamp keys cut

module Slots = Atlas.KeySchedule.ActiveOutputSlots
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Sec = Atlas.KeySchedule.ActivePairControllerFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module Q = SSProve.QueryBound

let ideal client blank b k a network ser clear cfg width (plan:Sel.plan) ticks rd fin tools
  (local:Wait.local) (out:H.receipt) (nodes:KS.nodes) cut hash (turns:nat)
  (expand:Traffic.expand (CS.aead_alg_of_cipher_suite plan.header.suite){
    forall key l. expand key l == Traffic.native (CS.aead_alg_of_cipher_suite plan.header.suite) key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) (label tag:FStar.Real.real)
  (store:F.state{Atlas.KeySchedule.ActiveFirstIssuance.absent (Sc.server nodes) store /\
    Atlas.KeySchedule.ActivePairIdealPrefix.vacant (Sc.client nodes) store})
  (slots:Slots.slots{Slots.agrees store slots}) :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag)
    (ensures (let go = continuation client blank b k a network ser clear cfg width plan ticks rd fin tools
        local out nodes cut hash turns expand mac in
      Gen.probability (Sc.ideal (Sc.client nodes) (Sc.server nodes) go) store <=. Sec.cost turns label tag)) =
  let go = continuation client blank b k a network ser clear cfg width plan ticks rd fin tools local out nodes cut hash turns expand mac in
  let dispatch = choose client blank b k a network ser clear cfg width plan ticks rd fin tools out nodes in
  let init = start client cfg local plan.ticks out cut in
  let trial = Trial.continuation dispatch hash turns init expand mac in
  assert (continuation client blank b k a network ser clear cfg width plan ticks rd fin tools local out nodes cut hash turns expand mac ==
    Trial.continuation (choose client blank b k a network ser clear cfg width plan ticks rd fin tools out nodes)
      hash turns (start client cfg local plan.ticks out cut) expand mac) by (FStar.Tactics.trefl ());
  assert (go == trial);
  let game = Sc.identity nodes in
  assert (game.Sc.run trial == Sc.ideal (Sc.client nodes) (Sc.server nodes) go);
  Atlas.KeySchedule.ActivePairSimulatorTrial.security (Sc.client nodes) (Sc.server nodes) game
    (CS.aead_alg_of_cipher_suite plan.header.suite)
    dispatch hash turns #(turns+1) init store slots expand prf mac label tag;
  assert (D.probability (E.run (game.Sc.run trial) F.step store) Atlas.KeySchedule.ActivePairIdealPrefix.bit <=.
    Sec.cost turns label tag);
  assert (Gen.probability (Sc.ideal (Sc.client nodes) (Sc.server nodes) go) store <=. Sec.cost turns label tag)

let after_budget client blank b k a network ser clear cfg width d f policy ticks rd fin tools
  hash turns expand mac (fallback:Route.after) (stamp:St.output) keys cut
  (q:nat{Q.bounded (fallback stamp keys cut) q}) :
  Lemma (Q.bounded (after client blank b k a network ser clear cfg width d f policy ticks rd fin tools
    hash turns expand mac fallback stamp keys cut) q) =
  let ((prefix,receipt),_) = stamp in
  match keys,receipt,plan_at client blank d f policy (snd prefix) with
  | Some (kc,ks),Some out,Some (p,plan) ->
    (match out.H.issued,tools plan with | Some (y,raw),Some t ->
      let n = KS.make_nodes (DH.encode p.R.peer) y (Enc.from_bytes raw) [] in
      let decoder = rd (CS.aead_alg_of_cipher_suite plan.Sel.header.Hello.suite) in
      let go = continuation client blank b k a network ser clear cfg width plan ticks decoder fin t
        (fst prefix) out n cut hash turns (expand (CS.aead_alg_of_cipher_suite plan.Sel.header.Hello.suite)) mac in
      Traffic.no_calls #TLS.Core.request #TLS.Core.response
        (D.map Atlas.KeySchedule.ActivePairIdealPrefix.bit (E.run (go kc ks) F.step (Replay.recorded n kc ks)));
      Q.monotone (Replay.replay n go kc ks) 0 q
    | _ -> ())
  | _ -> ()

module Commit = Atlas.KeySchedule.ActiveOfferRefreshCommit
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Offer = Atlas.KeySchedule.ActiveSharedOffer
module Start = Atlas.KeySchedule.ActivePairOfferStartup
module Init = Atlas.KeySchedule.ActiveEndpointStartup
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module O = SSProve.Oracle
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling

let measured client blank x db (_:unit{not TLS13.KEX.client_offers_hybrid}) step (prefix:Step.code St.output)
  (go:St.output -> Atlas.KeySchedule.Adaptive.code) (paths:D.dist R.path) test (q:nat) =
  let program = O.bind prefix go in Q.bounded program (12+q) /\
    D.expect (E.run program step db) test ==
    D.expect paths (fun path -> Bind.scored go step test (St.projection client blank x db () path))

let measure client blank x db (_:unit{not TLS13.KEX.client_offers_hybrid}) step (prefix:Step.code St.output)
  (go:St.output -> Atlas.KeySchedule.Adaptive.code) (paths:D.dist R.path) test (q:nat)
  (bound:squash (Q.bounded (O.bind prefix go) (12+q)))
  (score:squash (D.expect (E.run (O.bind prefix go) step db) test ==
    D.expect paths (fun path -> Bind.scored go step test (St.projection client blank x db () path)))) :
  Lemma (measured client blank x db () step prefix go paths test q) = ()

let experiment #pub #time #n #count keys bs (f:EP.parameters pub time n) clock
  (tail:N.kernel L.local{X.realizes f.x /\ P.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank b a name (z:Start.cut client (f.profiles name){Init.select z.ep /\ z.st.world.work_left > 0})
  network ser clear width ticks rd fin tools hash turns expand mac (fallback:Route.after) miss pr parse db
  (test:E.result (bool & TLS.Components.state) -> Tot FStar.Real.real)
  (q:nat{(forall o. Q.bounded (miss o) q) /\ (forall o keys cut. Q.bounded (fallback o keys cut) q)}) :
  Lemma (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles name in
    let shadow = Offer.shadow client blank b k a pf z.ticks z.ep.physical (Start.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
    let prefix = St.program client d f.hello f.x f.policy (Offer.program pf.cfg f.p256 f.policy z.st.world.rng shadow) in
    let protected = after client blank b k a network ser clear pf.cfg width d f.hello f.policy ticks rd fin tools hash turns expand mac fallback in
    let go = Route.route client blank b k a d f.hello protected miss in
    let paths = R.joint client blank d f.hello f.policy (Offer.joint b k a z f.x f.p256 f.policy) in
    measured client blank f.x db () (Step.step pr f.x parse) prefix go paths test q) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles name in
  let shadow = Offer.shadow client blank b k a pf z.ticks z.ep.physical (Start.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let prefix = St.program client d f.hello f.x f.policy (Offer.program pf.cfg f.p256 f.policy z.st.world.rng shadow) in
  let protected = after client blank b k a network ser clear pf.cfg width d f.hello f.policy ticks rd fin tools hash turns expand mac fallback in
  let paths = R.joint client blank d f.hello f.policy (Offer.joint b k a z f.x f.p256 f.policy) in
  Commit.prefix keys bs f clock tail () client blank b a name z pr parse db (fun _ -> 0.0R);
  let each o keys cut : Lemma (Q.bounded (protected o keys cut) q) =
    after_budget client blank b k a network ser clear pf.cfg width d f.hello f.policy ticks rd fin tools
      hash turns expand mac fallback o keys cut q in
  FStar.Classical.forall_intro_3 each;
  let bound = Route.bounded_prefix client blank b k a d f.hello protected miss prefix q in
  let score = Route.law client blank b k a d f.hello protected miss prefix pr f.x parse db () paths test in
  measure client blank f.x db () (Step.step pr f.x parse) prefix
    (Route.route client blank b k a d f.hello protected miss) paths test q bound score
