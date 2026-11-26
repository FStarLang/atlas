module Atlas.KeySchedule.ActiveOfferIssuedEntry

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module R = Atlas.KeySchedule.ActiveOfferRefresh
module H = Atlas.KeySchedule.ActivePairHelloGame
module Hello = Atlas.KeySchedule.ActivePairHello
module F = Atlas.KeySchedule.ActiveClassicalFlight
module Ref = Atlas.KeySchedule.ActiveServerRefreshRefusal
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Src = Atlas.KeySchedule.ActiveAuthBranches
module X = Atlas.KeySchedule.X25519
module B = TLS13.Bytes
module J = Atlas.KeySchedule.ActivePairOfferJournal
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module V = Atlas.KeySchedule.ActivePairRefreshWait
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Target = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module I = Atlas.KeySchedule.ActivePairInterleaving
module Entry = Atlas.KeySchedule.ActivePairJointEntry
module Wait = Atlas.KeySchedule.ActivePairOfferWait
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Cut = Atlas.KeySchedule.ActivePairFlightBoundary
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module DH = Atlas.KeySchedule.DH
module Clock = Atlas.KeySchedule.ActiveServerClock

private let ready (d:N.directory) (st:CS.connection_state{SH.ready st})
  (cred:N.credential{Ref.registered d cred.identity /\
    (match st.cs_model.model_config.config_server with | Some cfg -> cfg.server_credential_identity == cred.identity | None -> False)}) :
  Lemma (F.ready d st) =
  if Ref.declined d st then Ref.not_ready d st

let plan client (server:N.sid{client <> server}) blank d f policy (st:T.state E.local{st.world.work_left > 0})
  (src:Src.source) (ticks:pos) (ep:Mix.endpoint src ticks{not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    SH.ready ep.conn /\ Ref.registered d src.cred.identity})
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live /\ c.local == ep})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (rem:nat) (x:X.functions{X.realizes x})
  (sk:C.x25519_private{Hello.classical ep.conn sk}) :
  Lemma (let z = U.leaf client blank (J.Guess st (Some (N.Drive server o cap)) rem) in
    match Target.plan_at client blank d f policy z with | None -> False | Some (p,s) ->
      R.select client d f z == Some p /\ p.peer == x.public sk /\ p.ticks == ticks /\ s.ticks == ticks /\
      p.cap == cap /\ p.room == SH.send_room ep.conn /\ p.build == R.builder f ep.conn /\
      s.server == server /\ s.ready /\ s.room == p.room /\ s.header == Hello.header_of ep.conn /\
      s.certificate == Sel.certificate ep.conn /\ s.ingress.physical == ep.physical /\ s.ingress.ahead == ep.ahead /\
      s.cut == I.DriveAt (Atlas.KeySchedule.ActivePairRefreshEntry.shadow client server blank st.world) server o cap rem) =
  ready d ep.conn src.cred;
  let ch = Some (N.Drive server o cap) in let z = U.leaf client blank (J.Guess st ch rem) in
  let w = Mask.table client client blank (Mon.erase st.world) in
  assert (w.at server == Some c /\ ep.pc == E.Server (Clock.Tick ticks) /\ F.selected d ep);
  assert (z == V.Guessed w ch rem);
  let Some hello = ep.conn.cs_model.model_handshake.hs_client_hello in
  assert (Some? (R.select client d f z));
  let Some p = R.select client d f z in R.selected_flight client d f w server o cap rem p;
  let Some (_,s) = Target.plan_at client blank d f policy z in
  assert (p.peer == x.public sk);
  let old = Sel.select client blank (Some (x.public sk)) Sel.fresh z in
  Atlas.KeySchedule.ActivePairRefreshSelect.selected client server blank Sel.fresh src ticks ep w c o cap rem sk x None;
  Atlas.KeySchedule.ActivePairRefreshEntry.selected client server blank st.world o cap rem (Some (x.public sk)) Sel.fresh;
  match old with | Some v -> assert (v.cut == s.cut) | None -> ()

module Joint = Atlas.KeySchedule.ActivePairJointState
module Handle = Atlas.KeySchedule.ActiveFinishedInstall
module Enc = Atlas.KeySchedule.Encoding
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Key = Atlas.KeySchedule.ActivePairServerInstall

let receipt (p:R.plan) (x:X.functions) (draw:B.bytes_of_len 128) =
  H.finish p.build (H.probe x p.peer) p.room p.cap p.ticks (FStar.Seq.slice draw 0 32) (DH.encode (x.public (H.exponent draw)))

let issued client (server:N.sid{client <> server}) (profile:U.profile) (b:N.limits) (k:N.kernel E.local)
  (st:T.state E.local) (prior:Wait.local{U.tracked client profile prior st})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (src:Src.source) (ticks:pos)
  (ep:Mix.endpoint src ticks{ep == c.local /\ SH.ready ep.conn /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (f:F.functions) (x:X.functions{X.realizes x}) (sk:C.x25519_private{Hello.classical ep.conn sk})
  (p:R.plan{p.peer == x.public sk /\ p.ticks == ticks /\ p.cap == cap /\ p.room == SH.send_room ep.conn /\ p.build == R.builder f ep.conn})
  (draw:B.bytes_of_len 128{Some? (receipt p x draw).issued /\ not (Setup.Closed? (Setup.initial (receipt p x draw) prior))}) :
  Ghost Joint.issued (requires True) (ensures fun g ->
    let out = receipt p x draw in let y,raw = Some?.v out.issued in let u = DH.encode (x.public sk) in let tr = Enc.from_bytes raw in
    let n = min o (B.length c.pending) in let q = Mix.issue src ticks ep n cap (Some draw) in
    let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server o cap) q in
    out == H.native src ticks ep n cap (Some draw) /\ g.client == client /\ g.server == server /\ g.src == src /\ g.profile == profile /\
    g.ingress.physical == ep.physical /\ g.ingress.ahead == ep.ahead /\
    g.raw == raw /\ g.handle == Handle.address u y tr /\ g.alg == CS.aead_alg_of_cipher_suite (Hello.header_of ep.conn).suite /\
    Some? (x.shared sk (x.public (H.exponent draw))) /\
    (let kc,ks = HK.answers (Nodes.make_nodes u y tr tr) (Mat.atlas (Some?.v (x.shared sk (x.public (H.exponent draw)))) raw raw) in
      g.kc == Key.decode kc /\ g.ks == Key.decode ks) /\
    Joint.joint g (Some (Setup.initial out prior)) (Wait.prior profile.cfg prior) (Cut.after_hello ticks out) post) =
  let n = min o (B.length c.pending) in let out = receipt p x draw in
  H.honest_probe x sk (Some draw);
  H.agrees src ticks ep n cap x sk (R.builder f ep.conn) (Some draw);
  assert (H.probe x p.peer);
  Entry.issue client server profile b k st prior c o cap src ticks ep x sk draw out

module Residual = Atlas.KeySchedule.ActivePairOfferResidual
module Material = Atlas.KeySchedule.ActivePairRefreshMaterial
module Names = Atlas.KeySchedule.ActiveSessionNames
module Cfg = Atlas.KeySchedule.ActiveNamedConfiguration
module Domain = Atlas.KeySchedule.ActivePairServerDomain
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Pos = Atlas.KeySchedule.ActivePairPositions
module Pre = Atlas.KeySchedule.ActivePreplay
module Pair = Atlas.KeySchedule.ActivePairCut
module Range = Atlas.KeySchedule.ActivePairRefresh
module RT = TLS13.Crypto.RandomTrace
module RNG = Atlas.KeySchedule.RandomTrace
module Draw = Atlas.KeySchedule.ActiveRefreshProgram
open FStar.Real

private let rec registered (d:N.directory) name (cred:N.credential{N.lookup name d == Some cred}) :
  Lemma (Ref.registered d cred.identity) (decreases d) =
  match d with | [] -> false_elim () | (n,c)::tl ->
    if n <> name && c.identity <> cred.identity then registered tl name cred

let entry_at client server blank (k:N.kernel E.local) codec policy (st:T.state E.local) o cap rem (x:X.functions) (sk:C.x25519_private) =
  let visible = U.leaf client blank (J.Guess st (Some (N.Drive server o cap)) rem) in
  match st.world.at server,Target.plan_at client blank k.N.credentials codec policy visible,Names.name N.Server server st.world.public_log with
  | Some c,Some (p,s),Some name -> (match N.lookup name k.credentials with | None -> False | Some cred ->
    let c:N.cell E.local = c in let p:R.plan = p in let s:Sel.plan = s in
    let src = Material.credential_source cred c.local.conn.cs_model.model_config in
    c.live /\ c.side == N.Server /\ p.peer == x.public sk /\ s.server == server /\ s.ticks == p.ticks /\
    p.room == SH.send_room c.local.conn /\ p.cap == cap /\ p.build == R.builder codec c.local.conn /\
    s.header == Hello.header_of c.local.conn /\ s.ingress.physical == c.local.physical /\ s.ingress.ahead == c.local.ahead /\
    s.certificate == Sel.certificate c.local.conn /\ Cfg.identity c.local.conn.cs_model.model_config cred /\
    s.cut == I.DriveAt (Atlas.KeySchedule.ActivePairRefreshEntry.shadow client server blank st.world) server o cap rem /\
    (exists (ep:Mix.endpoint src p.ticks). ep == c.local /\ Hello.classical ep.conn sk /\ SH.ready ep.conn /\
      not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)))
  | _ -> False

let positive client (i:nat) (j:nat{i < j}) (b:N.limits) profile
  (k:Residual.kernel profile{Pre.covers b k /\ Cfg.directory k})
  (spec:N.kernel CS.connection_state{Trace.setup E.project k spec /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes spec /\
    Atlas.KeySchedule.ActiveSigningSource.initializes spec /\ Domain.admissible k spec})
  a hash blank codec policy (prior:Wait.local) (limit:nat{limit <= b.actions}) (st:T.state E.local) server o cap rem
  (x:X.functions{X.realizes x}) (sk:C.x25519_private) :
  Lemma (requires (let ch = Some (N.Drive server o cap) in
    Residual.good client i j limit k profile prior (J.Guess st ch rem) /\
    Pos.ticket i (Trace.trace E.project st.past) == Some (x.public sk) /\
    0.0R <. Pair.charged b k a hash i j (Pair.Pending st ch rem)))
    (ensures entry_at client server blank k codec policy st o cap rem x sk) =
  let ch = Some (N.Drive server o cap) in let visible = U.leaf client blank (J.Guess st ch rem) in
  Material.at_guess client i j b profile k spec a hash prior limit st server o cap rem blank x sk 0 policy;
  let Some c = st.world.at server in let Some old = Sel.select client blank (Some (x.public sk)) Sel.fresh visible in
  assert (Names.slot k st.world server);
  let Some name = Names.name N.Server server st.world.public_log in let Some cred = N.lookup name k.credentials in
  Domain.at_server k spec st.world server;
  Domain.server k spec st.world server c name cred; registered k.credentials name cred;
  Material.bound_source b k a hash i j server o cap rem st c old sk cred;
  let src = Material.credential_source cred c.local.conn.cs_model.model_config in let n = min o (B.length c.pending) in
  eliminate exists (ep:Mix.endpoint (Material.credential_source cred c.local.conn.cs_model.model_config) old.ticks)
    (run:Draw.draw -> Tot (N.quantum E.local N.Server (min o (B.length c.pending)) cap))
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
    ep == c.local /\ Hello.classical ep.conn sk /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    (forall d. run d == Mix.issue (Material.credential_source cred c.local.conn.cs_model.model_config) old.ticks ep (min o (B.length c.pending)) cap d) /\
    RT.public_history hist == st.world.rng /\
    Pair.charged b k a hash i j (Pair.Pending st (Some (N.Drive server o cap)) rem) ==
      Range.draw_score run rng hist (Range.after b k a rem hash i j server o cap st c)
  with (
    plan client server blank k.credentials codec policy st src old.ticks ep c o cap rem x sk;
    let Some (p,s) = Target.plan_at client blank k.credentials codec policy visible in
    introduce exists (e:Mix.endpoint src p.ticks). e == c.local /\ Hello.classical e.conn sk /\ SH.ready e.conn /\
      not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight e.conn) with ep and ();
    assert (entry_at client server blank k codec policy st o cap rem x sk) by
      (FStar.Tactics.norm [delta_only [`%entry_at]; iota; zeta]; FStar.Tactics.smt ()))

module Reach = Atlas.KeySchedule.ActiveOfferReachability
module A = Atlas.KeySchedule.ActiveSharedOffer
module Init = Atlas.KeySchedule.ActiveClientStart
module P = Atlas.KeySchedule.ClientHelloSampling
module D = SSProve.Distribution
module Start = Atlas.KeySchedule.ActivePairStartupResidual
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module S = Atlas.KeySchedule.ClientStartupSampling
module Native = Atlas.KeySchedule.ActiveSharedWait

let available client i j b k a hash blank codec policy x (_:unit{not TLS13.KEX.client_offers_hybrid}) (t:A.path) =
  let v,(prior,z) = t in
  0.0R <. Residual.stop b k a hash i j prior z ==>
    (match Init.unpack v,z with | (Some _,Some sk,Some _),J.Guess st (Some (N.Drive server o cap)) rem ->
      entry_at client server blank k codec policy st o cap rem x sk /\
      (forall (out:H.receipt). Some? out.issued ==> Setup.initial out prior == Setup.Offer prior)
    | _ -> False)

let supported client (i:nat) (j:nat{i < j}) (b:N.limits) profile
  (k:Residual.kernel profile{Pre.covers b k /\ Cfg.directory k})
  (spec:N.kernel CS.connection_state{Trace.setup E.project k spec /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes spec /\
    Atlas.KeySchedule.ActiveSigningSource.initializes spec /\ Domain.admissible k spec})
  a hash blank codec policy (z:Z.cut client profile{Start.viable client i j profile k z /\ i+1+z.fuel <= b.actions})
  (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) :
  Lemma (requires D.map #S.outcome #(T.state E.local) (Native.after b k z x p) (Init.sample policy z.st.world.rng) ==
    T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures D.supported (A.joint b k a z x p policy) (available client i j b k a hash blank codec policy x ())) =
  let limit = i+1+z.fuel in let reach = Reach.tracked client i j limit k profile x p () in
  let ok = available client i j b k a hash blank codec policy x () in
  Reach.paths client i j b profile k a z x p policy;
  let one (t:A.path{reach t}) : Lemma (ok t) =
    Reach.charged_at client i j limit b profile k a hash blank k.credentials codec x p () t;
    let v,(prior,cut) = t in
    if 0.0R <. Residual.stop b k a hash i j prior cut then (
      let Some _,Some sk,Some _ = Init.unpack v in let J.Guess st (Some (N.Drive server o cap)) rem = cut in
      positive client i j b profile k spec a hash blank codec policy prior limit st server o cap rem x sk) in
  FStar.Classical.forall_intro one; D.supported_mono (A.joint b k a z x p policy) reach ok

module Replay = Atlas.KeySchedule.ActiveOfferRefreshNative
module G = Atlas.KeySchedule.ActiveGhostScore
module Hit = Atlas.KeySchedule.ActivePairAuthentication

// Compare the actual scheduled continuation, including an unsuccessful draw.
// Only absence of issuance, not a failing network status, excludes this pair.
let draw_score client server (i j:nat{i < j}) b k a hash d codec
  (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (st:T.state E.local{FStar.List.Tot.length st.past == j}) (c:Range.cell st server)
  o (cap:nat{cap <= st.world.output_left}) rem (prior:Wait.local) (start:S.outcome)
  (src:Src.source) (ticks:pos) (ep:Mix.endpoint src ticks{ep == c.local /\ F.selected d ep /\ SH.ready ep.conn /\
    not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (sk:C.x25519_private{Hello.classical ep.conn sk})
  (p:R.plan{p.peer == x.public sk /\ p.ticks == ticks /\ p.cap == cap /\ p.room == SH.send_room ep.conn /\ p.build == R.builder codec ep.conn})
  (draw:Draw.draw) :
  Lemma (let path:R.path = (start,(prior,J.Guess st (Some (N.Drive server o cap)) rem)),R.Attempt p draw in
    let value = G.probability (Replay.resumed client b k a d codec x pub path) (Hit.hit hash (i,j)) in
    let q = Mix.issue src ticks ep (min o (B.length c.pending)) cap draw in
    value == Range.after b k a rem hash i j server o cap st c q /\
    (match draw with | None -> value == 0.0R | Some v -> None? (receipt p x v).issued ==> value == 0.0R)) =
  let n = min o (B.length c.pending) in let q = Mix.issue src ticks ep n cap draw in
  Atlas.KeySchedule.ActiveClassicalPreplay.equal_draw d codec x pub src ticks ep n cap draw;
  let act = N.Drive server o cap in let z = J.Guess st (Some act) rem in
  let path:R.path = (start,(prior,z)),R.Attempt p draw in
  let post = T.driven k st server c n cap (min b.N.per_drive st.world.work_left) act q in
  assert (Replay.successor b k d codec x pub server o cap st c draw == post);
  assert (Replay.replay client b k a d codec x pub z (R.Attempt p draw) == T.run b k a rem post);
  assert (Replay.resumed client b k a d codec x pub path == T.run b k a rem post);
  assert (Range.after b k a rem hash i j server o cap st c q == G.probability (T.run b k a rem post) (Hit.hit hash (i,j)));
  H.honest_probe x sk draw;
  H.agrees src ticks ep n cap x sk p.build draw;
  (match draw with | None -> () | Some v ->
    X.accepts x (B.zeros 32) sk;
    assert (H.probe x p.peer);
    assert (H.native src ticks ep n cap draw == receipt p x v));
  if None? (H.native src ticks ep n cap draw).issued then Range.unissued b k a rem hash i j server o cap st c q

module Mass = Atlas.KeySchedule.ActiveOfferChargedMass

let issued_path (x:X.functions) (path:R.path) = match snd path with
  | R.Attempt p (Some draw) -> Some? (receipt p x draw).issued
  | _ -> false

let only_issued client blank (i:nat) (j:nat{i < j}) limit b (k:N.kernel E.local) a hash codec policy
  (profile:U.profile) (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) :
  Lemma (requires available client i j b k a hash blank codec policy x () (fst path) /\
    Residual.good client i j limit k profile (fst (snd (fst path))) (snd (snd (fst path))) /\
    R.selected_on client blank k.credentials codec path)
    (ensures (not (issued_path x path) ==>
      Mass.live_after client b k a k.credentials codec x pub hash i j path == 0.0R)) =
  let t,sampled = path in let start,(prior,cut) = t in
  if 0.0R <. Mass.score b k a hash i j t && not (issued_path x path) then (
    let Some _,Some sk,Some _ = Init.unpack start in
    let J.Guess st (Some (N.Drive server o cap)) rem = cut in
    let visible = U.leaf client blank cut in
    let Some (p,s) = Target.plan_at client blank k.credentials codec policy visible in
    assert (R.select client k.credentials codec visible == Some p);
    let R.Attempt selected draw = sampled in
    assert (selected == p);
    R.visible_plan client blank k.credentials codec cut;
    R.selected_cell client k.credentials codec st.world server o cap rem p;
    let Some c = st.world.at server in let Some name = Names.name N.Server server st.world.public_log in
    let Some cred = N.lookup name k.credentials in let src = Material.credential_source cred c.local.conn.cs_model.model_config in
    eliminate exists (ep:Mix.endpoint src p.ticks). ep == c.local /\ Hello.classical ep.conn sk /\ SH.ready ep.conn /\
      not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)
    with (draw_score client server i j b k a hash k.credentials codec x pub st c o cap rem prior start src p.ticks ep sk p draw;
      match draw with | None -> () | Some v -> ()))

let issued_score client b k a d codec x pub hash i j (path:R.path) =
  if issued_path x path then Mass.live_after client b k a d codec x pub hash i j path else 0.0R

let exact client (i:nat) (j:nat{i < j}) (b:N.limits) profile
  (k:Residual.kernel profile{Pre.covers b k /\ Cfg.directory k})
  (spec:N.kernel CS.connection_state{Trace.setup E.project k spec /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes spec /\
    Atlas.KeySchedule.ActiveSigningSource.initializes spec /\ Domain.admissible k spec})
  a hash blank codec policy (z:Z.cut client profile{Start.viable client i j profile k z /\ i+1+z.fuel <= b.actions})
  (x:X.functions{X.realizes x}) (pub:P.p256_public_function{P.realizes_p256 pub}) :
  Lemma (requires D.map #S.outcome #(T.state E.local) (Native.after b k z x pub) (Init.sample policy z.st.world.rng) ==
    T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures (let prior = A.joint b k a z x pub policy in let law = R.joint client blank k.credentials codec policy prior in
      G.expect law (Mass.live_after client b k a k.credentials codec x pub hash i j) ==
      G.expect law (issued_score client b k a k.credentials codec x pub hash i j))) =
  let limit = i+1+z.fuel in let prior = A.joint b k a z x pub policy in
  let visit = R.branch client blank k.credentials codec policy in let law = R.joint client blank k.credentials codec policy prior in
  let reach = Reach.tracked client i j limit k profile x pub () in
  let avail = available client i j b k a hash blank codec policy x () in
  let ok (v:R.path) = reach (fst v) /\ avail (fst v) in
  Reach.paths client i j b profile k a z x pub policy;
  supported client i j b profile k spec a hash blank codec policy z x pub;
  D.supported_conj prior reach avail;
  let each (t:A.path{reach t /\ avail t}) : Lemma (D.supported (visit t) ok) =
    let draws = R.draws (R.select client k.credentials codec (snd (A.report client blank (snd t)))) policy in
    D.supported_all draws (fun d -> ok (R.tagged t d)); D.supported_map #R.sampled #R.path draws (R.tagged t) ok in
  FStar.Classical.forall_intro each;
  D.supported_mono prior (fun t -> reach t /\ avail t) (fun t -> D.supported (visit t) ok);
  D.supported_bind prior visit ok;
  let sel = R.selected_on client blank k.credentials codec in
  R.selection client blank k.credentials codec policy prior; D.supported_conj law ok sel;
  let left = Mass.live_after client b k a k.credentials codec x pub hash i j in
  let right = issued_score client b k a k.credentials codec x pub hash i j in
  let same (v:R.path{ok v /\ sel v}) : Lemma (left v == right v) =
    only_issued client blank i j limit b k a hash codec policy profile x pub () v in
  FStar.Classical.forall_intro same;
  D.supported_mono law (fun v -> ok v /\ sel v) (fun v -> left v == right v); Mass.equal law left right

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Client = Atlas.KeySchedule.ActivePairClientDomain

let classical #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (i:nat) (j:nat{i < j}) (b:N.limits) a hash nm
  (z:Z.cut client (f.profiles nm){Startup.select z.ep /\ z.st.world.work_left > 0 /\ i+1+z.fuel <= b.actions})
  (spec:N.kernel CS.connection_state) pr parse db :
  Lemma (requires (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in
    U.dispatch (f.profiles nm) k /\ Client.admissible k /\ X.realizes f.x /\ P.realizes_p256 f.p256 /\
    FStar.List.Tot.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st /\ Names.tracks k z.st.world /\
    Pre.covers b k /\ Cfg.directory k /\ Trace.setup E.project k spec /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes spec /\
    Atlas.KeySchedule.ActiveSigningSource.initializes spec /\ Domain.admissible k spec))
    (ensures (let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in
      G.probability (T.follow b k z.st (T.run b k a z.fuel) (Some (N.Drive client z.offered z.cap))) (Hit.hit hash (i,j)) ==
      G.expect (R.joint client blank d f.hello f.policy (A.joint b k a z f.x f.p256 f.policy))
        (issued_score client b k a d f.hello f.x f.p256 hash i j))) =
  let k = EP.kernel keys bs f clock tail () in
  Mass.startup_law keys bs f clock tail () client b nm z pr parse db;
  Mass.exact client i j b (f.profiles nm) (EP.kernel keys bs f clock tail ()) a hash z f.x f.p256 f.policy;
  Mass.positive keys bs f clock tail () client blank b a hash i j (A.joint b k a z f.x f.p256 f.policy);
  exact client i j b (f.profiles nm) (EP.kernel keys bs f clock tail ()) spec a hash blank f.hello f.policy z f.x f.p256
