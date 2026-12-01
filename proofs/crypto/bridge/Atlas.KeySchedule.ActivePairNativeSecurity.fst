module Atlas.KeySchedule.ActivePairNativeSecurity

open FStar.Real
module S = Atlas.KeySchedule.ActivePairStartupFlightScore
module I = Atlas.KeySchedule.ActivePairIssuedComparison
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module R = Atlas.KeySchedule.ActivePairStartupResidual
module Cut = Atlas.KeySchedule.ActivePairCut
module Start = Atlas.KeySchedule.ActivePairStartupCut
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module A = Atlas.KeySchedule.ActivePairOfferResidual
module O = Atlas.KeySchedule.ActiveStartupOrigin
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module Realize = Atlas.KeySchedule.ActiveStartupRealization
module Named = Atlas.KeySchedule.ActivePairNamedStartup
module Names = Atlas.KeySchedule.ActiveSessionNames
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module Signing = Atlas.KeySchedule.ActiveSigningSource
module Pre = Atlas.KeySchedule.ActivePreplay
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT
module L = FStar.List.Tot
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Label = Atlas.KeySchedule.ActiveTrafficPRF
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Model = Atlas.KeySchedule.ActivePairAdaptiveScore
module Prim = Atlas.KeySchedule.Primitives
module Transcript = Atlas.KeySchedule.Transcript
module Bounds = TLS13.Impl.ConnectionState.Bounds
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = Atlas.KeySchedule.ClientHelloSampling
module C = TLS13.Crypto.Spec
module Key = Atlas.KeySchedule.ActivePairKeyGame
module Game = Atlas.KeySchedule.ActivePairControllerGame
module Suites = Atlas.KeySchedule.ActivePairNegotiatedFlight
module Miss = Atlas.KeySchedule.ActivePairAdaptiveSelection
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress

type profile = p:U.profile{p.ser == Ser.client_for p.cfg /\ p.clear == Rd.clear In.capacity}

noeq type parameters = {
  m:m:Model.model{Prim.agrees Bounds.max_transcript_len m.pr /\ X.realizes m.f /\ Transcript.agrees Bounds.max_transcript_len m.parse /\ 24 <= m.limit};
  pub:p:P.p256_public_function{P.realizes_p256 p};
  hash:h:Hash.hash{Hash.realizes h}; mac:f:Mac.mac{Mac.realizes f}; prf:f:Label.hash{Label.realizes f};
  expand:(f:(alg:C.aead_alg -> Tr.expand alg){forall alg s l. f alg s l == Tr.native alg s l});
  turns:pos; label:real; tag:real; pre:DR.stage -> Tot real; entry:real; sodh:real; xtr:real; xpd:real; hash_cost:real;
  endpoint_hash:real; early:real; outputs:real
}

let cost (q:parameters) = Core.cost q.turns q.label q.tag +.
  ((DR.cost q.pre +. RH.chain_cost q.m.limit q.entry q.sodh q.xtr q.xpd q.hash_cost) +. (q.endpoint_hash +. (q.early +. q.outputs)))

let crypto (q:parameters) (prog:Atlas.KeySchedule.Adaptive.code) =
  let dh = DH.completion q.m.f in DR.assumptions q.m.pr q.m.parse dh 0 q.m.limit prog false q.pre /\
  (forall bit. RH.assumptions (RH.context q.m.pr q.m.parse dh 0 q.m.limit prog false bit) q.entry q.sodh q.xtr q.xpd q.hash_cost) /\
  (forall bit. ER.assumptions (RH.context q.m.pr q.m.parse dh 0 q.m.limit prog false bit) q.endpoint_hash q.early q.outputs)

let usable (q:parameters) (b:N.limits) =
  Fuel.reader b.actions <= q.turns /\ Label.prf q.prf 3 q.label /\ Mac.prf q.mac (q.turns+1) q.tag /\
  0.0R <=. Core.cost q.turns q.label q.tag /\ 0.0R <=. cost q

let program (q:parameters) (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile) (z:Z.cut client p) (policy startup:RNG.failure_policy) (capacity:nat) =
  let tab = S.table client blank b k a p z q.pub policy capacity in
  Key.game startup z.st.world.rng q.pub p.cfg (Game.next (Suites.wait tab q.hash q.turns q.expand q.mac)) Miss.miss

// Only properties of an endpoint at its startup instruction, not a scheduler
// freshness condition. In particular earlier refused or quiet actions are legal.
let startup_state (p:profile) (ep:E.local) =
  forall ticks. Replay.ready ticks ep ==> SZ.fits ticks /\ ep.conn == CS.initial p.cfg /\ ep.physical == B.empty /\ ep.ahead == B.empty

module Once = Atlas.KeySchedule.ActiveClientOnce
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module OfferDomain = Atlas.KeySchedule.ActiveClientOfferProjection
module Birth = Atlas.KeySchedule.ActiveSessionStart

let initialized (k:N.kernel E.local) (profiles:B.bytes -> profile) =
  forall name. startup_state (profiles name) (k.init_client name) /\ Once.initial_drive k (k.init_client name)

let ready (k:N.kernel E.local{Domain.admissible k}) (profiles:(B.bytes -> profile){initialized k profiles})
  (w:N.world E.local{Names.tracks k w}) (i:N.sid) (cell:N.cell E.local{w.at i == Some cell /\ cell.live /\ cell.side == N.Client})
  (name:B.bytes{Names.name N.Client i w.public_log == Some name}) :
  Lemma (startup_state (profiles name) cell.local /\ Once.once (k.init_client name) cell.local) =
  let initial = k.init_client name in
  (if Domain.global k then (
    Once.stable k initial;
    assert (Names.slot k w i /\ Names.born k N.Client name (Once.once initial));
    eliminate forall (p:E.local -> prop). Names.born k N.Client name p /\ Names.stable k N.Client p ==> p cell.local with (Once.once initial))
  else (
    let point = match N.lookup name k.credentials with | None -> None | Some cred -> Some cred.N.verification_point in
    let c:N.cell E.local = {side=N.Client;intended=point;local=initial;live=true;pending=B.empty} in
    (match N.lookup name k.credentials with | None | Some _ -> ());
    assert (Birth.from k c name);
    eliminate forall (v:N.cell E.local) nm. Birth.from k v nm ==> OfferDomain.domain v.side v.local with c name;
    Atlas.KeySchedule.ActiveGuardedPairCut.client OfferDomain.domain k w i cell name));
  assert (Once.once initial cell.local)

let initial_law (q:parameters) (k:N.kernel E.local) =
  forall name h input cap (work:pos). let ep = k.init_client name in
    exists (ticks:pos) (v:E.local{Replay.ready ticks v}) (policy:RNG.failure_policy).
      ep == v /\ k.drive N.Client ep h input cap work == E.client_start v policy h q.m.f q.pub (B.length input) cap

let local (q:parameters) (b:N.limits) (k:N.kernel E.local) (v:N.kernel CS.connection_state) (profiles:B.bytes -> profile) =
  Proj.setup E.project k v /\ Server.initializes v /\ Signing.initializes v /\ Atlas.KeySchedule.ActivePairServerDomain.admissible k v /\
  Pre.covers b k /\ (initial_law q k \/ (Domain.global k /\ O.startup_phase k)) /\ Domain.admissible k /\
  initialized k profiles /\ (forall name. U.dispatch (profiles name) k /\ (profiles name).cfg.config_server_name == name)

let assumptions (q:parameters) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (profiles:B.bytes -> profile)
  (policy:RNG.failure_policy) (capacity:nat) (i j:nat) =
  (forall name client start. I.provisioned client blank (profiles name) b k a i j start q.m.f capacity policy) /\
  (forall name client (z:Z.cut client (profiles name)) startup. crypto q (program q client blank b k a (profiles name) z policy startup capacity))

let budget (limit:nat) (cut:Cut.boundary E.local) =
  match cut with | Cut.Done st -> Peer.checked st | Cut.Pending st _ r -> Peer.checked st /\ L.length st.past+1+r == limit

private let shorter (u st:T.state E.local) (fuel limit:nat) :
  Lemma (requires L.length u.past == 1+L.length st.past /\ L.length st.past+fuel == limit /\ fuel > 0)
    (ensures L.length u.past+(fuel-1) == limit) = ()

let rec cuts (b:N.limits) (k:N.kernel E.local{Domain.admissible k})
  (a:N.strategy) (skip fuel limit:nat) (st:T.state E.local{Domain.ready k st /\ L.length st.past+fuel == limit}) :
  Lemma (D.supported (Cut.before b k a skip fuel st) (budget limit)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let branch = Cut.branch b k a skip r st in let ok = budget limit in
    let one ch : Lemma (D.supported (branch ch) ok) =
      if skip > 0 then match ch with | None -> () | Some act ->
        let d = T.step b k st act in let next = Cut.before b k a (skip-1) r in
        Domain.step b k st act;
        let longer (u:T.state E.local) = L.length u.past == 1+L.length st.past in
        D.supported_conj d (Domain.ready k) longer;
        let sub (u:T.state E.local) : Lemma (Domain.ready k u /\ longer u ==> D.supported (next u) ok) =
          if Domain.ready k u /\ longer u then (shorter u st fuel limit; cuts b k a (skip-1) r limit u) in
        FStar.Classical.forall_intro sub; D.supported_mono d (fun u -> Domain.ready k u /\ longer u) (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok in
    Cut.stopped_round b k a skip fuel st; FStar.Classical.forall_intro one;
    D.supported_all (a st.world.public_log) (fun ch -> D.supported (branch ch) ok); D.supported_bind (a st.world.public_log) branch ok)

private let gap (i:nat) (j:nat{i < j}) : n:nat{i+1+n == j} = j-i-1

private let viable (client:N.sid) (i:nat) (j:nat{i < j}) (p:profile) (k:A.kernel p)
  (z:Z.cut client p{Named.valid k z.st /\ L.length z.st.past == i /\ z.st.world.work_left > 0 /\ z.skip == gap i j}) :
  Lemma (R.viable client i j p k z) = ()

let positive (q:parameters) (blank:E.local) (b:N.limits{usable q b}) (k:N.kernel E.local) (v:N.kernel CS.connection_state)
  (a:N.strategy) (profiles:(B.bytes -> profile){local q b k v profiles}) (policy:RNG.failure_policy) (capacity:nat)
  (i j:nat{i < j}) (st:T.state E.local{Named.valid k st /\ Peer.checked st /\ L.length st.past == i /\ st.world.work_left > 0})
  (client o:nat) (c:nat{c <= st.world.output_left}) (r:nat{i+1+r == b.actions})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client}) :
  Lemma (requires assumptions q blank b k a profiles policy capacity i j)
    (ensures Start.charged b k a q.hash i j (Cut.Pending st (Some (N.Drive client o c)) r) <=. cost q) =
  let n = min o (B.length cell.pending) in let input = B.take n cell.pending in let work = min b.per_drive st.world.work_left in
  let d = k.drive N.Client cell.local st.world.rng input c work in
  assert (Names.slot k st.world client); let Some name = Names.name N.Client client st.world.public_log in
  ready k profiles st.world client cell name;
  (if initial_law q k then (
    if Once.started cell.local then D.supported_all d (Replay.frame N.Client cell.local)
    else (
      let initial = k.init_client name in assert (initial == cell.local);
      eliminate exists (t:pos) (v:E.local{Replay.ready t v}) (p:RNG.failure_policy).
        initial == v /\ k.drive N.Client initial st.world.rng input c work ==
          E.client_start v p st.world.rng q.m.f q.pub (B.length input) c
      with (
        let h = Atlas.KeySchedule.ActiveClientStart.representative st.world.rng in
        introduce exists (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (rng:RNG.source)
          (startup:RNG.failure_policy{RNG.per_call rng startup}) (hist:RT.trace).
          cell.local == ep /\ RT.public_history hist == st.world.rng /\
          d == E.client_start ep startup st.world.rng q.m.f q.pub (B.length input) c
        with t v (RNG.ideal_source p) p h and ())))
   else Realize.dispatch k cell.local st.world.rng input c work q.m.f q.pub);
  let at = Start.after b k a r q.hash i j st client o c cell in
  if D.supported d (Replay.frame N.Client cell.local) then (
    let one (x:N.quantum E.local N.Client n c) : Lemma (Replay.frame N.Client cell.local x ==> at x <=. 0.0R) = () in
    FStar.Classical.forall_intro one; D.supported_mono d (Replay.frame N.Client cell.local) (fun x -> at x <=. 0.0R); G.upper d at 0.0R)
  else (
    let p = profiles name in
    eliminate exists (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (rng:RNG.source) (startup:RNG.failure_policy{RNG.per_call rng startup}) (hist:RT.trace).
      cell.local == ep /\ RT.public_history hist == st.world.rng /\ d == E.client_start ep startup st.world.rng q.m.f q.pub (B.length input) c
    with (
      assert (SZ.fits ticks /\ ep.conn == CS.initial p.cfg /\ ep.physical == B.empty /\ ep.ahead == B.empty);
      let z:Z.cut client p = {st;ticks;ep;cell;offered=o;cap=c;skip=gap i j;fuel=r} in
      viable client i j p k z;
      assert (crypto q (program q client blank b k a p z policy startup capacity));
      S.security client blank b p k v a i j z q.pub policy capacity q.hash q.turns q.expand q.prf q.mac q.label q.tag
        q.m rng startup hist q.pre q.entry q.sodh q.xtr q.xpd q.hash_cost q.endpoint_hash q.early q.outputs))

let pair (q:parameters) (blank:E.local) (b:N.limits{usable q b}) (k:N.kernel E.local) (v:N.kernel CS.connection_state)
  (a:N.strategy) (profiles:(B.bytes -> profile){local q b k v profiles}) (policy:RNG.failure_policy) (capacity:nat) (i j:nat{i < j}) :
  Lemma (requires assumptions q blank b k a profiles policy capacity i j)
    (ensures G.probability (T.experiment b k a) (Hit.hit q.hash (i,j)) <=. cost q) =
  let st:T.state E.local = {world=N.initial b;past=[]} in let d = Cut.before b k a i b.actions st in
  Domain.from_history k st; Named.entry b k a i; cuts b k a i b.actions b.actions st;
  let valid z = Named.at_cut k z /\ Cut.ordinal i z in
  D.supported_conj d valid (budget b.actions);
  let charge = Start.charged b k a q.hash i j in
  let one (z:Cut.boundary E.local) : Lemma (valid z /\ budget b.actions z ==> charge z <=. cost q) =
    if valid z /\ budget b.actions z then match z with
    | Cut.Pending u (Some (N.Drive client o c)) r -> (match u.world.at client with | None -> () | Some cell ->
      if cell.live && cell.side = N.Client && c <= u.world.output_left && u.world.work_left > 0 then
        positive q blank b k v a profiles policy capacity i j u client o c r cell)
    | Cut.Pending _ (Some _) _ | Cut.Pending _ None _ | Cut.Done _ -> () in
  FStar.Classical.forall_intro one; D.supported_mono d (fun z -> valid z /\ budget b.actions z) (fun z -> charge z <=. cost q);
  G.upper d charge (cost q); Start.score b k a q.hash i j

module Sig = Atlas.KeySchedule.ActiveSampledSignature
module Auth = Atlas.KeySchedule.ActiveBufferedAuthentication
module Report = Atlas.KeySchedule.ActiveFirstReport
module Guess = Atlas.KeySchedule.ActivePairLoss
module Count = Atlas.KeySchedule.ActiveSchedulerLoss
module Collision = Atlas.KeySchedule.ActiveCollisionGame

noeq type configuration = {
  blank:E.local;
  profiles:B.bytes -> profile;
  policy:RNG.failure_policy;
  capacity:nat
}

let configured (#c:pos) (#p:Sig.implementation E.local c) (#t:Type0) (q:parameters) (b:N.limits)
  (f:N.public_setup -> t -> N.adversary) (cfg:Sig.provisioned p -> configuration) (z:Sig.provisioned p) =
  let x = cfg z in local q b z.kernel z.spec x.profiles /\
  (forall (rho:t) (i j:nat). i < j /\ j < b.actions ==>
    assumptions q x.blank b z.kernel (f z.pub rho).act x.profiles x.policy x.capacity i j)

private let average (#s #t:Type0) (d:D.dist s) (run:s -> D.dist t) (event:t -> GTot bool) (limit:real{0.0R <=. limit}) :
  Lemma (requires D.supported d (fun x -> G.probability (run x) event <=. limit))
    (ensures G.probability (D.bind d run) event <=. limit) =
  G.upper d (fun x -> G.probability (run x) event) limit; G.bind d run (G.indicator event)

private let provision (#c:pos) (#p:Sig.implementation E.local c) (#t:Type0) (q:parameters) (b:N.limits{usable q b})
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (cfg:Sig.provisioned p -> configuration)
  (z:Sig.provisioned p{configured q b f cfg z}) (i:nat) (j:nat{i < j /\ j < b.actions}) :
  Lemma (G.probability (Report.trace_at b coins f (Sig.tls z)) (Hit.hit q.hash (i,j)) <=. cost q) =
  let x = cfg z in
  let one (rho:t) : Lemma (G.probability (T.experiment b z.kernel (f z.pub rho).act) (Hit.hit q.hash (i,j)) <=. cost q) =
    pair q x.blank b z.kernel z.spec (f z.pub rho).act x.profiles x.policy x.capacity i j in
  FStar.Classical.forall_intro one; D.supported_all coins (fun rho -> G.probability (T.experiment b z.kernel (f z.pub rho).act) (Hit.hit q.hash (i,j)) <=. cost q);
  assert (Report.trace_at b coins f (Sig.tls z) == D.bind coins (fun rho -> T.experiment b z.kernel (f z.pub rho).act))
    by (FStar.Tactics.trefl ());
  average coins (fun rho -> T.experiment b z.kernel (f z.pub rho).act) (Hit.hit q.hash (i,j)) (cost q)

private let rec picks (xs:list Guess.position) (ok:Guess.position -> prop) :
  Lemma (requires forall g. L.mem g xs ==> ok g) (ensures D.supported (Guess.pick xs) ok) (decreases xs) =
  match xs with | [] -> () | _::tl -> picks tl ok

private let sampled (#c:pos) (#p:Sig.implementation E.local c) (#t:Type0) (q:parameters) (b:N.limits{usable q b})
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (cfg:Sig.provisioned p -> configuration)
  (d:N.law (Sig.provisioned p){D.supported d (configured q b f cfg)}) (i:nat) (j:nat{i < j /\ j < b.actions}) :
  Lemma (G.probability (D.bind (Sig.setup d) (Report.trace_at b coins f)) (Hit.hit q.hash (i,j)) <=. cost q) =
  let ok (v:N.setup E.local) = G.probability (Report.trace_at b coins f v) (Hit.hit q.hash (i,j)) <=. cost q in
  let leaf (z:Sig.provisioned p) : Lemma (configured q b f cfg z ==> ok (Sig.tls z)) =
    if configured q b f cfg z then provision q b coins f cfg z i j in
  FStar.Classical.forall_intro leaf; D.supported_mono d (configured q b f cfg) (fun z -> ok (Sig.tls z));
  D.supported_map d Sig.tls ok; average (Sig.setup d) (Report.trace_at b coins f) (Hit.hit q.hash (i,j)) (cost q)

private let substitute (bad sigloss collision x y extra:real) (n:nat) :
  Lemma (requires bad <=. sigloss +. collision +. of_int n *. x +. extra /\ x <=. y)
    (ensures bad <=. sigloss +. collision +. of_int n *. y +. extra) = ()

private let guessed (n:nat) (score:Guess.position -> GTot real) (limit:real{0.0R <=. limit}) :
  Lemma (requires forall (i j:nat). i < j /\ j < n ==> score (i,j) <=. limit)
    (ensures G.expect (Guess.pick (Guess.candidates 0 n)) score <=. limit) =
  let xs = Guess.candidates 0 n in
  let one (g:Guess.position) : Lemma (L.mem g xs ==> score g <=. limit) =
    match g with | (i,j) -> Guess.enumeration 0 n i j in
  FStar.Classical.forall_intro one; picks xs (fun g -> score g <=. limit);
  G.upper (Guess.pick xs) score limit

let picked_bound (n:nat) (h:Hash.hash) (d:D.dist (T.state E.local)) (limit:real{0.0R <=. limit}) :
  Lemma (requires forall (i j:nat). i < j /\ j < n ==> G.probability d (Hit.hit h (i,j)) <=. limit)
    (ensures Hit.picked n h d <=. limit) =
  guessed n (fun g -> G.probability d (Hit.hit h g)) limit;
  assert (Hit.picked n h d == G.expect (Guess.pick (Guess.candidates 0 n)) (fun g -> G.probability d (Hit.hit h g)))
    by (FStar.Tactics.trefl ())

let authentication (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0)
  (q:parameters) (b:N.limits{usable q b}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (cfg:Sig.provisioned p -> configuration)
  (d:N.law (Sig.provisioned p){D.supported d Auth.phases /\ D.supported d Auth.native_initial /\ D.supported d (configured q b f cfg)}) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
      D.probability (N.experiments b (Sig.setup d) coins f N.Authentication) Report.yes <=.
      D.expect d (Sig.averaged b coins f) +. D.probability (Collision.game E.project q.hash traces) (Collision.valid q.hash) +.
      of_int (Count.pairs 0 b.actions) *. cost q +. of_int (2 * Count.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
  let one (i j:nat) : Lemma (i < j /\ j < b.actions ==> G.probability (D.bind (Sig.setup d) (Report.trace_at b coins f)) (Hit.hit q.hash (i,j)) <=. cost q) =
    if i < j /\ j < b.actions then sampled q b coins f cfg d i j in
  FStar.Classical.forall_intro_2 one;
  picked_bound b.actions q.hash (D.bind (Sig.setup d) (Report.trace_at b coins f)) (cost q);
  Hit.authentication p b d coins f q.hash;
  let n = Count.pairs 0 b.actions in
  substitute (D.probability (N.experiments b (Sig.setup d) coins f N.Authentication) Report.yes)
    (D.expect d (Sig.averaged b coins f)) (D.probability (Collision.game E.project q.hash traces) (Collision.valid q.hash))
    (Hit.picked b.actions q.hash traces) (cost q) (of_int (2*n) *. SSProve.Word.point_mass 256) n

module Nomination = Atlas.KeySchedule.ActiveAppNomination
module Hop = Atlas.KeySchedule.ActiveKeyAuthenticationHop
module Filter = Atlas.KeySchedule.TerminalFilter

let authentication_cost (#c:pos) (#p:Sig.implementation E.local c) (#t:Type0) (q:parameters) (b:N.limits)
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (d:N.law (Sig.provisioned p)) =
  let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in let n = Count.pairs 0 b.actions in
  D.expect d (Sig.averaged b coins f) +. D.probability (Collision.game E.project q.hash traces) (Collision.valid q.hash) +.
    of_int n *. cost q +. of_int (2*n) *. SSProve.Word.point_mass 256

let application_budget (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0)
  (q:parameters) (b:N.limits{usable q b}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (cfg:Sig.provisioned p -> configuration)
  (d:N.law (Sig.provisioned p){D.supported d Auth.phases /\ D.supported d Auth.native_initial /\ D.supported d (configured q b f cfg)})
  (good:real) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid /\
    (let game = Nomination.experiment b (Sig.setup d) coins f in SSProve.Game.gap_le (Filter.win (game false)) (Filter.win (game true)) good))
    (ensures (let auth = authentication_cost q b coins f d in N.meets_budget b (Sig.setup d) coins f auth (auth +. good))) =
  authentication p q b coins f cfg d;
  let setup = Sig.setup d in
  D.expect_ext (N.experiments b setup coins f N.Authentication) (D.indicator Report.yes) (D.indicator Filter.accepts);
  Nomination.exact b setup coins f; Hop.budget b setup coins f (authentication_cost q b coins f d) good

module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex

let indexed_application_budget (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0)
  (q:parameters) (b:N.limits{usable q b}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (cfg:Sig.provisioned p -> configuration)
  (d:N.law (Sig.provisioned p){D.supported d Auth.phases /\ D.supported d Auth.native_initial /\ D.supported d (configured q b f cfg)})
  (eps:nat -> Tot real) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid /\
      (forall j. j < b.actions ==> SSProve.Game.gap_le (Index.per_index b (Sig.setup d) coins f false j)
        (Index.per_index b (Sig.setup d) coins f true j) (eps j)))
    (ensures (let auth = authentication_cost q b coins f d in
      N.meets_budget b (Sig.setup d) coins f auth (auth +. Index.sum eps b.actions))) =
  Index.budget b (Sig.setup d) coins f eps;
  application_budget p q b coins f cfg d (Index.sum eps b.actions)
