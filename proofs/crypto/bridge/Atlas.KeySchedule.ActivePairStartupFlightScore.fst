module Atlas.KeySchedule.ActivePairStartupFlightScore

open FStar.Real
module Compare = Atlas.KeySchedule.ActivePairIssuedComparison
module Suites = Atlas.KeySchedule.ActivePairNegotiatedFlight
module Game = Atlas.KeySchedule.ActivePairControllerGame
module Key = Atlas.KeySchedule.ActivePairKeyGame
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Miss = Atlas.KeySchedule.ActivePairAdaptiveSelection
module F = Atlas.KeySchedule.ActiveFocusedDH
module Ex = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Rep = Atlas.KeySchedule.ActivePairControllerReplay
module P = Atlas.KeySchedule.ClientHelloSampling
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module S = SSProve.Stopped

let score (#s:Type0) (hash:Hash.hash) (turns:nat) (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac)
  (pr:TLS.Crypto.primitives) (f:X.functions) (parse:TLS.Check.transcript) (sk:C.x25519_private) (arg:option (Suites.packed s)) =
  match arg with | None -> 0.0R | Some v -> Compare.flight_score v.flight hash turns (expand v.alg) mac pr f parse sk

// Only the public share selects a flight; the real execution retains the
// private exponent sampled by Generate in its Core state.
let selected (#s:Type0) (w:Start.receipt -> D.dist (option (Suites.packed s))) (hash:Hash.hash) (turns:nat)
  (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac) (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript) (p:P.p256_public_function) (cfg:CS.connection_config)
  (random sk aux:B.bytes_of_len 32) :
  Lemma (let u = DH.encode (f.public sk) in let o = Start.issued p cfg (Some random) (Some u) (Some aux) in
    let next = Game.next (Suites.wait w hash turns expand mac) in
    D.expect (S.run (Key.started p cfg next Miss.miss (Some random) (Some u) (Some aux))
      (F.step pr f parse) (Ex.written f sk TLS.Components.initial)) (D.indicator Rep.real_bit) ==
      D.expect (w o) (score hash turns expand mac pr f parse sk)) =
  let u = DH.encode (f.public sk) in let o = Start.issued p cfg (Some random) (Some u) (Some aux) in
  DH.roundtrip (f.public sk);
  let wait = Suites.wait w hash turns expand mac in
  Game.chosen wait o u;
  let next = Game.next wait in let step = F.step pr f parse in let st = Ex.written f sk TLS.Components.initial in
  let test = D.indicator Rep.real_bit in let pick = Key.pick #0 u Miss.miss in
  S.run_sample_bind (next o) pick step st test;
  let run (v:option (Key.limited 0)) = D.expect (S.run (pick v) step st) test in
  let go (v:option Game.flight) = run (Game.wrap u v) in
  D.expect_map_as (wait o) (Game.wrap u) run go;
  let wrap = Suites.wrap #s hash turns expand mac in
  let value = score #s hash turns expand mac pr f parse sk in
  let one (v:option (Suites.packed s)) : Lemma (go (wrap v) == value v) =
    match v with | None -> () | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.expect_map_as (w o) wrap go value;
  assert (Key.started p cfg next Miss.miss (Some random) (Some u) (Some aux) ==
    SSProve.Oracle.bind (SSProve.Oracle.sample (next o)) pick);
  D.expect_ext (next o) (fun x -> D.expect (S.run (pick x) step st) test) run;
  assert (next o == D.map (Game.wrap u) (wait o));
  assert (Suites.wait w hash turns expand mac o == D.map (Suites.wrap #s hash turns expand mac) (w o)) by (FStar.Tactics.trefl ());
  D.bind_ext (w o) (fun x -> D.Return (Suites.wrap #s hash turns expand mac x)) (fun x -> D.Return (wrap x));
  assert (D.expect (next o) run == D.expect (wait o) go);
  assert (D.expect (wait o) go == D.expect (w o) value)

module Init = Atlas.KeySchedule.ActiveClientStart
module Startup = Atlas.KeySchedule.ActiveFocusedStartup
module Sample = Atlas.KeySchedule.ClientStartupSampling
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace

let sampled (#s:Type0) (w:Start.receipt -> D.dist (option (Suites.packed s))) (hash:Hash.hash) (turns:nat)
  (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac) (pr:TLS.Crypto.primitives) (f:X.functions)
  (parse:TLS.Check.transcript) (p:P.p256_public_function) (cfg:CS.connection_config)
  (out:Sample.outcome{not TLS13.KEX.client_offers_hybrid}) =
  let r,x,aux = Init.unpack out in
  match r,x,aux with | Some _,Some sk,Some _ ->
    D.expect (w (Start.issued p cfg r (Startup.pk f x) aux)) (score hash turns expand mac pr f parse sk)
  | _,_,_ -> 0.0R

let averaged (#s:Type0) (w:Start.receipt -> D.dist (option (Suites.packed s))) (hash:Hash.hash) (turns:nat)
  (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac) (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript) (p:P.p256_public_function) (cfg:CS.connection_config{not TLS13.KEX.client_offers_hybrid})
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (history:RT.trace) :
  Lemma (let h = RT.public_history history in let next = Game.next (Suites.wait w hash turns expand mac) in
    D.expect (Init.sample policy h) (sampled w hash turns expand mac pr f parse p cfg) ==
      D.expect (S.run (Key.game policy h p cfg next Miss.miss) (F.step pr f parse) TLS.Components.initial) (D.indicator Rep.real_bit)) =
  let next = Game.next (Suites.wait w hash turns expand mac) in let k = Key.started p cfg next Miss.miss in
  let test = D.indicator Rep.real_bit in let value = sampled w hash turns expand mac pr f parse p cfg in
  let one (r x aux:Startup.draw) : Lemma (value (Sample.observed (Sample.classical_samples r x aux)) ==
    D.expect (S.run (k r (Startup.pk f x) aux) (F.step pr f parse) (Startup.state f TLS.Components.initial x)) test) =
    let out = Sample.observed (Sample.classical_samples r x aux) in
    assert (Init.unpack out == (r,x,aux));
    match r,x,aux with | Some random,Some sk,Some extra -> selected w hash turns expand mac pr f parse p cfg random sk extra
    | _,_,_ -> (match x with | Some _ | None -> ()) in
  FStar.Classical.forall_intro_3 one;
  Startup.exact pr f parse TLS.Components.initial rng policy history k test value;
  Init.sampling rng policy history;
  eliminate forall obs. D.expect (Sample.run rng history) obs == D.expect (Init.sample policy (RT.public_history history)) obs with value

module Flight = Atlas.KeySchedule.ActivePairOnlineFlight
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module Wait = Atlas.KeySchedule.ActivePairOnlineWait
module Offer = Atlas.KeySchedule.ActivePairOfferWait
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Fin = Atlas.KeySchedule.Finished
module Decoder = Atlas.KeySchedule.RecordRead
module SZ = FStar.SizeT
module L = FStar.List.Tot
module Ghost = Atlas.KeySchedule.ActiveGhostScore
module V = Atlas.KeySchedule.ActivePairRefreshWait
module T = Atlas.KeySchedule.ActiveChronology
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor

let table (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (p:U.profile)
  (z:Cut.cut client p) (pub:P.p256_public_function) (policy:RNG.failure_policy) (capacity:nat) =
  Flight.flights client blank b k a p.cfg pub (SZ.v p.network) z.ticks policy p.width z.st.world z.cell z.offered z.cap z.skip z.fuel
    (SZ.v p.other) capacity

let coupled (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile{U.dispatch p k /\ p.ser == Ser.client_for p.cfg /\ p.clear == Rd.clear In.capacity})
  (z:Cut.cut client p{z.ep.physical == B.empty /\ z.ep.ahead == B.empty}) (pub:P.p256_public_function{P.realizes_p256 pub})
  (policy:RNG.failure_policy) (capacity:nat) (hash:Hash.hash) (turns:nat) (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac)
  (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript) (random sk aux:B.bytes_of_len 32) :
  Lemma (let o = Start.issued pub p.cfg (Some random) (Some (DH.encode (f.public sk))) (Some aux) in
    let n = Cut.available z in let q = E.retain z.ep (Init.issue f pub z.ep.conn z.ticks n z.cap (Some random) (Some sk) (Some aux)) in
    let after = T.driven k z.st client z.cell n z.cap (min b.per_drive z.st.world.work_left) (N.Drive client z.offered z.cap) q in
    let x:Offer.local = {progress=Offer.Prefix (Cursor.start o z.ticks);physical=B.empty;ahead=B.empty} in
    let obs = Compare.observation client blank b p k a f sk pr parse hash mac turns expand capacity policy in
    U.score client blank b k a p obs x z.skip z.fuel after ==
      D.expect (table client blank b k a p z pub policy capacity o) (score hash turns expand mac pr f parse sk)) =
  let key = f.public sk in let o = Start.issued pub p.cfg (Some random) (Some (DH.encode key)) (Some aux) in
  let obs = Compare.observation client blank b p k a f sk pr parse hash mac turns expand capacity policy in
  let build = Flight.build client blank b k a p.cfg (SZ.v p.network) p.width (SZ.v p.other) capacity policy in
  let finish = Wait.provision p.cfg build in let test = score #(Flight.state client) hash turns expand mac pr f parse sk in
  let selected = Wait.observe client blank Select.fresh key finish test in
  let d = Offer.wait client blank b k a p.cfg p.ser (SZ.v p.network) z.ticks p.width p.clear B.empty B.empty
    z.st.world z.cell z.offered z.cap z.skip z.fuel o in
  let one (arg:Offer.local & V.boundary E.local) : Lemma (obs arg == selected arg) =
    let x,cut = arg in match Select.select client blank (Some key) Select.fresh cut with | None -> () | Some plan ->
    let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
    match Tools.selected client k plan p.cfg capacity b.actions policy with | None -> () | Some tools ->
    match Flight.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width x plan (SZ.v p.other)
      (Tail.record_decoder alg) (Tail.finished_builder ()) tools with | None -> () | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun arg -> obs arg == selected arg); Ghost.agrees d obs selected;
  U.issued client blank b k a p obs z.st z.ticks z.ep z.cell z.offered z.cap z.skip z.fuel f pub (Some random) (Some sk) (Some aux);
  Wait.select_score client blank b k a p.cfg pub (SZ.v p.network) z.ticks Select.fresh p.width z.st.world z.cell z.offered z.cap
    z.skip z.fuel finish test random key aux;
  D.supported_all d (fun x -> selected x == selected x); Ghost.agrees d selected selected;
  let tab = table client blank b k a p z pub policy capacity in
  assert (tab o == Wait.select client blank b k a p.cfg pub (SZ.v p.network) z.ticks Select.fresh p.width z.st.world z.cell z.offered z.cap
    z.skip z.fuel finish o);
  D.supported_all (tab o) (fun x -> test x == test x); Ghost.agrees (tab o) test test

module Residual = Atlas.KeySchedule.ActivePairOfferResidual
module StartupCut = Atlas.KeySchedule.ActivePairStartupCut
module Origin = Atlas.KeySchedule.ActivePairStartupResidual
module Reach = Atlas.KeySchedule.ActivePairOfferReach
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module Pre = Atlas.KeySchedule.ActivePreplay
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module Signing = Atlas.KeySchedule.ActiveSigningSource
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Names = Atlas.KeySchedule.ActiveSessionNames
module Pos = Atlas.KeySchedule.ActivePairPositions
module Raw = Atlas.KeySchedule.ActiveCut
module Prim = Atlas.KeySchedule.Primitives
module Bound = TLS13.Impl.ConnectionState.Bounds
module Transcript = Atlas.KeySchedule.Transcript
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module ServerDomain = Atlas.KeySchedule.ActivePairServerDomain
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module CutName = Atlas.KeySchedule.ActivePairCutName

let leaf (client:N.sid) (blank:E.local) (b:N.limits) (p:U.profile{p.ser == Ser.client_for p.cfg /\ p.clear == Rd.clear In.capacity})
  (k:Residual.kernel p{Pre.covers b k}) (v:N.kernel CS.connection_state{Proj.setup E.project k v /\ Server.initializes v /\ Signing.initializes v /\
    ServerDomain.admissible k v}) (a:N.strategy) (i j:nat{i < j})
  (z:Cut.cut client p{Origin.viable client i j p k z /\ CutName.named client p.cfg.config_server_name z.st.world /\
    z.ep.physical == B.empty /\ z.ep.ahead == B.empty /\ i+1+z.fuel <= b.actions})
  (pub:P.p256_public_function{P.realizes_p256 pub}) (policy:RNG.failure_policy) (capacity:nat) (hash:Hash.hash{Hash.realizes hash})
  (turns:pos{Fuel.reader b.actions <= turns}) (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg s l. expand alg s l == Tr.native alg s l})
  (mac:Mac.mac{Mac.realizes mac}) (pr:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len pr}) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript{Transcript.agrees Bound.max_transcript_len parse}) (out:Sample.outcome) :
  Lemma (requires (let n = Cut.available z in let q = E.retain z.ep (Init.emit f pub z.ep.conn z.ticks n z.cap out) in
    let u = T.driven k z.st client z.cell n z.cap (min b.per_drive z.st.world.work_left) (N.Drive client z.offered z.cap) q in
    T.invariant k u /\ Names.tracks k u.world /\ Peer.checked u /\
    (forall start. Compare.provisioned client blank p b k a i j start f capacity policy)))
    (ensures (let n = Cut.available z in let q = E.retain z.ep (Init.emit f pub z.ep.conn z.ticks n z.cap out) in
      StartupCut.after b k a z.fuel hash i j z.st client z.offered z.cap z.cell q <=.
      sampled (table client blank b k a p z pub policy capacity) hash turns expand mac pr f parse pub p.cfg out)) =
  let n = Cut.available z in let work = min b.per_drive z.st.world.work_left in
  let r,x,aux = Init.unpack out in let q = E.retain z.ep (Init.emit f pub z.ep.conn z.ticks n z.cap out) in
  let u = T.driven k z.st client z.cell n z.cap work (N.Drive client z.offered z.cap) q in
  Start.agrees z.ticks z.ep f pub n z.cap r x aux;
  match r,x,aux with | Some random,Some sk,Some extra ->
    let start = Init.start f pub p.cfg random sk extra in
    let o = Start.project q in
    let prior:Offer.local = {progress=Offer.Prefix (Cursor.start o z.ticks);physical=B.empty;ahead=B.empty} in
    Steps.started p.cfg z.ticks z.ep f pub r x aux (SZ.v p.network) n z.cap;
    let t = Raw.Ran client z.cell (B.take n z.cell.pending) z.cap work q in
    Proj.logs E.project z.st.past;
    assert (Proj.trace E.project u.past == Proj.tick E.project t::Proj.trace E.project z.st.past);
    assert (Pos.at i (Proj.trace E.project u.past) == Some (Proj.tick E.project t));
    assert (q.local'.conn.cs_model.model_handshake.hs_start == Some start);
    assert (Pos.start client i (Proj.trace E.project u.past) == Some start);
    assert (Reach.born client i u /\ U.tracked client p prior u);
    assert (Residual.reachable client i j k p prior z.skip u);
    CutName.recorded_drive client p.cfg.config_server_name k z.st client z.cell n z.offered z.cap work q;
    Domain.from_history k u;
    Compare.offers client blank p b k v a i j start prior z.skip z.fuel u f sk pr parse hash mac turns expand capacity policy;
    coupled client blank b k a p z pub policy capacity hash turns expand mac pr f parse random sk extra
  | _,_,_ -> assert (None? q.local'.conn.cs_model.model_handshake.hs_start)

module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Pair = Atlas.KeySchedule.ActivePairCut
module Clock = Atlas.KeySchedule.ActiveClientClock

private let rec pull (#s #t:Type0) (d:D.dist s) (f:s -> t) (pred:t -> prop) :
  Lemma (requires D.supported (D.map f d) pred) (ensures D.supported d (fun x -> pred (f x))) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> pull l f pred; pull r f pred | _ -> ()

private let rec mapped (#s #t:Type0) (d:D.dist s) (f:s -> t) (obs:t -> GTot real) (test:s -> GTot real) :
  Lemma (requires forall x. obs (f x) == test x) (ensures Ghost.expect (D.map f d) obs == Ghost.expect d test) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> mapped l f obs test; mapped r f obs test | _ -> ()

private let transport (#s #t:Type0) (d:D.dist s) (f:s -> t) (out:D.dist t{out == D.map f d}) (obs:t -> GTot real) (test:s -> GTot real) :
  Lemma (requires forall x. obs (f x) == test x) (ensures Ghost.expect out obs == Ghost.expect d test) =
  mapped d f obs test

let startup (client:N.sid) (blank:E.local) (b:N.limits) (p:U.profile{p.ser == Ser.client_for p.cfg /\ p.clear == Rd.clear In.capacity})
  (k:Residual.kernel p{Pre.covers b k}) (v:N.kernel CS.connection_state{Proj.setup E.project k v /\ Server.initializes v /\ Signing.initializes v /\
    ServerDomain.admissible k v}) (a:N.strategy) (i j:nat{i < j})
  (z:Cut.cut client p{Origin.viable client i j p k z /\ Peer.checked z.st /\ CutName.named client p.cfg.config_server_name z.st.world /\
    z.ep.physical == B.empty /\ z.ep.ahead == B.empty /\ i+1+z.fuel <= b.actions})
  (pub:P.p256_public_function{P.realizes_p256 pub}) (policy:RNG.failure_policy) (capacity:nat) (hash:Hash.hash{Hash.realizes hash})
  (turns:pos{Fuel.reader b.actions <= turns}) (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg s l. expand alg s l == Tr.native alg s l})
  (mac:Mac.mac{Mac.realizes mac}) (pr:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len pr}) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript{Transcript.agrees Bound.max_transcript_len parse}) (rng:RNG.source)
  (startup_policy:RNG.failure_policy{RNG.per_call rng startup_policy}) (hist:RT.trace{RT.public_history hist == z.st.world.rng}) :
  Lemma (requires (let n = Cut.available z in k.drive N.Client z.ep z.st.world.rng (B.take n z.cell.pending) z.cap (min b.per_drive z.st.world.work_left) ==
    E.client_start z.ep startup_policy z.st.world.rng f pub n z.cap) /\
    (forall start. Compare.provisioned client blank p b k a i j start f capacity policy))
    (ensures (let tab = table client blank b k a p z pub policy capacity in let next = Game.next (Suites.wait tab hash turns expand mac) in
      StartupCut.charged b k a hash i j (Pair.Pending z.st (Some (N.Drive client z.offered z.cap)) z.fuel) <=.
      D.expect (S.run (Key.game startup_policy z.st.world.rng pub p.cfg next Miss.miss) (F.step pr f parse) TLS.Components.initial) (D.indicator Rep.real_bit))) =
  let n = Cut.available z in let w = z.st.world in let work = min b.per_drive w.work_left in let act = N.Drive client z.offered z.cap in
  let d = Init.sample startup_policy w.rng in let emit = Init.emit f pub z.ep.conn z.ticks n z.cap in
  let pack = E.retain z.ep #n #z.cap in let run = Init.run startup_policy w.rng f pub z.ep.conn z.ticks n z.cap in
  let law = E.client_start z.ep startup_policy w.rng f pub n z.cap in
  let state (q:N.quantum E.local N.Client n z.cap) = T.driven k z.st client z.cell n z.cap work act q in
  let valid (u:T.state E.local) = T.invariant k u /\ Names.tracks k u.world /\ Peer.checked u in
  let step = T.step b k z.st act in T.driven_step b k z.st client z.offered z.cap z.cell;
  assert (step == D.bind law (T.drive_result k z.st client z.cell n z.cap work act));
  D.bind_ext law (T.drive_result k z.st client z.cell n z.cap work act) (fun q -> D.Return (state q));
  assert (step == D.map state law);
  Names.step b k w act; pull step (fun u -> u.T.world) (Names.tracks k);
  D.supported_mono step (fun u -> T.invariant k z.st ==> T.invariant k u) (T.invariant k);
  Domain.from_history k z.st; Domain.step b k z.st act;
  D.supported_mono step (Domain.ready k) Peer.checked;
  D.supported_conj step (fun u -> Names.tracks k u.T.world) Peer.checked;
  D.supported_conj step (T.invariant k) (fun u -> Names.tracks k u.T.world /\ Peer.checked u);
  D.supported_mono step (fun u -> T.invariant k u /\ (Names.tracks k u.T.world /\ Peer.checked u)) valid;
  pull law state valid;
  let E.Client (Clock.Tick ticks) = z.ep.pc in assert (ticks == z.ticks);
  assert (run == D.map (Init.emit f pub z.ep.conn z.ticks n z.cap) d);
  assert (law == D.map (E.retain z.ep #n #z.cap) run);
  D.bind_ext d (fun s -> D.Return (Init.emit f pub z.ep.conn z.ticks n z.cap s)) (fun s -> D.Return (emit s));
  D.bind_ext run (fun v -> D.Return (E.retain z.ep #n #z.cap v)) (fun v -> D.Return (pack v));
  pull run pack (fun q -> valid (state q)); pull d emit (fun v -> valid (state (pack v)));
  let at = StartupCut.after b k a z.fuel hash i j z.st client z.offered z.cap z.cell in
  let obs (out:Sample.outcome) = at (pack (emit out)) in
  let tab = table client blank b k a p z pub policy capacity in
  let value = sampled tab hash turns expand mac pr f parse pub p.cfg in
  let one out : Lemma (valid (state (pack (emit out))) ==> obs out <=. value out +. 0.0R) =
    if valid (state (pack (emit out))) then leaf client blank b p k v a i j z pub policy capacity hash turns expand mac pr f parse out in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun out -> valid (state (pack (emit out)))) (fun out -> obs out <=. value out +. 0.0R);
  Ghost.plus d obs value 0.0R;
  let middle v = at (pack v) in transport run pack law at middle; transport d emit run middle obs;
  assert (Ghost.expect law at == Ghost.expect d obs);
  assert (StartupCut.charged b k a hash i j (Pair.Pending z.st (Some act) z.fuel) == Ghost.expect law at);
  D.supported_all d (fun out -> value out == value out); Ghost.agrees d value value;
  averaged tab hash turns expand mac pr f parse pub p.cfg rng startup_policy hist

module Core = TLS.Core
module Check = TLS.Check
module Model = Atlas.KeySchedule.ActivePairAdaptiveScore
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module Label = Atlas.KeySchedule.ActiveTrafficPRF
module Finished = Atlas.KeySchedule.ActivePairControllerFinished

private let observe (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:Check.transcript) (prog:F.code bool) :
  Lemma (D.expect (S.run prog (F.step pr f parse) TLS.Components.initial) (D.indicator Rep.real_bit) ==
    D.probability (Check.observe pr parse (DH.completion f) Core.real_policy false 0 prog false) (fun b -> b)) =
  let dh = DH.completion f in let linked = SSProve.Oracle.link prog (Check.implementation parse dh false 0) in
  let handler = TLS.Components.step pr Core.real_policy in let law = S.run linked handler TLS.Components.initial in
  S.observe_return linked handler TLS.Components.initial false;
  D.expect_map_as law (S.resolve false) (D.indicator (fun b -> b)) (D.indicator Rep.real_bit);
  Atlas.KeySchedule.Plan.interpret_checked pr parse dh TLS.Components.initial prog (D.indicator Rep.real_bit)

let security (client:N.sid) (blank:E.local) (b:N.limits) (p:U.profile{p.ser == Ser.client_for p.cfg /\ p.clear == Rd.clear In.capacity})
  (k:Residual.kernel p{Pre.covers b k}) (v:N.kernel CS.connection_state{Proj.setup E.project k v /\ Server.initializes v /\ Signing.initializes v /\
    ServerDomain.admissible k v}) (a:N.strategy) (i j:nat{i < j})
  (z:Cut.cut client p{Origin.viable client i j p k z /\ Peer.checked z.st /\ CutName.named client p.cfg.config_server_name z.st.world /\
    z.ep.physical == B.empty /\ z.ep.ahead == B.empty /\ i+1+z.fuel <= b.actions})
  (pub:P.p256_public_function{P.realizes_p256 pub}) (policy:RNG.failure_policy) (capacity:nat) (hash:Hash.hash{Hash.realizes hash})
  (turns:pos{Fuel.reader b.actions <= turns}) (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg s l. expand alg s l == Tr.native alg s l})
  (prf:Label.hash{Label.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) (label tag:real)
  (m:Model.model{Prim.agrees Bound.max_transcript_len m.pr /\ X.realizes m.f /\ Transcript.agrees Bound.max_transcript_len m.parse /\ 24 <= m.limit})
  (rng:RNG.source) (startup_policy:RNG.failure_policy{RNG.per_call rng startup_policy}) (hist:RT.trace{RT.public_history hist == z.st.world.rng})
  (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash_cost endpoint_hash early outputs:real) :
  Lemma (requires (let n = Cut.available z in k.drive N.Client z.ep z.st.world.rng (B.take n z.cell.pending) z.cap (min b.per_drive z.st.world.work_left) ==
    E.client_start z.ep startup_policy z.st.world.rng m.f pub n z.cap) /\
    (forall start. Compare.provisioned client blank p b k a i j start m.f capacity policy) /\
    Label.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Finished.cost turns label tag /\
    (let tab = table client blank b k a p z pub policy capacity in let next = Game.next (Suites.wait tab hash turns expand mac) in
     let prog = Key.game startup_policy z.st.world.rng pub p.cfg next Miss.miss in let dh = DH.completion m.f in
     DR.assumptions m.pr m.parse dh 0 m.limit prog false pre /\
     (forall bit. RH.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) entry sodh xtr xpd hash_cost) /\
     (forall bit. ER.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) endpoint_hash early outputs)))
    (ensures StartupCut.charged b k a hash i j (Pair.Pending z.st (Some (N.Drive client z.offered z.cap)) z.fuel) <=.
      Finished.cost turns label tag +. ((DR.cost pre +. RH.chain_cost m.limit entry sodh xtr xpd hash_cost) +. (endpoint_hash +. (early +. outputs)))) =
  let tab = table client blank b k a p z pub policy capacity in
  startup client blank b p k v a i j z pub policy capacity hash turns expand mac m.pr m.f m.parse rng startup_policy hist;
  observe m.pr m.f m.parse (Key.game startup_policy z.st.world.rng pub p.cfg (Game.next (Suites.wait tab hash turns expand mac)) Miss.miss);
  Suites.security tab hash turns #(turns+1) expand prf mac label tag m startup_policy z.st.world.rng pub p.cfg pre
    entry sodh xtr xpd hash_cost endpoint_hash early outputs
