module Atlas.KeySchedule.ActiveEndToEnd

// End-to-end security of one fixed classical TLS 1.3 deployment against an
// active network attacker (BDEFKK, ePrint 2021/467, multi-session key
// exchange with server authentication).
//
// A `deployment` is the public data an operator chooses: validation time,
// endpoint fuel, the public setup, the signing-key provisioning and a trusted,
// bounded certificate directory. `provision` builds the verified endpoint
// kernel for it (`ActiveClassicalWitness.any`); no configuration premise is
// left. The attacker is any strategy family `f` over public setup and coins.
// The theorems bound the experiments of `ActiveHandshake`:
//   * `authentication`: a client accepts a fresh protected server Finished
//     without a strictly earlier matching server Finished production;
//   * `security`: the above and real-or-random App0 traffic keys
//     (`N.meets_budget`);
//   * `records`: the nominated record channel under AEAD.
// `assumptions` lists every remaining premise, each a cryptographic or PKI
// assumption with a BDEFKK counterpart, or a parameter-sanity side condition.

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module Game = SSProve.Game
module SZ = FStar.SizeT
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module S = Atlas.KeySchedule.ActiveClassicalSampled
module HB = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module W = Atlas.KeySchedule.ActiveClassicalWitness
module Top = Atlas.KeySchedule.ActiveAppTopSecrecy
module X = Atlas.KeySchedule.ActiveAppExplicitSecrecy
module CC = Atlas.KeySchedule.ActiveAppClientCoverage
module RB = Atlas.KeySchedule.ActiveExplicitRecordBound
module M = Atlas.KeySchedule.ActiveRecordNomination
module R = Atlas.KeySchedule.ActiveRecordTrafficChannel
module Ch = Atlas.KeySchedule.ActiveRecordNominatedChannel
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module On = Atlas.KeySchedule.ActiveFinishedOnline
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Mac = Atlas.KeySchedule.ActiveFinished
module Label = Atlas.KeySchedule.ActiveTrafficPRF
module RL = Atlas.KeySchedule.ActiveAppReadLocal

type classical = u:unit{not TLS13.KEX.client_offers_hybrid}

// The operator's choices. The directory is trusted at `time`, bounded, and
// published as the certificates of the public setup.
noeq type deployment (c:pos) = {
  time:SZ.t;
  fuel:f:SZ.t{SZ.v f > 1};
  pub:N.public_setup;
  keys:U.provisioning c;
  aliases:bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)};
  width:nat -> nat;
  other:o:SZ.t{SZ.v o > 0};
  // The server's protected-record decoder: any decoder realizing the AEAD
  // and traffic-key specification (its type carries that refinement).
  decoder:Atlas.KeySchedule.ActiveServerFinishedIngress.decoder
}

let settings (#c:pos) (dep:deployment c) : HB.settings =
  W.idle_settings dep.time dep.fuel dep.pub dep.width dep.other dep.decoder

let built (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) :
  Ghost (W.witnessed dep.time dep.fuel u q dep.pub dep.keys dep.aliases) (requires True)
    (ensures fun r -> (match r with | Mkdtuple3 _ s _ -> s == settings dep)) =
  W.any_with dep.time dep.fuel u q dep.pub dep.keys dep.aliases dep.width dep.other dep.decoder

let implementation (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) :
  GTot (p:Pub.implementation E.local c{p.Pub.project == E.project}) =
  match built u q dep with | Mkdtuple3 p _ _ -> p

// The verified provision of the deployment: endpoint layers, server tail and
// signing monitor, with every configuration premise discharged.
let provision (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) :
  GTot (x:S.checked (implementation u q dep) dep.time dep.fuel TB.limit (){
    HB.configured x (settings dep) q /\ x.S.pub == dep.pub /\ x.S.keys == dep.keys /\ x.S.aliases == dep.aliases /\
    RL.host_bound <= x.S.tools.EP.names}) =
  match built u q dep with | Mkdtuple3 _ _ x -> x

// The deployed endpoint kernel run by every client and server session.
let endpoint (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) : GTot (N.kernel E.local) =
  S.endpoint (provision u q dep) ()

// The setup law: the deployment is fixed, so the law is a point mass on the
// public setup paired with the endpoint kernel.
let setup (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) : GTot (N.law (N.setup E.local)) =
  S.setup () (D.Return (provision u q dep))

let setup_point (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) :
  Lemma (setup u q dep == D.Return (| dep.pub, endpoint u q dep |)) = ()

let ready (#c:pos) (u:classical) (q:Sec.parameters) (dep:deployment c) :
  Lemma (Top.ready () (provision u q dep) (settings dep)) =
  Top.configured_ready () (provision u q dep) (settings dep) q

// Every premise of the end-to-end theorems, for parameters `q`, limits `b`,
// secrecy reductions `sec` and attacker family `f`.
let assumptions (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) : prop =
  let x = provision u q dep in let s = settings dep in
  ready u q dep;
  // Turn budget: the endpoint read loop of every action fits `q.turns`.
  Fuel.reader b.N.actions <= q.turns /\
  // HMAC as a PRF for derive-secret labels and Finished tags (BDEFKK: HMAC PRF).
  Label.prf q.Sec.prf 3 q.Sec.label /\ Mac.prf q.Sec.mac (q.Sec.turns + 1) q.Sec.tag /\
  // Parameter sanity: the advantage terms are non-negative (derivable from
  // any single `Sec.crypto` instance, see `ActiveUsableParameters.intro`).
  0.0R <=. Core.cost q.Sec.turns q.Sec.label q.Sec.tag /\ 0.0R <=. Sec.cost q /\
  // Key-schedule reductions at the handshake: DH (ODH), HKDF dual-PRF and
  // extract/expand PRF, hash collision resistance (BDEFKK: D-pattern hops).
  (forall rho. HB.reductions x () s q b (f x.S.pub rho).N.act) /\
  // The same primitives at the per-index App0 secrecy reductions.
  (forall rho j. j < b.N.actions ==> Top.local_primitive () x s sec b (f x.S.pub rho) j) /\
  // X25519 group fact: clamped scalars blind small-order components.
  Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
  // PKI: every certificate a client validates carries a P-256 key.
  (forall (name:B.bytes). CC.p256_pki (x.S.tools.EP.profiles name).Atlas.KeySchedule.ActivePairOfferCoupling.cfg)

// Authentication bound for one attacker: signature unforgeability (per
// credential), transcript-hash collisions, a pair-guessing loss times the
// key-schedule cost, and nonce collisions.
let auth_bound (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c) (a:N.adversary) : GTot real =
  S.cost_with_pair (provision u q dep) u q.Sec.hash b a (Sec.cost q)

let auth_budget (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) : GTot real =
  G.expect coins (fun rho -> auth_bound u q b dep (f dep.pub rho))

// The secrecy charge of action index `j`.
let index_charge (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c) (sec:Top.secrecy)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat) : GTot real =
  ready u q dep;
  G.expect coins (fun rho -> X.local_bound () (provision u q dep) (settings dep) sec q b (f dep.pub rho) j)

let app_budget (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c) (sec:Top.secrecy)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) : GTot real =
  auth_budget u q b dep coins f +. Top.sum (index_charge u q b dep sec coins f) b.N.actions

private let rec sum_mono (f g:nat -> GTot real) (n:nat) :
  Lemma (requires forall j. j < n ==> f j <=. g j) (ensures Top.sum f n <=. Top.sum g n) (decreases n) =
  if n > 0 then sum_mono f g (n-1)

private let usable (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires assumptions u q b dep sec f) (ensures Sec.usable q b) = ()

private let premised (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires assumptions u q b dep sec f)
    (ensures D.supported (D.Return (provision u q dep)) (X.premises () (fun _ -> settings dep) sec q b f)) =
  ready u q dep

private let returned (#a:Type0) (x:a) (g:a -> GTot real) : Lemma (G.expect (D.Return x) g == g x) = ()

private let point_charge (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat) :
  Lemma (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f j ==
    G.expect coins (fun rho -> X.bound_at () (fun _ -> settings dep) sec q b f (provision u q dep) rho j)) =
  assert (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f j ==
    G.expect (D.Return (provision u q dep)) (fun (z:S.checked (implementation u q dep) dep.time dep.fuel TB.limit ()) -> G.expect coins (fun rho -> X.bound_at () (fun _ -> settings dep) sec q b f z rho j)))
    by (FStar.Tactics.norm [delta_only [`%X.explicit_charge]]; FStar.Tactics.trefl ());
  returned (provision u q dep) (fun (z:S.checked (implementation u q dep) dep.time dep.fuel TB.limit ()) -> G.expect coins (fun rho -> X.bound_at () (fun _ -> settings dep) sec q b f z rho j))

private let index_unfold (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat) :
  Lemma (ready u q dep; index_charge u q b dep sec coins f j ==
    G.expect coins (fun rho -> X.local_bound () (provision u q dep) (settings dep) sec q b (f dep.pub rho) j)) =
  assert_norm (index_charge u q b dep sec coins f j ==
    (ready u q dep; G.expect coins (fun rho -> X.local_bound () (provision u q dep) (settings dep) sec q b (f dep.pub rho) j)))

private let bound_point (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) (j:nat) (rho:t) :
  Lemma (ready u q dep; X.bound_at () (fun _ -> settings dep) sec q b f (provision u q dep) rho j <=.
    X.local_bound () (provision u q dep) (settings dep) sec q b (f dep.pub rho) j +. 0.0R) =
  ready u q dep

private let index_le (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat) :
  Lemma (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f j <=.
    index_charge u q b dep sec coins f j) =
  ready u q dep;
  FStar.Classical.forall_intro (bound_point u q b dep sec f j);
  D.supported_all coins (fun rho -> X.bound_at () (fun _ -> settings dep) sec q b f (provision u q dep) rho j <=.
    X.local_bound () (provision u q dep) (settings dep) sec q b (f dep.pub rho) j +. 0.0R);
  G.plus coins (fun rho -> X.bound_at () (fun _ -> settings dep) sec q b f (provision u q dep) rho j)
    (fun rho -> X.local_bound () (provision u q dep) (settings dep) sec q b (f dep.pub rho) j) 0.0R;
  point_charge u q b dep sec coins f j;
  index_unfold u q b dep sec coins f j

private let charges (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (Top.sum (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f) b.N.actions <=.
    Top.sum (index_charge u q b dep sec coins f) b.N.actions) =
  FStar.Classical.forall_intro (index_le u q b dep sec coins f);
  sum_mono (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f)
    (index_charge u q b dep sec coins f) b.N.actions

private let auth_le (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (G.expect (D.Return (provision u q dep)) (fun z -> G.expect coins (fun rho ->
      S.cost_with_pair z () q.Sec.hash b (f z.S.pub rho) (Sec.cost q))) <=. auth_budget u q b dep coins f) =
  let x = provision u q dep in
  returned x (fun z -> G.expect coins (fun rho -> S.cost_with_pair z () q.Sec.hash b (f z.S.pub rho) (Sec.cost q)));
  D.supported_all coins (fun rho -> S.cost_with_pair x () q.Sec.hash b (f x.S.pub rho) (Sec.cost q) <=.
    auth_bound u q b dep (f dep.pub rho) +. 0.0R);
  G.plus coins (fun rho -> S.cost_with_pair x () q.Sec.hash b (f x.S.pub rho) (Sec.cost q))
    (fun rho -> auth_bound u q b dep (f dep.pub rho)) 0.0R

private let add_le (a1 a2 s1 s2:real) : Lemma (requires a1 <=. a2 /\ s1 <=. s2) (ensures a1 +. s1 <=. a2 +. s2) = ()

private let budget_mono (#s #tape:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law tape)
  (f:N.public_setup -> tape -> N.adversary) (a1 a2 e1 e2:real) :
  Lemma (requires N.meets_budget b setup coins f a1 e1 /\ a1 <=. a2 /\ e1 <=. e2)
    (ensures N.meets_budget b setup coins f a2 e2) = ()

private let gap_mono (p r a1 a2 k e:real) :
  Lemma (requires Game.gap_le p r ((a1 +. k) +. e) /\ a1 <=. a2) (ensures Game.gap_le p r ((a2 +. k) +. e)) = ()

private let records_le (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (G.expect (D.Return (provision u q dep)) (fun z -> G.expect coins (fun rho ->
      S.cost_with_pair z () q.Sec.hash b (f z.S.pub rho) (Sec.cost q))) +.
    Top.sum (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f) b.N.actions <=.
    app_budget u q b dep sec coins f) =
  charges u q b dep sec coins f;
  auth_le u q b dep coins f;
  add_le (G.expect (D.Return (provision u q dep)) (fun z -> G.expect coins (fun rho ->
      S.cost_with_pair z () q.Sec.hash b (f z.S.pub rho) (Sec.cost q)))) (auth_budget u q b dep coins f)
    (Top.sum (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f) b.N.actions)
    (Top.sum (index_charge u q b dep sec coins f) b.N.actions)

private let authenticated (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) (rho:t) :
  Lemma (requires assumptions u q b dep sec f)
    (ensures N.auth_probability b (endpoint u q dep) (f dep.pub rho).N.act <=.
      S.cost_with_pair (provision u q dep) () q.Sec.hash b (f dep.pub rho) (Sec.cost q)) =
  let x = provision u q dep in
  S.authentic () x q.Sec.hash b (f dep.pub rho);
  HB.fixed () x q (settings dep) b (f dep.pub rho)

// Authentication against any single active attacker.
let authentication (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) (rho:t) :
  Lemma (requires assumptions u q b dep sec f)
    (ensures D.probability (N.real b (endpoint u q dep) (f dep.pub rho).N.act) (fun w -> w.N.bad) <=.
      S.cost_with_pair (provision u q dep) u q.Sec.hash b (f dep.pub rho) (Sec.cost q)) =
  authenticated u q b dep sec f rho;
  assert (u == ());
  assert (N.auth_probability b (endpoint u q dep) (f dep.pub rho).N.act ==
    D.probability (N.real b (endpoint u q dep) (f dep.pub rho).N.act) (fun w -> w.N.bad))
    by (FStar.Tactics.norm [delta_only [`%N.auth_probability]]; FStar.Tactics.trefl ())

// Authentication and App0 key indistinguishability in the shared-setup
// experiments of `ActiveHandshake`.
let security (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires assumptions u q b dep sec f)
    (ensures N.meets_budget b (setup u q dep) coins f (auth_budget u q b dep coins f) (app_budget u q b dep sec coins f)) =
  usable u q b dep sec f; premised u q b dep sec f;
  X.application (implementation u q dep) dep.time dep.fuel () q b (D.Return (provision u q dep)) (fun _ -> settings dep) sec coins f;
  charges u q b dep sec coins f;
  auth_le u q b dep coins f;
  add_le (G.expect (D.Return (provision u q dep)) (fun z -> G.expect coins (fun rho ->
      S.cost_with_pair z () q.Sec.hash b (f z.S.pub rho) (Sec.cost q)))) (auth_budget u q b dep coins f)
    (Top.sum (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins f) b.N.actions)
    (Top.sum (index_charge u q b dep sec coins f) b.N.actions)

// Record security of the nominated channel: the App0 budget, two HKDF PRF
// hops for the traffic keys and IVs, and the AEAD INT-CTXT and privacy
// advantages (BDEFKK stop at keys; this is the composition with AEAD).
let records (#c:pos) (u:classical) (q:Sec.parameters) (b:N.limits) (dep:deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (o:N.public_setup -> t -> Ch.strategy)
  (alg:C.aead_alg) (xp:T.expand alg{forall s l. xp s l == T.native alg s l}) (h:P.hash{P.realizes h})
  (n:nat) (real_family:R.family alg false) (ideal_family:R.family alg true)
  (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (integrity:real{0.0R <=. integrity /\ I.int_ctxt alg (D.Return ()) n integrity})
  (privacy:real{0.0R <=. privacy /\ V.privacy alg (D.Return ()) n privacy}) :
  Lemma (requires assumptions u q b dep sec (Ch.strategy_for xp real_family o n))
    (ensures (let adv = Ch.strategy_for xp real_family o n in
      Game.gap_le (On.bit (N.experiments b (setup u q dep) coins adv N.App0Real))
        (D.expect (setup u q dep) (M.at b coins (Ch.observers ideal_family o n)))
        ((app_budget u q b dep sec coins adv +. (prf +. prf)) +. 2.0R *. (of_int n *. integrity +. privacy)))) =
  records_le u q b dep sec coins (Ch.strategy_for xp real_family o n);
  usable u q b dep sec (Ch.strategy_for xp real_family o n); premised u q b dep sec (Ch.strategy_for xp real_family o n);
  RB.nominated (implementation u q dep) dep.time dep.fuel () q b (D.Return (provision u q dep)) (fun _ -> settings dep) sec coins o
    alg xp h n real_family ideal_family prf integrity privacy;
  gap_mono (On.bit (N.experiments b (setup u q dep) coins (Ch.strategy_for xp real_family o n) N.App0Real))
    (D.expect (setup u q dep) (M.at b coins (Ch.observers ideal_family o n)))
    (G.expect (D.Return (provision u q dep)) (fun z -> G.expect coins (fun rho ->
      S.cost_with_pair z () q.Sec.hash b (Ch.strategy_for xp real_family o n z.S.pub rho) (Sec.cost q))) +.
     Top.sum (X.explicit_charge () (D.Return (provision u q dep)) (fun _ -> settings dep) sec q b coins
       (Ch.strategy_for xp real_family o n)) b.N.actions)
    (app_budget u q b dep sec coins (Ch.strategy_for xp real_family o n))
    ((prf +. prf)) (2.0R *. (of_int n *. integrity +. privacy))
