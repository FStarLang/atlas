module Atlas.KeySchedule.TLS13EndToEnd

(* End-to-end security of a classical TLS 1.3 deployment (X25519, P-256
   server certificates, HKDF/HMAC, AEAD records) against an active network
   attacker, for the verified endpoints of this repository.

   Reference: Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss,
   "Key-Schedule Security for the TLS 1.3 Standard", ePrint 2021/467 (BDEFKK).

   Threat model (`Atlas.KeySchedule.ActiveHandshake`):
   - The setup (public parameters and certificate directory, endpoint kernel)
     is fixed by the `deployment`; the attacker sees only the public setup.
   - The attacker is any family `f pub rho` of adversaries, with independent
     coins `rho : t` drawn from any law `coins`. It schedules every session,
     delivers, drops, reorders and forges every network message, and may
     expose points. No restriction is placed on its inputs, and no run is
     conditioned on success.
   - Every client and server session runs `endpoint classical q dep`: the
     verified per-phase endpoint layers of the implementation, with the server
     idling on any state not otherwise handled (`ActiveClassicalWitness.any`).
   - `limits b` bounds sessions, actions, network bytes and work.

   Authentication event (`world.bad`): some client accepts a protected server
   Finished for a fresh intended peer point (one never exposed) without a
   strictly earlier matching `ProducedServerFinished` by a server session.

   App0 secrecy: the real-or-random game on the first application traffic
   keys of a fresh, nominated client session (`N.App0Real` / `N.App0Random`).

   Every premise is listed in `assumptions`. *)

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module Game = SSProve.Game
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module S = Atlas.KeySchedule.ActiveClassicalSampled
module HB = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Top = Atlas.KeySchedule.ActiveAppTopSecrecy
module X = Atlas.KeySchedule.ActiveAppExplicitSecrecy
module CC = Atlas.KeySchedule.ActiveAppClientCoverage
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
module E2E = Atlas.KeySchedule.ActiveEndToEnd
module Build = Atlas.KeySchedule.ClassicalBuild

(* The classical build: clients never offer the hybrid group. *)
val classical : E2E.classical

(* The deployment is a point mass on its public setup and endpoint kernel. *)
val setup_point (#c:pos) (q:Sec.parameters) (dep:E2E.deployment c) :
  Lemma (E2E.setup classical q dep == D.Return (| dep.E2E.pub, E2E.endpoint classical q dep |))

(* Every remaining premise. BDEFKK counterparts in brackets. *)
let assumptions (#c:pos) (q:Sec.parameters) (b:N.limits) (dep:E2E.deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) : prop =
  Build.profile ();
  let x = E2E.provision classical q dep in let s = E2E.settings dep in
  E2E.ready classical q dep;
  (* Turn budget of the endpoint read loop (bookkeeping, no counterpart). *)
  Fuel.reader b.N.actions <= q.Sec.turns /\
  (* [HMAC PRF] HKDF-Expand-Label and the Finished MAC are PRFs. *)
  Label.prf q.Sec.prf 3 q.Sec.label /\ Mac.prf q.Sec.mac (q.Sec.turns + 1) q.Sec.tag /\
  (* Parameter sanity: advantage terms are non-negative (derivable,
     `ActiveUsableParameters.intro`). *)
  0.0R <=. Core.cost q.Sec.turns q.Sec.label q.Sec.tag /\ 0.0R <=. Sec.cost q /\
  (* [ODH/snPRF-ODH, HKDF dual-PRF and extract/expand PRF, hash collision
     resistance] at the handshake's key-schedule reductions (DR/RH/ER). *)
  (forall rho. HB.reductions x classical s q b (f x.S.pub rho).N.act) /\
  (* [same primitives] at the per-index App0 secrecy reductions. *)
  (forall rho j. j < b.N.actions ==> Top.local_primitive classical x s sec b (f x.S.pub rho) j) /\
  (* X25519 group fact (no counterpart: BDEFKK assume a prime-order group). *)
  Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
  (* [PKI/honest certificates] every certificate a client validates has a P-256 key. *)
  (forall (name:B.bytes). CC.p256_pki (x.S.tools.EP.profiles name).Atlas.KeySchedule.ActivePairOfferCoupling.cfg)

(* Theorem 1 (authentication). For every attacker and coins, the probability
   that a client accepts a fresh server Finished with no strictly earlier
   matching server Finished production is at most: the per-credential P-256
   signature forgery cost, the transcript-hash collision probability, the
   pair-guessing loss times the key-schedule cost, and nonce collisions. *)
val authentication (#c:pos) (q:Sec.parameters) (b:N.limits) (dep:E2E.deployment c)
  (sec:Top.secrecy) (#t:Type0) (f:N.public_setup -> t -> N.adversary) (rho:t) :
  Lemma (requires assumptions q b dep sec f)
    (ensures D.probability (N.real b (E2E.endpoint classical q dep) (f dep.E2E.pub rho).N.act) (fun w -> w.N.bad) <=.
      S.cost_with_pair (E2E.provision classical q dep) classical q.Sec.hash b (f dep.E2E.pub rho) (Sec.cost q))

(* Theorem 2 (authentication and App0 key secrecy). In the shared-setup
   experiments, P[Authentication] <= auth and
   |P[App0Real] - P[App0Random]| <= auth + sum_j index_charge j, where each
   index charge is the explicit per-action reduction bound
   `ActiveAppExplicitSecrecy.local_bound` (DR/RH/ER reduction cost, share
   collisions, the authentication bound, and the share-origin ceiling). *)
val security (#c:pos) (q:Sec.parameters) (b:N.limits) (dep:E2E.deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires assumptions q b dep sec f)
    (ensures (let win g = D.probability (N.experiments b (E2E.setup classical q dep) coins f g) (fun z -> z) in
      win N.Authentication <=. E2E.auth_budget classical q b dep coins f /\
      Game.gap_le (win N.App0Real) (win N.App0Random) (E2E.app_budget classical q b dep sec coins f)))

(* Theorem 3 (record channel). The nominated pair's record channel is
   indistinguishable from ideal records (fresh keys, ideal AEAD) up to the App0
   budget, two traffic-key PRF hops, and twice the per-record INT-CTXT and
   privacy advantages of the negotiated AEAD. *)
val records (#c:pos) (q:Sec.parameters) (b:N.limits) (dep:E2E.deployment c)
  (sec:Top.secrecy) (#t:Type0) (coins:N.law t) (o:N.public_setup -> t -> Ch.strategy)
  (alg:C.aead_alg) (xp:T.expand alg{forall s l. xp s l == T.native alg s l}) (h:P.hash{P.realizes h})
  (n:nat) (real_family:R.family alg false) (ideal_family:R.family alg true)
  (prf:real{0.0R <=. prf /\ P.prf h 2 prf})
  (integrity:real{0.0R <=. integrity /\ I.int_ctxt alg (D.Return ()) n integrity})
  (privacy:real{0.0R <=. privacy /\ V.privacy alg (D.Return ()) n privacy}) :
  Lemma (requires assumptions q b dep sec (Ch.strategy_for xp real_family o n))
    (ensures (let adv = Ch.strategy_for xp real_family o n in
      Game.gap_le (On.bit (N.experiments b (E2E.setup classical q dep) coins adv N.App0Real))
        (D.expect (E2E.setup classical q dep) (M.at b coins (Ch.observers ideal_family o n)))
        ((E2E.app_budget classical q b dep sec coins adv +. (prf +. prf)) +. 2.0R *. (of_int n *. integrity +. privacy))))
