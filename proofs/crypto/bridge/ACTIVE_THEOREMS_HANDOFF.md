# Active TLS 1.3 theorems: implementation handoff

**`keyschedule_crypto_proof` | full `verify-classical` green (native BDEFKK reveals closed).**

Current status, newest first:
- **Server totality discharged by stutter steps; configuration premise
  closed for every directory.** The server clause of
  `ActiveSigningSource.contract` demanded exactly one valid
  `HandshakeTrace` step per drive, which is stronger than what the verified
  server driver promises (`HandshakeTrace.Output.execution` allows 0..budget
  steps; the ghost `empty` case is a run of no step), and stronger than
  refinement needs: refinement is one-directional (every implementation move
  is permitted by the spec), so the contract must not force progress.
  `Src.acts` is now `stepped \/ ActiveSessionFlight.idle_quantum`: an idle
  drive leaves the connection unchanged with no signing attempts and no
  milestones (so it produces no signature, Finished or key). Every consumer
  of the contract takes the idle branch (`ActiveSessionFlight.aligned`/
  `locate`/`assemble`, `ActiveFinishedCut.native`/`exact`,
  `ActiveServerProvisioning.steps`/`derive`, `ActiveFinishedProducer.find`,
  `ActiveProducerRoute.prior`, `ActiveAppShareCount.bounded`,
  `ActiveClassicalPreplay`, `ActivePreplay.other`, `ActiveAddressBook`,
  `ActiveServerApartDrive.one`, `ActiveHelloReceipt.aligned`/`position`);
  producers still prove the `stepped` disjunct. This weakens a premise of
  every theorem (safety only: liveness was never claimed), so it
  strengthens them. `ActiveClassicalWitness.any` (exported as
  `ClassicalSecurity.configured`) now builds the configured provision for
  **every** trusted, bounded directory with the idle fallback: no `serves`
  premise remains. Obligation (b) below is closed.
- **`Sec.usable` reduced to the turn budget and the HMAC PRF premises.**
  [`ActiveUsableParameters.intro`](Atlas.KeySchedule.ActiveUsableParameters.fst)
  derives its two non-negativity conjuncts: all advantage bounds are
  two-sided gaps (`SSProve.Game.gap_le`), so `Label.prf`/`Mac.prf` force
  `0 <= Core.cost`, and the DR/RH/ER premises of any one reduction program
  (`Sec.crypto`) force the rest of `Sec.cost` non-negative.
- **`X25519CurveGuard.scalar_blind` kept as a mathematical premise.**
  Proving it needs the Montgomery ladder on the quadratic twist and the
  twist order 4*p'; HACL*'s Montgomery/Edwards correspondence covers only
  curve points. It is a checkable fact about Curve25519, not a hardness
  assumption, and is implied by BDEFKK's prime-order group abstraction.
- **Zero-work premise defect fixed.** The server clause of
  `ActiveSigningSource.contract` (and so `ActiveClassicalWitness.serves`)
  quantified over every drive, including `work = 0`. At a signing gate every
  valid server step yields a signing `Attempt`, but a zero-work drive has
  room for none, so the premise could fail for a reason the game never
  exercises. The game drives only with `work = min per_drive work_left > 0`.
  The clause now reads `fuel > 0 ==> ...`. Its consumers on past ticks
  (`derive_steps`) take `ActiveSigningSource.positive ts`, which every valid
  trace satisfies (`valid_positive`, preserved by projection), and the
  eliminators (`ActiveServerApartDrive.sourced`/`drive`, the `silence` field
  of `ActiveAppApartWalk.apart`) take `pos` work. This weakens a premise of
  every theorem, so it strengthens them. `ActiveClassicalWitness.positive`
  wraps any fallback to idle at work 0, and `witness_positive` (exported as
  `ClassicalSecurity.configured_positive`) needs only `serves_positive`:
  `serves` restricted to positive-work drives.
- **Configuration premises are satisfiable (non-vacuity witness).**
  [`ActiveClassicalWitness`](Atlas.KeySchedule.ActiveClassicalWitness.fst)
  builds, through `HB.provision`, a `S.checked` provision with
  `HB.configured x s q`, `x.pub == pub`, `x.keys == keys`, `x.aliases == bs`
  for any trusted, bounded directory and any `Sec.parameters q`. Every
  `EP.parameters` field is the verified concrete instance (`tools`), the
  reduction helper is `Pub.native_helpers` at `Sig.verifier_limit`, and the
  client residue stalls (every client stage is handled by the concrete
  layers above it). All client-side and setup premises of `HB.provision`
  (`Client.matches`, `fits_kernel`, the offer and source `implements`,
  `raw_law`, `P.setup`, `Sig.verifiers`, the `p.run` equation) are proved.
  `witness` (exported as `ClassicalSecurity.configured_with`) leaves one
  premise, `serves`: a server fallback for states the concrete server layers
  do not handle, which must step the real `HandshakeTrace` for installed
  sources, fit the transcript bound and satisfy the report law. No generic
  no-op server step exists (`Source.acts` requires a valid server step from
  every running state), so `serves` is exactly server-driver totality, i.e.
  obligation (b) below. `empty` (exported as `ClassicalSecurity.configurable`)
  discharges it for an empty directory, where the source contract is vacuous:
  the configured premises, the concrete parameters and the client stack are
  jointly consistent unconditionally. A point mass at the witness meets the
  `D.supported d (configured ...)` premise of `authentication`,
  `explicit_secrecy` and `explicit_nominated_records`; `HB.reductions`,
  `Sec.usable` and the primitive premises remain cryptographic assumptions.
- **Native BDEFKK key-reveal parity is end to end (658ff311..43fb4856).**
  The native App0 distinguisher is now
  `N.tester = history -> sid -> reveals -> option app_keys -> law bool`:
  besides the nominee's pair it receives `N.revealed w i`, the application
  secrets of every other fresh in-profile client session that is not the
  nominee's own session (`same_session`: same transcript and shares up to
  swap). `ActiveAppNominationJoint` records a reveal ticket (address pair)
  for each such first acceptance, at most `cap = actions`;
  `ActiveAppPrefixTest`, `ShareOrigin` and `ShareRounds.guarded` carry the
  cap (every capture is tracked under the action bound, so the excluded
  event is still exactly the share alarm), and `ActiveAppCoreTest` GETs the
  ticketed handles after the nominee's pair (`SealedReveal.secrecy` on the
  ideal side). `ClassicalSecurity.explicit_secrecy` is unchanged in shape;
  the reduction's query limit grows from `2*(actions*calls)` to
  `2*(actions*calls + 2 + 2*actions)` for the reveal GETs. The record
  observers (`ActiveRecordNomination.test`,
  `ActiveRecordNominatedChannel.strategy.records/missing`) also receive the
  reveals, so `explicit_nominated_records` holds against a record adversary
  that knows every other fresh session's application secrets.
  Build note: the change to `ActiveHandshake` re-checks the whole
  ActivePair/ActiveOffer chain; proof-heavy modules that time out under load
  are on the pruning list and in `SLOW_MODULES` (`--z3rlimit_factor 4`) in
  the Makefile. `IdealInstall`/`PeerIdeal` (superseded pre-reveal route) are
  filtered out of `SOURCES`.
  Remaining differences from BDEFKK reveals: server-only keys (a server
  session whose client partner never accepted) are not revealed.
- **BDEFKK key-reveal parity, Core side (3700d9d3, 9cc02cba).**
  `ClassicalSecurity.key_schedule_security` exports `TLS.Security.bound`:
  the BDEFKK key-schedule theorem in which the distinguisher may GET every
  honest output (not only the nominee's). `ActiveAppSealedReveal.secrecy`
  lifts this to the App0 tail: after the nominee's CAT/SAT handles are
  sealed, the distinguisher additionally reads every other handle the
  prefix produced (`strip c s os`, read from the db), and the real and
  random tests stay within the same ideal cost (tail GETs are db reads, so
  `middle n` is unchanged). An absent revealed handle yields the zero test,
  so aborting GETs and `None` reads score identically.
  Native parity (implemented; see the entry above). Design:
  `distinguish : history -> sid -> reveals -> option app_keys -> law bool`
  with `reveals = FE.restricted_t sid (fun _ -> option app_keys)`;
  `N.revealed w i j` is `nominated_keys w j` unless `j = i` or
  `same_session (client_view i) (client_view j)` (same transcript and the
  same shares up to swap, which is exactly address equality, since
  `H.dh_handle` is symmetric). The monitor records the address pair of
  every fresh in-profile first acceptance (`tickets`, at most `count`), the
  Core tail GETs those addresses after the nominee's pair, and
  `CoreTest.real_leaf` shows the rebuilt reveal map equals
  `N.revealed` via address injectivity and decode-after-encode. The ideal
  side is `SealedReveal.secrecy`. Scope: reveals cover fresh eligible client
  sessions (BDEFKK reveal any honest key; server-only keys whose client
  partner never accepted are not revealed here; this is recorded as a
  difference).
- **Relation to BDEFKK (ePrint 2021/467).** Same: key-schedule
  indistinguishability with GET-all via the Core package graph
  (`TLS.Security.bound`, hops DR/RH/ER with collision terms
  `64 n^2 2^-256`); App0 keys of a fresh, partnered client session are
  indistinguishable from random. Stronger/different: the native experiment
  is an active network attacker driving real state machines (ServerHello,
  certificates, CertificateVerify, Finished parsing) rather than a
  key-schedule oracle game, so authentication (a strictly earlier matching
  server Finished, `auth`) and the reduction from the native experiment to
  the Core game are proved, not assumed; partnering is by transcript and
  shares rather than an abstract session identifier; single nominee
  per experiment with a hybrid sum over indices (`sum_j`) instead of
  multi-test.
- **Explicit, non-vacuous App0 secrecy and nominated records (e89b0959..6bb96b0a).**
  `ActiveAppServerCovered.server_covered` proves the last coverage
  obligation: every enabled, non-intercepted drive of a live server cell is
  routed exactly (ingress/refresh/refusal via `Live.routed`, a writer stage
  via `SP.hold_elim`, or the server tail via `TD.select`). With the client
  coverage already proved, `ActiveAppApartBudget.premises` reduces to
  `clock > 0`, `Guard.scalar_blind` and the client PKI premise
  (`ServerCovered.premises`), so no drive pays `TD.residual = 1`.
  `ClassicalSecurity.explicit_secrecy` (= `ActiveAppExplicitSecrecy.application`)
  gives `N.meets_budget b setup coins f auth (auth + sum_j explicit_charge j)`
  where each per-index charge is
  `Core.cost red + 2*(fuel^2 (16 calls+1) 64*2^-256 + auth_pair + n^2 64*2^-256)`.
  `Core.cost` is the DR/RH/ER chain (`hop + 64 n^2 2^-256 + hop`).
  Premises: `HB.configured`, `HB.reductions` (`Sec.crypto` at the pair
  programs), `TopSecrecy.primitive` (DR/RH/ER at the walk's program, and
  `ready`, which adds `RL.host_bound <= names`), `Sec.usable`,
  `Guard.scalar_blind`, and `ActiveAppClientCoverage.premises` (p256_pki).
  All are deployment configuration, mathematical, or primitive-advantage
  assumptions; none restricts the attacker or conditions on success.
  `ClassicalSecurity.explicit_nominated_records`
  (`ActiveExplicitRecordBound.nominated`) composes it with the nominated
  record channel: `app + 2 eps_PRF + 2 (q eps_INT-CTXT + eps_privacy)`,
  with no caller-supplied reduction `r` or coupling certificate `v` (unlike
  `charged_nominated_records`).
  Remaining end-to-end obligations: (a) installed duplex records in the
  native experiment (step 3 below; the record script still starts after
  nomination), (b) inhabitation of `S.checked` for a non-empty directory: closed
  (`ActiveClassicalWitness.any`, stutter steps, entry at the top), (c) BDEFKK parity on
  key independence is done (native reveals, entry at the top).
- **Sampled App0 secrecy is end to end (fb4e5929).**
  `ClassicalSecurity.sampled_secrecy` (= `ActiveAppTopSecrecy.application`)
  instantiates `ServerTailDispatch.tailored` for every checked configuration,
  coin and nomination index, averages over the sampled setup, and adds the
  authentication bound. The result is `N.meets_budget b (S.setup () d) coins f
  auth (auth + sum sampled_charge)`. Premises: `HB.configured`, `HB.reductions`,
  `TopSecrecy.primitive` (DR/RH/ER primitive gaps at each reduction), and the
  deployment bound `RL.host_bound <= f.names`. The charge is still
  `Core.cost + 2*(W.budget + E[Test.remainder])`. Inside `W.budget`, MT.risk = 0
  (`miss_free`) and CD.risk = 0 (`scalar_blind`). What remains is the
  share-collision terms and `TD.residual = 1` on enabled drives that are not
  chosen, routed, handled or tail-selected. Non-vacuity therefore needs a
  coverage theorem: those drives are exactly application-key uses.
- **Miss risk is fully discharged (cf37963e).** `ActiveAppReplyTotal.miss_free`
  proves `MT.risk == 0` on every reachable state of `ReplayWalk.replay`
  (any attacker input, any session interleaving), so the simulator-totality
  obligation below is closed. Ingredients:
  - `ActiveAppClientKeyed` (ea643d0a) carries a coverage-aware invariant
    (`covering`, `whole`): every Reading-stage client is either simulated
    or past acceptance.
  - `ActiveAppClientCoverage.premises` = `p256_pki`: every chain the trust
    store validates has a P-256 leaf. This is the only new premise; it is a
    configuration/PKI fact, not an attacker restriction. (BDEFKK fix one
    signature scheme; this is the analogue.)
  - The server-name bound (`<= host_bound`) is **not** a premise:
    `ActiveClientNameBound` derives it from reachability, and
    `ActiveClientCVBound` derives the CertificateVerify transcript bounds.
  - `ReplyTotal.covers` proves `MCov.reply_covered`; `miss_free` plugs it
    into `ReplayWalk.miss_cost`.
  Remaining charges in `ReplayWalk.cost`: the share-collision terms
  (`64*2^-256` per prior share, `X25519Preimage`), `CD.risk` (0 under
  `scalar_blind`), and `uncovered = 1` for turns that use an application
  key before nomination under the sealed route. The last is item (4) below
  (GET-all) and is the next step.
- **Miss risk: the DH-mismatch half is discharged (04bbb460).**
  `ActiveAppSeedCells.held` (opaque; established and preserved by
  `ReplayWalk.replay` across every session's turns) says each live client's
  offered public share is the public key of a scalar issued by the seed
  table, and that Core's resident exponent is that scalar.
  `ActiveAppMissCovered.covered` proves `MT.covered == reply_covered`,
  and `ReplayWalk.miss_cost` gives
  `MT.risk == (if reply_covered then 0 else 1)`. So Core's DH value always
  equals the native X25519 shared secret on reachable states. The
  share-collision charges (`TurnRisk.charge`, `guarded_risk`) stay explicit.
  Remaining: **simulator totality.** Show that `reply_covered` (the
  simulated keyed reply exists) holds on reachable Reading stages, i.e. a
  `Some? Keyed.sim \/ Some? Keyed.after` invariant. This needs an explicit
  honest-PKI config premise: validated chains have P-256 leaves, and the
  server name is at most `host_bound`.
- **Handshake turns now have exact couplings (cost 0).** Since `dda3f424`:
  - `ActiveAppClientReadTurn` (813c2141, key-parametric `reply_keys`)
    serves registered clients' protected reads, local checks, the server
    Finished verification (with the `Accept` journal event) and the
    post-accept client Finished, on a flight-cache hit.
  - `ActiveAppClientMissTurn` (aeaeed11) serves the same X25519 reads on a
    cache miss through Core (`Combine` on the resident offer exponent, then
    the no-PSK schedule; BDEFKK `DHEXP` with an adversarial share), backed
    by the offer-exponent residency invariant (`ActiveAppOfferExponents`,
    `ActiveAppMissCombine`). Its charge `MissTurn.risk` is the explicit
    event "Core's DH value differs from the native shared secret, or the
    simulator does not cover the read".
  - `ActiveAppServerTailDispatch` serves the server tail (application-key
    install, probe, client Finished read).
- **Secrecy reduction closed; its cost is explicit but not yet small.**
  `ActiveAppServerTailDispatch.tailored` / `ActiveAppReplayWalk.exhaustive`
  prove the joint real/random gap bound for the actual native scheduler.
  The only hypothesis is `BackedWalk.primitive` (DR/RH/ER). There is no
  scheduler certificate, no `at_cut`/vacancy premise, and no
  caller-supplied residual. Every turn without an exact coupling is run
  apart (`ActiveAppApart.apart`) and charged 1. What still pays 1:
  turns that *use* an application traffic key before nomination (their
  replies depend on a sealed key), and any drive the simulators return
  `None` on. Bounding the second set (or proving it empty on reachable
  states) is the remaining step-2 obligation.
- **Core secrecy.** `ActiveAppCoreTest.security` uses the sealed route: the
  key stream is lazily sampled, and outputs stay sealed until nomination.
- **Authentication.** `ClassicalSecurity.authentication` is the pair-model
  bound under `Sec.usable`/`Sec.crypto`/`S.checked`. It is unchanged.
- **Next:** shrink the charged set. (1) Show the read simulators are total
  on reachable registered-client states, or name the residual event.
  (2) Bound `MissTurn.risk`. Without a share collision the resident
  exponent is the client's own scalar; collisions are already bounded.
  (3) Done (c52e6cfb): `X25519Preimage.point`/`startup_risk` bound each
  startup/refresh share-collision term by `64*2^-256` per prior Core share.
  This is the concrete analogue of BDEFKK's `UNQdh`/`1/q`.
  (4) **Strength gap vs BDEFKK.** The sealed route seals *every* session's
  CAT/SAT, so a pre-nomination record turn of *any* session costs 1. BDEFKK
  let the adversary obtain non-tested keys. To match them, switch step 2 to
  the GET-all ideal functionality (`TLS.Security.bound`). The controller can
  then GET non-nominated keys and simulate their record turns at cost 0,
  charging only use of the guessed (pair-loss `P`) nominee's keys.

Earlier status (kept for history):
The checked server path reaches production of Finished and derives both
application secrets. The global scheduler now carries `Registration.tracks`
for every live client, and the registered client's offer, P-256 and X25519
DH drives go through the verified dispatcher with exact native and Core
marginals. Global tracking ([`ActiveAppClientKeyed`](Atlas.KeySchedule.ActiveAppClientKeyed.fst))
now continues through the DH step (X25519 and P-256) and both handshake key
installations up to the `Installed` reader cursor, and
[`ActiveAppClientKeyTurn`](Atlas.KeySchedule.ActiveAppClientKeyTurn.fst)
serves the DrainKeys/Install/Probe drives exactly at cost 0. Tracking then
continues through protected reads (EncryptedExtensions, Certificate,
CertificateVerify, Finished) with the ServerHello address and shared secret
fixed (`Keyed.Reading`). Replies to those reads are not yet dispatched: they
still fall to the `rest`/`other` premise.

Earlier uncommitted work is now in commits `10fe2e7c`..`e73629c6`; later
milestones are `bdd7fbe2`, `ff4be8a6` and `7945c3a2`. The [November 19
handoff](ACTIVE_ATTACKER_HANDOFF.md) is historical; [the experiment and proof
notes](ACTIVE_HANDSHAKE.md) give the detailed statements, prior-work
comparison, assumptions, and individual lemmas. No new attacker-model
decision is needed to resume.

## Top-level statement

[`profiles/Atlas.KeySchedule.TLS13EndToEnd.fsti`](profiles/Atlas.KeySchedule.TLS13EndToEnd.fsti)
is the auditable end-to-end statement (checked by `verify-classical`; proofs in
[`ActiveEndToEnd`](Atlas.KeySchedule.ActiveEndToEnd.fst)). It fixes a
`deployment` (time, fuel, public setup, key provisioning, a trusted bounded
directory published as the certificates, read widths and a record decoder
realizing the specification) and quantifies over every attacker family `f`
and coin law. The endpoint is built from the deployment
(`ActiveClassicalWitness.any_with`); no configuration, serving or
`names`-bound premise remains. `assumptions` spells out every premise with its
BDEFKK counterpart: turn budget; HMAC PRF (`Label.prf`, `Mac.prf`);
non-negativity of the advantage terms; DR/RH/ER at the handshake reductions;
the same primitives at the per-index App0 reductions; `scalar_blind`; and
P-256 PKI. Theorems:

1. `authentication`: `P[real.bad] <= S.cost_with_pair` (signature forgery per
   credential, transcript-hash collisions, pair-guessing loss times the
   key-schedule cost, nonce collisions) for each attacker.
2. `security`: `P[Authentication] <= auth_budget` and
   `|P[App0Real] - P[App0Random]| <= app_budget` in the shared-setup
   experiments; `setup_point` shows the setup is the point mass on
   `(pub, endpoint)`.
3. `records`: nominated record channel vs ideal records, up to `app_budget`,
   two traffic-key PRF hops, and the AEAD INT-CTXT/privacy terms.

## What the final theorems must say

The target restricts the **negotiated profile**, not the network: classical
TLS 1.3, no PSK or HRR, X25519, SHA-256, P-256 server authentication. The
classical client also offers P-256 ECDH. Do not assume that all sessions
negotiate X25519. This is not a claim about the shipped hybrid profile or all
the profiles covered by [Brzuska et al.](https://eprint.iacr.org/2021/467)
or [Bertie](https://eprint.iacr.org/2025/980).

In [`ActiveHandshake.experiments`](Atlas.KeySchedule.ActiveHandshake.fst)
one adaptive strategy can start concurrent sessions, feed arbitrary bytes in
any order, choose read and write quotas, disconnect, and disclose registered
signing keys. It sees public setup, its own coins, and public actions and
replies, not cursors, receipts, or private keys. Time, trust anchors, and
resource bounds are fixed before play. Certification must bind protected
names to authorized points; disclosure affects all aliases of the point.
There is no ephemeral/session-state reveal or client identity authentication.

| Theorem | Winning event or distinguishing test |
| --- | --- |
| Handshake authentication | Bound the **unconditional probability** that any protected client's first verification of server Finished, fresh at that instant, lacks a **strictly earlier** honest server production matching its intended point, suite, shares, exact transcript through Finished, and traffic secrets. One witness suffices. Production need not imply delivery or server acceptance. Fresh out-of-profile verification is a bad event, not an excluded run. |
| Joint application-key secrecy | Stop before either application key is used. After observing the history, nominate one client and distinguish its **pair** of epoch-zero traffic secrets from two independent uniform 32-byte strings. Both worlds use the same unavailable result for ineligible IDs. No matching-partner eligibility test; later disclosure or disconnect does not undo freshness at first acceptance. |
| Installed duplex records | Bound confidentiality and integrity for the actual installed directions with adversarial scheduling and buffered I/O. A direction can carry traffic before nomination or installation of the opposite direction. Reinstalling the same address/direction must not create a fresh nonce or replay history. The unused-key experiment alone cannot justify this theorem. |

## Relation to Brzuska et al.

The reference is Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok and
Kohlweiss, *Key-schedule security for the TLS 1.3 standard*
([ePrint 2021/467](https://eprint.iacr.org/2021/467),
[published PDF](https://static.siccegge.de/pdfs/BDEFKK22.pdf), "BDEFKK").
When a modeling question comes up, follow their analysis. Our guarantees must
be at least as strong as theirs on the profile we cover.

**What they prove.** Theorem 1 shows that the key schedule's real game
`Gks0` is indistinguishable from the ideal `Gks1(S)`, where output keys are
unique and uniformly random. The bound sums collision resistance,
xtr/xpd PRF, SODH and pre-image terms. The adversary drives `XTR`/`XPD`,
registers dishonest PSKs, sends arbitrary DH shares, and gets honest shares
from `DHGEN`. `DHGEN` stores the exponent `E[X]`. `DHEXP(X,Y)` requires `X`
to be honest and computes `Y^x` inside the package. `Check` forces each
derivation to use the shares and binder in its transcript. `Log`/`UNQ`
aborts charge collisions between honest values. The group is an abstract
prime-order group. Key-exchange security, including key-based
authentication, comes from a companion paper (Brzuska–Egger, ref. [25]),
which reduces it to this theorem. BDEFKK note that their authentication "is
based on keys and does not capture binding between keys and identities". The
record layer is out of scope.

**Correspondence.**
- [`TLS.Core`/`TLS.Check`](../tls/README.md) are their Key/Log/Dh/Check
  packages, and `TLS.Security.bound` is a conservative (not tight) version of
  Theorem 1.
- The native client's sampled scalar (`start_client_key_share_private`) plays
  the role of `E[X]`. `ActivePairOfferSteps.aligned` now requires it to be
  `Some` on every tracked client cursor. That is the DHGEN invariant ("every
  honest share has its exponent"), and it is proved from the startup draw,
  not assumed.
- Core `Combine` is `DHEXP`.
- `ActiveAppClientRegistration.locate`/`matched` check both shares and the
  exact hello transcript, playing the role of `Check`'s `hdh = <X,Y>`
  assertion.

**Where we are stronger.**
- The adversary schedules real native endpoints over a byte network instead
  of calling the key-schedule interface. Both native and Core marginals are
  kept exactly, and no run is conditioned on success.
- Authentication is explicit: a server Finished matching the full transcript
  and traffic secrets must have been produced strictly earlier, with
  certificate-based identity binding and signing-key disclosure.
- Secrecy is joint: the pair of epoch-zero application secrets, not one key
  per query.
- Installed duplex records are covered.
- X25519 is the concrete RFC 7748 function, not an ideal group. The one
  place where the curve structure matters is stated as an explicit
  *mathematical* premise, [`X25519CurveGuard.scalar_blind`](Atlas.KeySchedule.X25519CurveGuard.fsti).
  It says rejection (all-zero output) depends only on the share, not on the
  clamped scalar. It follows because the curve has order 8·ℓ and the twist
  4·p′, with ℓ and p′ prime, and no multiple of ℓ or p′ is twice a clamped
  scalar. This was checked numerically; it is not a hardness assumption.
  BDEFKK's prime-order abstraction implies it. Without the premise, the
  mismatch stays an explicit charged cost (`ActiveAppClientDispatch.risk`),
  which is zero on `Guard.classified` shares.

**Where we cover less.** Only one negotiated profile: classical, no
PSK/resumption/0-RTT/HRR, X25519 plus P-256. BDEFKK cover all key-schedule
modes and levels.

**Assumptions compared.** Every premise of `ClassicalSecurity`'s
theorems, after the configuration premise was closed (`configured`):

| Ours | Content | BDEFKK counterpart |
|---|---|---|
| `Sec.crypto` / DR (`TLS.DPatternReduction`, `q.pre`, 5 stages) | collision-rejection hybrids for hash, xtr and xpd values (`policy`/`guard`) | `Log`/`UNQ` collision aborts (CR of hash, HMAC/HKDF collisions) |
| `Sec.crypto` / RH (`TLS.RealHybrid`: `entry`, `sodh`, `xtr`, `xpd`, `hash_cost`) | entry collision, SODH on the DH group, xtr/xpd PRF level hybrids (`TLS.KeyIndependence`) | Theorem 1's SODH, xtr/xpd PRF and per-level collision terms |
| `Sec.crypto` / ER (`TLS.EndpointReduction`: `endpoint_hash`, `early`, `outputs`) | hash collision, pre-image of early salt and outputs | Theorem 1's pre-image terms |
| `Sec.usable`: `Label.prf`, `Mac.prf` | HMAC as PRF for traffic labels and the Finished MAC | key-based authentication in the companion key-exchange reduction (HMAC PRF/MAC) |
| `Sec.usable`: `reader actions <= turns` | parameter choice (query budget) | the query counts in their bound |
| `X25519CurveGuard.scalar_blind` | mathematical fact about Curve25519/twist | implied by the ideal prime-order group |
| PKI: `Init.trusted`, `bounded_directory`, p256_pki | honest certificate directory | BDEFKK have no identities ("does not capture binding between keys and identities") |
| record AEAD (`P.prf`, INT-CTXT, privacy) | record-layer assumptions | out of scope in BDEFKK |
| pair-guessing loss `pairs 0 actions` | reduction loss | their guess of the tested session |

No premise restricts attacker input or conditions on a successful run;
the non-negativity side conditions are derived (`ActiveUsableParameters`),
and server totality is closed (stutter steps).

**Decisions taken from BDEFKK.**
1. Honest shares always have exponents. This is the `aligned` invariant
   above (DHGEN).
2. Shares outside the prime-order group: use `scalar_blind` (implied by
   their model), so `CD.risk = 0` (`ActiveAppReplayWalk.blind_cost`).
3. A later honest share equal to an earlier one (slot overwrite) is charged
   as a collision of honest values, like their `UNQdh` aborts. It is not
   excluded. Done (c52e6cfb): `X25519Preimage.point`/`startup_risk` charge
   each new startup/refresh share against every prior Core share
   (`64*2^-256` each), summed in `ActiveAppShareCount`.

## Where the checked proof stops

| Component | What can be reused | What it does **not** establish |
| --- | --- | --- |
| Server | [`ActiveAppReplayWalk.turns`](Atlas.KeySchedule.ActiveAppReplayWalk.fst) and [`ActiveAppOriginFinished`](Atlas.KeySchedule.ActiveAppOriginFinished.fst) cover selected refresh, both handshake installs, EncryptedExtensions, Certificate, actual randomized signing, CertificateVerify, and Finished production. The writer receipt survives interleaving; production is recorded even on a short write or the last tick. | Not every drive is covered. A resident row or a server production is not evidence that a client accepted. |
| Client startup and offer | [`ActiveAppClientRegistration.sampled`](Atlas.KeySchedule.ActiveAppClientRegistration.fst) recovers the per-session registration from the actual joint startup draw, including failed startups and bytes queued before startup. `quiet` and `reached` preserve registrations, and [`ActiveAppClientTracks.round`](Atlas.KeySchedule.ActiveAppClientTracks.fst) establishes them for every live client on every tick, including other sessions' turns; `ActiveAppReplayWalk.replay` carries `Tracks.ok` in its domain. [`ActiveAppClientDispatch.selected`](Atlas.KeySchedule.ActiveAppClientDispatch.fst) gives the exact native and Core marginals and zero additional divergence for selected offer and P-256 turns. | The dispatcher delegates misses to `rest`. The auxiliary P-256 scalar stays in the controller receipt, not the strategy log. |
| Client X25519 | `ActiveAppClientRegistration.locate` checks both shares and the exact hello transcript against a current writer entry. On a hit, `matched` and [`ActiveAppClientPrimaryDH`](Atlas.KeySchedule.ActiveAppClientPrimaryDH.fst) connect successful native DH to the client-oriented Core `Combine` and honest cached rows. [`ActiveAppClientPrimaryTurn`](Atlas.KeySchedule.ActiveAppClientPrimaryTurn.fst) executes the native DH drive for **every** registered client at a ServerHello cursor with an X25519 share (hit, miss or malformed). `ClientDispatch.select` replies with the public probe `X25519CurveGuard.public_check` (no Core call, db unchanged); the native marginal is exact, and a disagreement with the native accept bit is charged as `ClientDispatch.risk`. Every tracked client holds its sampled scalar: `ActivePairOfferSteps.aligned` requires `Some` private, which `started` proves from the startup draw (the DHGEN invariant). So `PT.agrees`/`CD.quiet_risk` give risk 0 on `Guard.classified` shares, and under the curve fact `Guard.scalar_blind` `PT.blind`/`CD.no_risk`/`ReplayWalk.blind_cost` give risk 0 for every share. | No Core `Combine` or successor cursor is produced yet; after this turn the session falls to `rest`. Agreement on a DH row is not Finished authentication. |
| Client key installation | [`ActiveAppClientKeyed`](Atlas.KeySchedule.ActiveAppClientKeyed.fst) extends the replayed stage past DH: `keyed` existentially fixes the installation origin (with its startup offer), `kernel` proves the per-drive law for `End.kernel`, and `ActiveAppClientTracks.ok` carries it for every live client on every tick. `key_drive` gives the exact native drive for every input; `ActiveAppClientKeyTurn.selected` couples the public reply exactly (cost 0) and `ReplayWalk` routes these turns first. | Past `Ph.Installed` the stage becomes `Reading raw`: [`reading`](Atlas.KeySchedule.ActiveAppClientKeyed.fst) keeps a fixed installation origin whose ServerHello address and shared secret stay equal through every later client drive, including protected reads, CertificateVerify and Finished ([`ActiveClientHelloStable.action`, `address`](Atlas.KeySchedule.ActiveClientHelloStable.fst)). Each tracked cell also carries `ActiveClientOfferProjection.domain`, preserved by the tail-implements premise already in `ActiveClassicalSampled.provision`. Combined with `ActiveTargetMaterial.traffic`, the accepting client's handshake key is a function of the tracked raw. [`ActiveAppClientReadKey.later`](Atlas.KeySchedule.ActiveAppClientReadKey.fst) shows that if the origin's shared secret and TH_SH transcript match a resident flight-cache entry (as `ActiveAppClientRegistration.matched` gives on a `locate` hit), every later Reading state's server handshake read material is derived from the cached `v.server.value`. That is the key a read dispatcher can use without the client scalar. `ActiveAppClientReadKey.own` and `located` link it to the tracked origin: a consistent client's shared secret equals `ActiveClientDerivationLaw.shared` at the ServerHello cursor (the key `matched` installs), so on a hit the accepting client's server handshake read key is the cached SHT. No reply is dispatched for Reading drives: a protected read's reply depends on the handshake traffic key, so it is not public, and the next dispatcher must consult the cache/Core. |
| Query and reduction bounds | [`ActiveAppControllerBudget.program`](Atlas.KeySchedule.ActiveAppControllerBudget.fst) bounds the server controller plus nomination by `fuel * calls`, for `calls >= 11` and a separately bounded remaining handler. [`ClassicalSecurity`](profiles/Atlas.KeySchedule.ClassicalSecurity.fst) exports conditional authentication, application, and nominated-record bounds. | The budget bounds reduction work, not the attacker. It does not prove issuance order, unreadness, residual loss, or refinement of the entire Pulse driver. A green profile checks implications with these premises intact. |

## Finish in this order

1. **Close the scheduler and handshake authentication.** Done: the domain
   of `ActiveAppReplayWalk.replay` carries `Tracks.ok` (all live client
   registrations), and registered offer, P-256 and X25519 DH drives route
   through `ActiveAppClientDispatch.dispatch` (`ReplayWalk.cost` charges
   `CD.risk` for X25519). Done: tracking past DH and exact key-installation
   turns (`ActiveAppClientKeyed`, `ActiveAppClientKeyTurn`). Done: tracking through
   protected reads with a fixed ServerHello address (`Keyed.Reading`,
   `ActiveClientHelloStable`). Next: a Core/cache-backed read dispatcher for
   Reading drives. Then: give the X25519 turn a Core-backed
   transition with a successor cursor (use `locate`/`matched` on a hit,
   `ActiveDH.public_command` otherwise) so that `OfferTurn.update` keeps
   tracking the session after DH (`CD.risk` is done: see `blind_cost`);
   charge honest-share collisions on slot overwrite as an `UNQdh`-style
   event. Then follow native clocks, FIFO
   consumption, both handshake installs, protected reads, certificate and
   signature checks, and Finished verification. Reuse
   [`ActivePairReaderDispatch`](Atlas.KeySchedule.ActivePairReaderDispatch.fst)
   and [`ActivePairReadRound`](Atlas.KeySchedule.ActivePairReadRound.fst).
   **Exit criterion:** at first fresh acceptance the earlier matching
   production is witnessed, or the run contributes to a stated reduction
   bound. No residual handler may assume that conclusion. Keep both marginals,
   including stopped, already-diverged, and interleaved runs; never condition
   on acceptance. Close the endpoint-to-buffered-Pulse correspondence for
   the same drives, public observations, and randomness.

   Note on scope: the exported authentication bound
   (`ClassicalSecurity.authentication` = `ActiveClassicalHandshakeBound.sampled`)
   is already a proved bound on the native experiment's Authentication event,
   through the pair model with a `P = actions(actions-1)/2` pair-guessing loss
   (as in BDEFKK's guess of the tested session), under `Sec.usable`,
   `Sec.crypto` (DR/RH/ER primitive games) and `S.checked`. The application
   theorems charge it once. The App-model tracking above is what secrecy needs
   (a cut before first issuance), not a second authentication proof.

2. **Certify joint secrecy for that program.** Work backward from
   [`ActiveAppReplayWalk.application`](Atlas.KeySchedule.ActiveAppReplayWalk.fst)
   and [`ActiveAppCoreTest.branch_ok`, `at_cut`, `certified`](Atlas.KeySchedule.ActiveAppCoreTest.fst).
   Identify both addresses **before first issuance**, prove vacancy there,
   ordered issuance, a bounded continuation that does not read the challenged
   outputs prematurely, and support showing any eventual nomination selects
   that pair. Handle repeated/prepopulated addresses and failed nominations
   without dropping mass. Picking the addresses after the scheduler finishes
   is too late to prove vacancy. Re-establish the query bound on the composed
   dispatcher; discharge the residual coupling and terminal remainder.
   **Exit criterion:** the actual native joint real/random test has an
   explicit advantage bound under the stated trust and primitive assumptions,
   without a caller-supplied scheduler certificate or key-gap bound.
   Concretely, `ActiveAppBackedWalk.application` already gives the
   `Index.part` gap bound `Core.cost red + 2*(budget + E[remainder])` that
   `ActiveClassicalHandshakeBound.guarded_application` consumes; what remains
   is a `Core.reduction` with `bind before after == Test.program (model ...)`
   split at the tested pair's issuance with `at_cut` support, the
   `residual`/`other` premises of `ReplayWalk.application` (Reading drives
   need the cache-backed read dispatcher, using `ReadKey.located` on hits),
   and a bound on `E[remainder]`.

3. **Refine installed records, not just a post-nomination script.**
   [`ActiveRecordDirections.traffic_security`](Atlas.KeySchedule.ActiveRecordDirections.fst)
   already handles independent directional traffic secrets, staggered installs,
   and a global record-query budget. [`ActiveRecordAddressCommit.send` and
   `receive`](Atlas.KeySchedule.ActiveRecordAddressCommit.fst) connect individual
   native operations to the address/direction logs. Supply the missing
   replacement of native traffic secrets at **first installation**, including
   shared addresses and traffic before nomination. Carry epochs, sequence
   numbers, nonce uniqueness (or a charged reuse event), and replay logs
   through the concrete buffered Pulse read/write paths, including partial
   output, read-ahead, failure, and closure. **Exit criterion:** a bound for
   the installed native duplex experiment without assuming its installed
   secrets were independent or its challenged directions previously unused.

## Reproduce the verification checkpoint

From the repository root, with the branch's proof dependencies available:

```sh
make -sj24 -C proofs/crypto/bridge verify-classical \
  OTHERFLAGS='--z3refresh --ext optimize_let_vc --query_stats'
```

Use the dependency-driven target; do not run two builds writing the same
cache. A focused module check is useful while editing, but is not a substitute
for the final `ClassicalBuild` and `ClassicalSecurity` checks. When reporting a
new milestone, name the discharged premise and the strongest theorem that
still depends on it.
