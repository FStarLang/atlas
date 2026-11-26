# Active TLS 1.3 theorems: implementation handoff

**2026-11-26 | `keyschedule_crypto_proof` | proofs as of `7945c3a2`, no uncommitted proof files.**
The full `verify-classical` target passes through `ClassicalBuild` and
`ClassicalSecurity`. **None of the three end-to-end theorems is closed.**
The checked server path reaches production of Finished and derives both
application secrets. The global scheduler now carries `Registration.tracks`
for every live client, and the registered client's offer, P-256 and X25519
DH drives go through the verified dispatcher with exact native and Core
marginals. After the X25519 DH turn the session leaves the tracked cursor
and its later drives (handshake installs, protected reads, Finished
verification) still fall to the `rest`/`other` premise.

Earlier uncommitted work is now in commits `10fe2e7c`..`e73629c6`; later
milestones are `bdd7fbe2`, `ff4be8a6` and `7945c3a2`. The [November 19
handoff](ACTIVE_ATTACKER_HANDOFF.md) is historical; [the experiment and proof
notes](ACTIVE_HANDSHAKE.md) give the detailed statements, prior-work
comparison, assumptions, and individual lemmas. No new attacker-model
decision is needed to resume.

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

## Where the checked proof stops

| Component | What can be reused | What it does **not** establish |
| --- | --- | --- |
| Server | [`ActiveAppReplayWalk.turns`](Atlas.KeySchedule.ActiveAppReplayWalk.fst) and [`ActiveAppOriginFinished`](Atlas.KeySchedule.ActiveAppOriginFinished.fst) cover selected refresh, both handshake installs, EncryptedExtensions, Certificate, actual randomized signing, CertificateVerify, and Finished production. The writer receipt survives interleaving; production is recorded even on a short write or the last tick. | Not every drive is covered. A resident row or a server production is not evidence that a client accepted. |
| Client startup and offer | [`ActiveAppClientRegistration.sampled`](Atlas.KeySchedule.ActiveAppClientRegistration.fst) recovers the per-session registration from the actual joint startup draw, including failed startups and bytes queued before startup. `quiet` and `reached` preserve registrations, and [`ActiveAppClientTracks.round`](Atlas.KeySchedule.ActiveAppClientTracks.fst) establishes them for every live client on every tick, including other sessions' turns; `ActiveAppReplayWalk.replay` carries `Tracks.ok` in its domain. [`ActiveAppClientDispatch.selected`](Atlas.KeySchedule.ActiveAppClientDispatch.fst) gives the exact native and Core marginals and zero additional divergence for selected offer and P-256 turns. | The dispatcher delegates misses to `rest`. The auxiliary P-256 scalar stays in the controller receipt, not the strategy log. |
| Client X25519 | `ActiveAppClientRegistration.locate` checks both shares and the exact hello transcript against a current writer entry. On a hit, `matched` and [`ActiveAppClientPrimaryDH`](Atlas.KeySchedule.ActiveAppClientPrimaryDH.fst) connect successful native DH to the client-oriented Core `Combine` and honest cached rows. [`ActiveAppClientPrimaryTurn`](Atlas.KeySchedule.ActiveAppClientPrimaryTurn.fst) executes the native DH drive for **every** registered client at a ServerHello cursor with an X25519 share (hit, miss or malformed). `ClientDispatch.select` replies with the public probe `X25519CurveGuard.public_check` (no Core call, db unchanged); the native marginal is exact, and a disagreement with the native accept bit is charged as `ClientDispatch.risk`. `PT.agrees`/`CD.quiet_risk`: the risk is 0 when the share is `Guard.classified` and the client holds its sampled private scalar. | No Core `Combine` or successor cursor is produced yet; after this turn the session falls to `rest`. The risk is not bounded for shares outside `classified` (twist points), and "registered clients hold `Some` private scalar" is not a walk invariant: `ReplayWalk.tail` is unconstrained, so it needs a `Guard.implements` premise on `tail` or an aligned-state version of `ActiveStartupOrigin.changed`. Agreement on a DH row is not Finished authentication. |
| Query and reduction bounds | [`ActiveAppControllerBudget.program`](Atlas.KeySchedule.ActiveAppControllerBudget.fst) bounds the server controller plus nomination by `fuel * calls`, for `calls >= 11` and a separately bounded remaining handler. [`ClassicalSecurity`](profiles/Atlas.KeySchedule.ClassicalSecurity.fst) exports conditional authentication, application, and nominated-record bounds. | The budget bounds reduction work, not the attacker. It does not prove issuance order, unreadness, residual loss, or refinement of the entire Pulse driver. A green profile checks implications with these premises intact. |

## Finish in this order

1. **Close the scheduler and handshake authentication.** Done: the domain
   of `ActiveAppReplayWalk.replay` carries `Tracks.ok` (all live client
   registrations), and registered offer, P-256 and X25519 DH drives route
   through `ActiveAppClientDispatch.dispatch` (`ReplayWalk.cost` charges
   `CD.risk` for X25519). Next: give the X25519 turn a Core-backed
   transition with a successor cursor (use `locate`/`matched` on a hit,
   `ActiveDH.public_command` otherwise) so that `OfferTurn.update` keeps
   tracking the session after DH; bound or eliminate `CD.risk` (private-
   scalar invariant, twist shares). Then follow native clocks, FIFO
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
