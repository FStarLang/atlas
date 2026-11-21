# Active handshake experiment (classical forward-secrecy target)

This is a target for the no-PSK, no-HRR, X25519, SHA-256, P-256 leaf/CV
profile. Restrict **honest server selection** to this profile; never restrict
what bytes a client can receive. The native classical ClientHello offers
secp256r1 ECDH as well as X25519, independently of its P-256 signing-key
support (`ClientHelloProduction.classical_p256_offer`). Turning off the
hybrid offer is not an X25519-only client policy. The native classical server
also accepts a P-256-only offer. On a matching signed prefix, identify the
**ClientHello first**: the server selects X25519 on that honest offer. Other
sessions, including failed sessions and sessions negotiating P-256, cannot
be omitted from the signing history. Do not use `Public.causal`.

**Setup and trust.** Provision a directory of honest names and credentials,
with one key per name shared across its sessions; aliases may share a key.
For the computational instantiation sample distinct credentials using the
signature game's key generation and provision matching leaves. Fix time,
trust anchors and public configurations before play. For each protected name
every chain that Atlas `validate_chain` accepts must bind its authorized
verification key. This is a trust assumption about certification, not a
premise about the network, Finished, or who produced a signature. Key equality
here means the decoded public point, not the DER encoding. The attacker has
public credentials and its own keys for other names; it can implement either
peer without starting a local session. `CorruptSigningKey(name)` returns the
registered server's 32-byte signing scalar in the public history, or refuses
an unknown name. Its uncompressed P-256 point is linked to that scalar by the
credential type and must equal the decoded certificate point. Public setup
lists the names and identities from the same finite private directory.
Disclosure affects every alias of that point. There is no
ephemeral/session-state reveal, unrelated signing service or client identity
authentication. Never giving the corruption command recovers the no-disclosure
interaction.

**Interaction.** [`ActiveHandshake.experiments`](Atlas.KeySchedule.ActiveHandshake.fst)
draws public setup and the private kernel jointly, once per experiment.
Independently sampled attacker coins can be retained across scheduling,
nomination and the final test. A fixed randomized strategy sees only public
setup, its own coins and its own previous
actions and replies. Start names the role and hostname. A client may target
an unregistered name; a local server needs a credential. The client's intended
point is fixed at creation, not selected from the leaf it eventually accepts.
Feed appends arbitrary bytes to that ID's FIFO, regardless of earlier sends.
Drive schedules one bounded driver quantum, limiting the available read
prefix and the physical write count. Unconsumed input stays queued; expose
only actual written bytes and coarse running/success/failure status, not
driver readiness, hidden keys, transcripts or read counts. Disconnect ends
that session. Zero progress, truncation, delayed delivery and partial writes
are allowed. Memory/allocation and RNG failures are local outcomes, not
attacker-selected random samples. No automatic peer, loopback or fairness.
Invalid operations get a public refusal and consume an action. Fix bounds on
IDs, actions, aggregate input and output (reserve offered write quota),
internal steps per drive and total reserved work before play. A drive reserves
`min(per_drive, work_left)` units of fuel even on failure. The kernel contract
now charges every signing attempt against that fuel; `signing_bound` proves
that the aggregate stamped count stays within the initial work budget. For
the native server one journal action has at most one signing call, and a
whole invocation has at most as many attempts as native fuel, including RNG
failures. Other primitive costs still need their own accounting. Refusal and
fuel exhaustion do not remove probability mass. The real local kernel must
implement the native parser, residual buffers and RNG sampling, not choose
events to satisfy the theorem. Input is never restricted to handshake bytes.
Even if a feed contains Finished and extra records, **do not call application
record open or seal**, including for alerts, before the challenge. Leave
read-ahead buffered or report closure without testing an application key. This
is a restriction on the endpoint API, not an eligibility check on the attacker.
Review this cut against the actual connect/accept paths before exposing a
terminal key: an observable application decryption check would invalidate it.

Client Finished verification installs the application read key immediately.
In the indexed client handshake loop, `LocalSendClientFinished` still requires
an empty protected-handshake buffer. If local work stalls after verification,
the loop now returns `DriverWorkflowStepFailed` before calling the network
driver. It does not discard trailing bytes to make a stalled handshake succeed.
`ActiveReadEpoch.native_reads` proves that every network action in a valid
handshake replay starts at a permitted stage, including in failing replays.
`network_epoch` proves that at each such reachable entry the record read
epoch is not `Application`. This is about dispatch, not just the absence of
returned plaintext. It does not yet account for every cryptographic operation
inside a dispatch, client writes or server operations.

**Private monitor.** At the client's first atomic verification of server
Finished (`HsServerFinishedVerified`), record the exact handshake transcript
through that Finished, target credential, negotiated suite/group, both public
shares, handshake traffic secrets and epoch-zero application traffic secrets
derived at that transcript. A server *production* event contains the same
fields when its local handshake constructs that Finished, before attempting
physical delivery. Server *acceptance* is instead successful verification of
client Finished. A match is a production by an earlier honest server ID with
all fields equal; no supplied peer ID or equality of endpoint states. Events
are ordered even across sessions. A later matching server cannot repair an
earlier violation. An actual Finished verification outside the profile is
`VerifiedOutsideProfile`, not `None`, a refusal, or a discarded run. At a
fresh protected client it sets `bad`; its real application secrets remain
eligible under exactly the same first-acceptance rule. An unprotected
client can negotiate outside the profile without setting `bad`. Use
non-injective agreement (one witness suffices).

`finish_drive` retains signing attempts (including failures) stamped with
session ID and signing point, appends the width and success bit of each RNG
call to one history shared across sessions, and processes the quantum's
milestones in order. These histories are private. `first_keys` records the
actual pair once, separately from the agreement events; nomination consults
that pair even after closure or disclosure.

**Two target inequalities.** For every strategy within the bounds above:

1. Except with probability `eps_auth`, every protected client first verifying
   Finished before disclosure of its intended key uses that key and has a prior
   match. Include every such client, even if its leaf, transcript or keys differ
   from every server's. An unrelated key leak cannot excuse substitution.
   Do not condition on success or demand server acceptance.
2. Stop before any application records. After seeing the public history the
   strategy nominates one client ID and gets either its pair of epoch-zero
   application traffic secrets or two independent uniform 32-byte strings.
   In both worlds return the same unavailable marker for absent/nonaccepted,
   unprotected or already-compromised-at-acceptance IDs. A *later* disclosure
   can inform nomination and distinguishing but cannot revoke eligibility.
   Use the first acceptance, even after disconnect. Do not check for a
   partner to permit the query. No further endpoint actions, key queries, or
   application traffic. The absolute difference in probabilities of a final
   attacker bit is at most `eps_app0`. This is joint indistinguishability of
   the **unused application traffic secrets** in an active handshake, not
   secrecy of a returned handshake encryption key, nor application-channel
   security. Handshake keys remain real throughout play. There is only one
   terminal challenge, hence no inconsistent independent answers at partners.

The precise predicate is `ActiveHandshake.meets_budget`. Quantify over the
strategy **before** drawing the key and restrict its computational resources
when instantiating primitive advantages (a network action bound is not a time
bound). Neither epsilon is a hypothesis about Atlas. Instantiating them with
primitive advantages requires reductions for the *same* concrete setup and
kernel. The three experiments have total probability mass one.

**Composition target.** The terminal challenge is intermediate. Ultimately
replace epoch-zero application secrets at installation, consistently across
matching endpoints and directions, using the schedule output functionality.
Do not expose raw secrets to the network attacker. Continue interacting,
including later credential compromise, then compose with records. Server
installation can precede client acceptance: schedule honesty at installation
must follow from the actual inputs, not an oracle for a future matching client.
Neither installation-time replacement nor the record theorem is implemented
by `meets_budget`.

The quantitative costs are obligations, not parameters that can be assumed
small. Factor prefix origin into chosen-message signature forgery and SHA-256
collision; then show the authenticated shares have honest provenance, derive
the handshake secrets and rule out a different protected suffix/Finished.
Account for share/nonce collisions, record integrity, Finished authentication,
and guessing losses when embedding a session. Only then replace the challenge
outputs under the schedule reductions. No forward-secrecy bound has been
proved yet, and no injectivity is claimed.

**Native bridge obligations.** Reuse the local `ClientCertificate.selected`,
`ClientSignature.selected`, `Signing.stored_refines`, read/write receipts, and
the legal Finished guard. Replace initial CH/SH prefix alignment, protected
flight reconstruction, causal read-prefix and `pair_compatible` proofs by a
generative interleaving and local trace inversions. In particular
`ClientCanonicalShape`'s top spine currently excludes buffering steps; arbitrary
delivery does not imply this restriction. `DH.completion` maps rejected DH
to zero and recognizes group by length. Native rejected attacker inputs must
stop *before* extract; ordinary honest-exchange nonzero/agreement and a
length test do not give a chosen-share SODH reduction. Neither inequality
above is the paired theorem with a different observation test.

## What is proved at this checkpoint

| Result | Scope |
| --- | --- |
| [`ActiveClient.handshake`](Atlas.KeySchedule.ActiveClient.fst) | Inverts a local Atlas model suffix: chain validation, protected CV delivery, signature check and protected Finished delivery. Allows head/tail delivery and intervening buffering. Recovers the verified signature and tag, exact transcript and installed server application traffic secret. DH and handshake/master keys follow from a consistent local snapshot and hello checkpoint, not a peer-equality premise. |
| [`ActiveServer.signed`, `produced`](Atlas.KeySchedule.ActiveServer.fst) | Recover signing input and nonce provenance, and the actual Finished value at server production, from independent local receipts. No client Finished or successful TCP delivery is required. |
| [`ActiveAgreement.authentication`, `monitor`](Atlas.KeySchedule.ActiveAgreement.fst) | Search *all prior* signing attempts and Finished productions for the one protected credential. Return a prior producer agreeing on both hellos, shares, transcript through Finished and both directional pairs of secrets; or exhibit a valid signature on a never-queried message, a SHA-256 collision, or a fresh valid Finished tag. In the last case there **is** a prior signer with the same signed prefix and handshake keys. MAC freshness compares the actual Finished MAC key and digest, not SID or signature bytes. |
| [`ActiveLedger.classify`](Atlas.KeySchedule.ActiveLedger.fst) | Project the interleaved ledger by decoded signing point. Membership is exact (including aliases), and searching its Finished producers gives the same answer as searching all producers for the observed agreement. A fresh signature excludes every prior signing attempt under that point, not just attempts by one server ID. This does not establish completeness of native event extraction. |
| [`ActivePrefix.security`](Atlas.KeySchedule.ActivePrefix.fst) | For any adaptive signing program, `Pr[valid CV on an unqueried transcript] <= Pr[fresh-message forgery] + Pr[extracted digest collision]`. The reduction simulates an independently defined prefix game, and uses at most the program's signing query budget. Queries, including failed attempts, are counted before returning a signature. EUF, not strong EUF: a different signature on an already signed message is not a forgery. |
| [`ActiveDisclosure.credential_security`](Atlas.KeySchedule.ActiveDisclosure.fst) | One P-256 credential, with its actual scalar returned on adaptive disclosure. The real signing/report game continues after disclosure and after a violation. Its probability of ever reporting a valid fresh transcript before disclosure is bounded by the prefix EUF and digest-collision terms. The reduction needs no disclosure oracle and makes at most the original query budget. This is not yet a multi-credential reduction from native byte execution. |
| [`ActiveCredentialProjection.security`](Atlas.KeySchedule.ActiveCredentialProjection.fst) | For any fixed point index in a multi-key signing/report/disclosure program, bound its pre-disclosure violation by a single-key forgery and an extracted digest collision, without increasing the query budget. The projection needs only the *other* keys to simulate their signatures and disclosures. Failed signatures return `None`; `signing` proves the P-256 signer has no `Abort` branch. This does not yet lift native byte execution into such a program or bound the union over points sampled at setup. |
| [`ActiveCredentialUnion.security`, `sampled`](Atlas.KeySchedule.ActiveCredentialUnion.fst) | In one execution with adaptive signing and disclosure, the probability of a fresh valid pre-disclosure report at **any** credential is at most the sum of its per-point forgery and collision costs. The sampled version averages the bound over distinct provisioned points; the program is chosen from public leaves only. This is a signing-oracle result, not a reduction from the Atlas byte scheduler or a simulator for certificate provisioning around a challenge key. |
| [`ActiveNativeReport.report`](Atlas.KeySchedule.ActiveNativeReport.fst); [`ActiveAliases.accepted`, `signing`, `same_slot`](Atlas.KeySchedule.ActiveAliases.fst) | From first acceptance compute the candidate for the point-report game. The bound on a reported signature comes from the TLS vector, not the honest signer's output capacity. With the point's seen-list projected from the stamped prefix, its report bit changes exactly on a pre-disclosure valid transcript absent from every earlier attempt under that point. Publicly routed aliases can have different certificate bytes but disclose the same scalar, produce identical signatures on identical nonces, and update just the one slot. |
| [`ActiveChronology.authentication`](Atlas.KeySchedule.ActiveChronology.fst); [`ActiveCut.original`, `agrees`](Atlas.KeySchedule.ActiveCut.fst) | Erasing the privately recorded scheduler quanta recovers the original experiment's distribution. The authentication failure probability is exactly that of finding a fresh first acceptance without agreement among the strictly earlier productions. Later disclosure or production cannot change that cut. This equality is not a primitive-advantage bound. |
| [`ActiveScheduledReport.report`](Atlas.KeySchedule.ActiveScheduledReport.fst) | At the first accepting quantum, use the actual preceding signing attempts and disclosures to compute the per-point report. This needs local native client correspondence, name binding and transcript bounds; it does not show that a public signing-oracle simulator reaches the computed slot state. |
| [`ActiveCredentialProgram.exact`, `sampled`](Atlas.KeySchedule.ActiveCredentialProgram.fst) | Compile an adaptive program of signing attempts, acceptance reports and scalar disclosures to the multi-point oracle without giving the compiler a private key or nonce. A failed draw still costs one signing query. The compiler preserves the query budget and every final-state test, giving a forgery-plus-collision bound averaged over provisioning for programs selected from public certificates. This proves the credential instruction layer, not that the native TLS byte scheduler is such a program. |
| [`ActiveCredentialHistory.replay`](Atlas.KeySchedule.ActiveCredentialHistory.fst) | For every locally routed prefix, updating the credential slots from empty yields exactly the per-point signing histories and disclosure bits computed independently from the scheduler ledger. Report bits evolve by the oracle's report rule. The theorem checks routing but does not itself generate the instructions or establish that a report was emitted at every protected first acceptance. |
| [`ActiveReportRouting.sampled`, `split`](Atlas.KeySchedule.ActiveReportRouting.fst) | Construct a single report history covering **all** protected first acceptances on a sampled execution, with no caller-supplied routing or candidates. Each offending session either sets its credential's sticky report bit or has a strictly earlier attempt on its exact signed transcript. This uses local client-journal correspondence, point provisioning, name binding and transcript bounds. It reconstructs reports from a private trace; it does **not** give the public reduction access to the trace or prove that the online credential program has this distribution. |
| [`ActiveDrain.finished_tail`, `reassembled`](Atlas.KeySchedule.ActiveDrain.fst) | For a completed native client drain that newly reaches Finished verification, extract the parsed tag, local Finished check and exact transcript append. Also derives that receipt from the buffering branch of the native network contract, with no sender input. Does not cover the whole driver. |
| [`ActiveNativeServer.handshake`](Atlas.KeySchedule.ActiveNativeServer.fst) | Runs the indexed Pulse server and projects the ordered signing attempts and Finished productions from its native journal. Includes failed signing attempts and production before a short write; retains RNG, physical I/O and terminal status. |
| [`ActiveServerSignStep.instruction`, `native`](Atlas.KeySchedule.ActiveServerSignStep.fst) | At an actual server CV signing step, one credential instruction on the entry transcript suffices. Its continuation reconstructs the exact successor state, response status, private attempt and public RNG metadata from the signature (or failure) and RNG success bit. It needs neither the nonce nor the scalar, and counts a failed attempt as one query. This does not yet generate the whole scheduler program. |
| [`ActiveServerSignQuantum.native`, `online`](Atlas.KeySchedule.ActiveServerSignQuantum.fst) | At the enabled signing phase the indexed driver must sign, not read, write or skip the query. Its scheduler successor, status, RNG metadata and single journal attempt are reconstructed from the oracle reply. A compiled continuation with budget `q` uses at most `q+1` queries, with the exact native monitor expectation even on failure. |
| [`ActiveFinishedWrite.native`](Atlas.KeySchedule.ActiveFinishedWrite.fst) | At the enabled server Finished phase, derive the tag from the local transcript and handshake key, seal its record, and reconstruct the complete native successor and agreement milestone. The output is only the allowed physical prefix; a zero-byte or short write is a transport failure **after** production, not a missing production. This proves correspondence at the producer; it does not attribute an arbitrary client's acceptance to this producer. |
| [`ActiveServerInstall.native`](Atlas.KeySchedule.ActiveServerInstall.fst), [`ActiveFlightWrite.native`](Atlas.KeySchedule.ActiveFlightWrite.fst) | Reconstruct all four scheduled server traffic-key installations and the EncryptedExtensions, Certificate and CertificateVerify writes from the entry state. Installs are silent; writes emit only the physical prefix. The flight-write lemma requires a configured nonempty certificate chain so the native post-step certificate guard does not fail. |
| [`ActiveServerPostHello.native`](Atlas.KeySchedule.ActiveServerPostHello.fst) | From an enabled entry state, select the installation, flight write, signing attempt or Finished operation. For a valid native step with the scheduled write width, the result agrees on successor, cursor, status, bytes, random-draw history and monitor events. Signing exposes a transcript and a continuation, not a nonce. This is not a reachability proof for `enabled` or a generator for arbitrary drives. |
| [`ActiveSigningOrigin.signer`, `origin`](Atlas.KeySchedule.ActiveSigningOrigin.fst) | Every attempted signature, including a failed call, uses the server's actual pre-CertificateVerify checkpoint. In an ordered session trace starting without a selection, an earlier successful native ServerHello flight established the selection held at that call from its recorded 128-byte draw. A trace starting mid-session can instead inherit its selection. Neither delivered bytes nor an eventual server Finished is assumed. |
| [`ActiveClientIngress.exact`](Atlas.KeySchedule.ActiveClientIngress.fst) | Reconstructs every byte of a bounded native client read from the offered FIFO and its transport widths, including read-ahead, on yield, rejection or exhaustion. This identifies the input to dispatch, not the result of dispatch; it needs no handshake-only or one-record-per-feed premise. |
| [`ActiveClientRecord.run_native`](Atlas.KeySchedule.ActiveClientRecord.fst); [`ActiveDirect.exact`](Atlas.KeySchedule.ActiveDirect.fst); [`ActiveFragment.native_gate`](Atlas.KeySchedule.ActiveFragment.fst) | From offered bytes, residual input and transport widths, decode in the initial or handshake-key epoch. In new or handshaking control, predict the response, consumption and **entire state after drain** for direct dispatch, protected head, fragment buffering and pending delivery, including buffered Finished. An HRR while waiting for ServerHello consumes the record and fails the connection; a wrong-stage HRR is an illegal transition consuming nothing. No `whole_input` or honest-peer-stream premise. The bounded decoder and Finished callbacks are mathematical realizations, not efficient public-key simulators. |
| [`ActiveServerHelloRead.native`](Atlas.KeySchedule.ActiveServerHelloRead.fst) | From the offered FIFO while awaiting ClientHello with the initial read state, predict physical read chunks, response, consumption and the entire successor state. This includes arbitrary ClientHello offers (not just the target group), CCS, alerts, rejected records and exhausted reads. Unlike the client, the server leaves its state unchanged on an illegal transition in this phase. This is receive-side correspondence, not server flight production or a signing-oracle simulation. |
| [`ActiveClientClock.exact`](Atlas.KeySchedule.ActiveClientClock.fst); [`ActiveClientQuantum.quantum`](Atlas.KeySchedule.ActiveClientQuantum.fst) | A forward cursor agrees with native client workflow replay, sharing one tick between a local probe and its drain or read. The action adapter reports physical I/O, just the new RNG draws, and the first Finished verification when it first appears in the native journal. These are projections of a supplied native action, not a byte-driven client kernel. |
| [`ActiveClientReadQuantum.run`, `native`](Atlas.KeySchedule.ActiveClientReadQuantum.fst) | In the client's read phase, generate a scheduler quantum from the entry state, endpoint read-ahead, offered FIFO and transport widths. The comparison to a valid native step proves equality of successor state, cursor, public status, first-acceptance milestones and physical input count (not merely TLS record consumption). Reads emit no bytes and make no RNG or signing queries. Local and write phases are not covered by this quantum. |
| [`ActiveServerReadQuantum.quantum_native`](Atlas.KeySchedule.ActiveServerReadQuantum.fst) | In either server read phase, generate the whole successor, cursor, public status and milestones, distinguishing physical consumption from TLS record consumption. The old raw read-ahead is determined by the physical history and committed wire log. The new physical history is exactly the new committed log followed by the returned suffix, even on rejection or exhaustion. No peer transcript or read-fuel/outer-fuel equality is assumed. |
| [`ActiveServerHelloWrite.refresh_native`, `rejected_share`](Atlas.KeySchedule.ActiveServerHelloWrite.fst) | Compute refresh readiness from the actual offer, distinguish all three refresh stops, and reconstruct classical ServerHello production and partial writes from a 128-byte draw. On a produced classical flight, the entire successor and the visible write prefix match for either classical group. Native readiness guarantees production for the derivable X25519 case with transcript room; the P-256 production result is conditional on native production. An absent or rejected DH share cannot produce a classical ServerHello or write bytes. The lemma does not reconstruct the private terminal state on that rejection or cover hybrid production. |
| [`ActiveRefreshProgram.concrete`, `online`](Atlas.KeySchedule.ActiveRefreshProgram.fst) | Compile the server refresh draw into local randomized choices at **zero additional credential queries**. Under the per-call RNG law, for every credential-program continuation and monitor test the compiled expectation equals drawing from the native conditional distribution and continuing with the replay result. The mathematical callback agrees with `ActiveServerHelloWrite.refresh`; `None` from that partial replay is not a native terminal-state reconstruction. This is a single-step law, not a whole-scheduler simulator or a claim of efficient tabulation. |
| [`ActiveServerClock.exact`](Atlas.KeySchedule.ActiveServerClock.fst) | A forward cursor, initialized with native invocation fuel, gives exactly the indexed server driver's terminal status. A not-ready probe and the following network step share one tick. Exhausting the native invocation is not a resumable scheduler yield. |
| [`ActiveServerMilestone.agrees`, `milestones`](Atlas.KeySchedule.ActiveServerMilestone.fst) | On a classical local flight the production event is the agreement observation for the constructed tag, independent of delivery. At a yielded read while waiting for client Finished, the acceptance event is equivalent to entering application data and entails the actual client Finished verification and read-key installation. Rejection, CCS and exhaustion emit no acceptance. |
| [`ActiveIngress.receive`, `native`](Atlas.KeySchedule.ActiveIngress.fst); [`ActiveServerInput.exact`](Atlas.KeySchedule.ActiveServerInput.fst) | A bounded reader takes only bytes from the offered attacker FIFO, retaining endpoint read-ahead separately. Native fragment lengths reproduce the same physical history, parser input and remaining fuel, including zero-byte reads. In the server state awaiting client Finished, dispatch on that input reproduces the native response and record consumption on rejection, yield or exhaustion. No relation to any honest peer's output is required. This is one receive phase, not yet the full kernel. |
| [`ActiveNativeClient.handshake`](Atlas.KeySchedule.ActiveNativeClient.fst) | Runs the indexed Pulse client. Replays the actual connection event log, not just the final control state. The first verification receipt identifies a consistent accepting prefix, even if the driver subsequently fails; the original indexed physical I/O and entropy evidence are preserved. |
| [`ActiveClientMilestone.first`, `agrees`](Atlas.KeySchedule.ActiveClientMilestone.fst) | Computes the client monitor event from that prefix, not from a peer or a nominated credential. Both profile branches retain the actual master-secret derivations at the accepted transcript. On a matching local flight the event is exactly `ActiveAgreement.observation`. |
| [`ActiveClientOrigin.signed_prefix`, `accepted_flight`](Atlas.KeySchedule.ActiveClientOrigin.fst) | From reachability, acceptance and name-to-key trust, recover the actual pre-CV transcript and a signature for the intended P-256 point **without** assuming a DH group or CV algorithm. On a local classical DH snapshot, reconstruct the complete flight and obtain the agreement alternatives. No supplied flight suffix, sender or cross-endpoint state equality. |
| [`ActivePrefixTrace.accepted_origin`, `commit`](Atlas.KeySchedule.ActivePrefixTrace.fst) | Classifies the first acceptance against the credential/SID-stamped ledger of a supplied sequence of native server actions. An equal signing input is either the same transcript (queried, not necessarily successfully signed) or a digest collision. Freshness excludes every stamped attempt under the point. `commit` uses physical I/O, attempts, draws, status and milestones derived from a valid native step and the server cursor. It does not generate actions or establish scheduler completeness. |
| [`ActiveFlightHistory.signed_flight`](Atlas.KeySchedule.ActiveFlightHistory.fst); [`ActiveServerOffer.checkpoint`](Atlas.KeySchedule.ActiveServerOffer.fst) | If the transcript of any native signing attempt in an ordered session from `initial` parses to the honest classical client's offer and a ServerHello, that exact ServerHello came from an earlier flight in the same session. Its X25519 share is derived from the recorded random draw, the flight computed DH on the offer, and the message selects no PSK. Neither successful signing nor subsequent Finished production is required. |
| [`ActiveSessionFlight.assemble`, `flight_from_ticks`](Atlas.KeySchedule.ActiveSessionFlight.fst) | Reconstructs an ordered native journal from individual drives of the selected session, then locates the ledger's stamped attempt in that journal and applies `signed_flight`. Drives with no attempt are kept; other sessions are skipped even when they share a signing point. The premises are per-drive native correspondence and continuity from the initial state. A terminal drive need not finish its write. No preselected whole journal or successful return is required. This is not yet a generative kernel or probability bound. |
| [`ActiveSessionStart.directory`](Atlas.KeySchedule.ActiveSessionStart.fst); [`ActiveChronology.experiment`](Atlas.KeySchedule.ActiveChronology.fst); [`ActiveReportRouting.sampled_directory`](Atlas.KeySchedule.ActiveReportRouting.fst) | Every session's first sampled drive starts from a kernel initializer for a directory lookup with the same role and intended point. Feed, disclosure and disconnect cannot replace that local state before the first drive. A server must have a provisioned name; a client may start with no directory entry. Every stamped point and successful disclosure comes from the directory, so report routing needs directory coverage once at provisioning, not a known-point premise at every tick. The initializer's native meaning, certificate trust and per-drive endpoint correspondence remain separate obligations. |
| [`ActiveSessionChain.tracks`](Atlas.KeySchedule.ActiveSessionChain.fst); [`ActiveSessionFlight.before_first`](Atlas.KeySchedule.ActiveSessionFlight.fst) | Every sampled drive after a session's first resumes the exact state left by a **running** drive, with the same role and intended point. Feeding, disconnecting, disclosing and starting other sessions preserve this invariant. `before_first` uses it on the strictly earlier ticks of the client's first acceptance: for a stamped attempt on the parsed honest offer it recovers the exact earlier server flight. Only the source session's initialization and the kernel's local action correspondence remain premises of this lift; continuity is no longer one. This does not establish that the server produced Finished. |
| [`ActiveFinishedOnline.security`](Atlas.KeySchedule.ActiveFinishedOnline.fst) | For **one independent uniform Finished MAC key**, with at most `q` adaptive produce/verify calls, `Pr[ever accept a fresh tag] <= q * (Adv_HMAC-PRF(q+1) + 2^-256)`. Permits repeated failed guesses, discloses requested tags, and answers valid replays without counting them as forgeries. The [terminal game](Atlas.KeySchedule.ActiveFinished.fst) uses a consistent lazy random function. This bound cannot be applied directly to a derived TLS key. |
| [`ActiveDH.combine`](Atlas.KeySchedule.ActiveDH.fst) | In the **real** local adapter, a rejected arbitrary share creates no combine command. For an accepted peer and an intact local exponent entry, the backend receives the native shared secret; the honesty bit depends on the peer's store entry. This does not give a public rejection test to an SODH reduction. |
| [`ActiveSelectedPair.combine`](Atlas.KeySchedule.ActiveSelectedPair.fst) | For two generated shares on the matching-prefix path, replacing an exponent table entry with another seed for the same public key preserves the shared secret. This gives the two public Combine requests, not a simulator for unrelated chosen shares. |
| [`ActiveSigningCall.native_call`](Atlas.KeySchedule.ActiveSigningCall.fst) | The one-query simulation preserves the expected value of any continuation test, given a normalized nonce sampler, the corresponding signing law, and the per-call failed/successful draw law. On RNG failure discard the oracle reply; a successful draw can still yield a failed signature. This is a local law, not the credential-selection reduction. |
| [`ActiveAppInstall.fresh`, `persistent`](Atlas.KeySchedule.ActiveAppInstall.fst) | Matching observations address the same directional CAT/SAT outputs. In the ideal functionality a fresh install has the stated sampling law (including collision abort mass); an installed output survives later adaptive operations. This is not indistinguishability from native application-key installation. |

[Regression lemmas](Atlas.KeySchedule.ActiveScenarios.fst) cover failed native
checks, injected/partially consumed bytes, concurrent monitoring, withholding,
later production and tag replay. The byte fixture is a transport test, not a
simulation of TLS. Local suffix theorems do not assert that every accepting
driver execution has already been factored into those receipts.

**Remaining dependency order.** Construct the byte-driven native kernel and
prove that each quantum reports its actual local receipts, including failed
signing attempts. The scheduler already reconstructs their chronological ledger.
Embed
the authenticated keys into chosen-share DH/schedule hybrids without revealing
generated exponents; account for overwritten exponents, equivalent encodings,
cross-session/direction key aliases and permitted record-key uses. Only in
the independent-key hybrid apply the online Finished bound. For adaptive
disclosure, connect the point-projected ledger to the native signing oracle,
pay for selecting the protected credential, and simulate unrelated disclosures.
The authentication reduction can stop at an offending prefix. The secrecy
reduction cannot: it must answer later long-term signing-key disclosures
consistently with earlier signatures while embedding the DH/schedule challenge.
Then prove
deferred/repeated CAT and SAT output consistency and the terminal key bound in
that same interaction. The old paired cost does not pay for these steps.

**First-acceptance classification.** [`ActiveAuthBranches.classify`](Atlas.KeySchedule.ActiveAuthBranches.fst)
recovers the client's actual CertificateVerify signature and transcript at
first acceptance. Looking up the signing input under the intended point in
the **strictly earlier** stamped ledger gives three alternatives:

1. No prior attempt queried that signing input. The observed signature verifies.
2. A prior attempt queried that input on different transcript bytes with the same SHA-256 digest.
3. A prior attempt used the exact transcript. [`ActiveMatchedDH.protected`](Atlas.KeySchedule.ActiveMatchedDH.fst)
   identifies an earlier native ServerHello in that attempt's session. The
   journaled client and the server immediately after that ServerHello have
   equal shared, handshake and master secrets. The accepted Finished verifies
   with the server handshake traffic secret derived from that server's own hello
   checkpoint, and the actual cut records in-profile keys for the intended point.

The lookup includes unsuccessful attempts and does not take a partner ID.
[`ActiveClientHellos.checkpoint`](Atlas.KeySchedule.ActiveClientHellos.fst)
uses parseability of the signer's checkpoint to rule out an HRR encoding; it
does not assume that all injected ServerHellos select the target group.
[`ActiveCutObservation.first`](Atlas.KeySchedule.ActiveCutObservation.fst)
ties both the keys and the optional observation to the first verified model,
even if subsequent events in that drive change the endpoint.

The classification does not assume the client's offer or supply its private
start. [`ActiveNativeOffer.trace`](Atlas.KeySchedule.ActiveNativeOffer.fst)
proves that every outbound ClientHello in a classical native client trace
comes from a valid classical start. Received bytes are unrestricted.
[`ActiveClientSession.first`](Atlas.KeySchedule.ActiveClientSession.fst)
lifts this invariant to the actual first cut using initialization, same-session
continuity, and native action witnesses for sampled client quanta.
[`ActiveOfferHistory.first`](Atlas.KeySchedule.ActiveOfferHistory.fst)
recovers the offer at the journaled accepting prefix, not merely at the end
of the drive. This is a classical-build result (`not client_offers_hybrid`);
the checked-in `TLS13.KEX.fst` defaults to offering the hybrid.

Native client quantum correspondence and server correspondence for stamped
sessions remain premises. The result proves neither independence of the
derived Finished key nor that the signing server produced Finished. It is
not a probability bound on authentication failures.

**Finished production at an offending cut.**
[`ActiveFinishedCut.matched_failure`](Atlas.KeySchedule.ActiveFinishedCut.fst)
checks the accepted tag in the exact-transcript branch against a private
ledger of server Finished computations strictly before the cut. Under native
server-step correspondence for that prefix, the ledger includes every local
Finished production, regardless of credential, write quota or profile. Only
the optional agreement observation is public to the experiment's monitor;
the ledger and its keys are not adversary inputs.

Lookup uses the actual Finished MAC key and the SHA-256 pre-Finished digest,
not the session ID. Either no earlier server used that pair, a producer used
different transcript bytes with the same digest, or it produced the very
same tag on the same transcript. [`ActiveFinishedProducer.replay`](Atlas.KeySchedule.ActiveFinishedProducer.fst)
rules out that last case at an offending cut. It locates the actual producer,
which need not be the signer. Its stored singleton certificate fits the wire
frame; equality of pre-Finished bytes therefore identifies all five messages,
without a size or parseability assumption on the client's input. The validated
client leaf is the first entry of that certificate. `ActiveFinishedCut.provisioned`
requires the producer's configured leaf to decode to its credential point, not
to have the same DER as some chosen directory entry. Reachability and X25519
agreement then identify both traffic-secret bases and the through-Finished
transcript, so the earlier production has the client's full observation.
The no-production case is fresh relative to server Finished calls, not yet
relative to every use of the key in the experiment. No independent-key
MAC bound is applied here.

[`ActiveAuthFailure.sampled`](Atlas.KeySchedule.ActiveAuthFailure.fst) combines
the CertificateVerify and Finished cases for every covered offending first
acceptance in the support of `ActiveChronology.experiment`, for an arbitrary
adaptive strategy. `covered` requires trust and native signing/production
correspondence, including point provisioning; it does not require agreement,
tag freshness, or a selected partner. The remaining alternatives are a valid
signature on an unqueried input, a SHA-256 collision, or a fresh Finished tag
under the accepting client's installed verification key. This is a support
theorem, not a reduction in advantage.
[`ActiveServerProvisioning.sampled`](Atlas.KeySchedule.ActiveServerProvisioning.fst)
needs the certificate-to-point check only at directory initialization. It
derives the per-tick checks from session continuity, native server-step
witnesses and preservation of configuration on **running** drives. Terminal
drives still contribute their productions; they need not preserve a
configuration for a later drive.

**First application-key hop.** [`ActiveKeyAuthenticationHop.budget`](Atlas.KeySchedule.ActiveKeyAuthenticationHop.fst)
charges authentication failure once, after averaging over credential setup
and the adversary's random tape. Both modified games run the entire original
interaction, including later disclosures; only the terminal result is set to
false on a bad world. Each win probability can only decrease, by at most
the same authentication-failure probability. Thus an authentication bound
`a` and a gap `g` between the modified games imply `meets_budget a (a + g)`.
Neither bound is supplied by this hop.

In the ideal output store, [`ActiveInstallLoss.joint`](Atlas.KeySchedule.ActiveInstallLoss.fst)
compares two fresh CAT/SAT installations with installing two independent
uniform 256-bit values. For any continuation score in `[0,1]`, the loss
is at most `(prior CAT entries + prior SAT entries) / 2^256`. The proof
counts abort mass rather than conditioning it away; an equality between
the two new values is permitted. This is an ideal-store bound, not a
replacement of the native keys by those store entries.

**Scheduler coverage.** [`ActiveServerSilent.generates`](Atlas.KeySchedule.ActiveServerSilent.fst)
constructs valid native steps for server startup and the waiting-for-input
probe, without a supplied action. The probe leaves the state unchanged and
shares its fuel with the read. [`ActiveClientHelloWrite.native`](Atlas.KeySchedule.ActiveClientHelloWrite.fst)
replays the scheduled client hello write from the stored start and native
buffer capacity. It distinguishes local rejection from a short physical write:
the latter has the logical sent state but exposes only the physical prefix.
Only a complete successful write advances to the drain cursor.
[`ActiveOfferRead.run`](Atlas.KeySchedule.ActiveOfferRead.fst) preserves the
outbound-offer invariant across generated reads, including fragmented and
malformed input.
[`ActiveClientStart.run`](Atlas.KeySchedule.ActiveClientStart.fst) generates
the enabled classical startup quantum from the public randomness history:
it attempts all three 32-byte draws (even after a failure), derives the
X25519 and P-256 public shares on success and leaves the unused hybrid share
at its initialized value. Only widths and success bits enter the public draw
log. `sampling` relates this law to the native draw source under `per_call`;
[`ActiveClientStartStep.generates`](Atlas.KeySchedule.ActiveClientStartStep.fst)
constructs the valid local step, including the failure cursor and journal
correspondence. `sampled` proves every outcome of `run` has such a witness.
Conversely, `actual` reconstructs the successor and cursor of an enabled
native startup from its recorded draws. The Pulse `try_start_handshake_traced`
contract pins the unused classical hybrid-public bytes to the initialized
buffer, so this is equality of states, not just equality of ClientHello
bytes. This is one phase of the scheduler, not a complete kernel.
