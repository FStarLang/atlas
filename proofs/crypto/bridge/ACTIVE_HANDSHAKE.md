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

For the client Finished write specifically,
[`ActiveClientFinishedWrite.handshake_writer`, `generates`, `actual`, `rekey_write`](Atlas.KeySchedule.ActiveClientFinishedWrite.fst)
identify the 58-byte record with the packet derived from the reachable
**handshake** writer, in both native and generated executions. The
[buffered adapter](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) exposes only
the written prefix. Replacing both present application traffic slots and
the already-installed reader leaves the local action, wire and event logs,
and clock transition unchanged. A successful local send installs the
replacement client writer at sequence zero even if the physical write is
short and the driver stops. This is a one-step equality; it does not assert
reachability of the rekeyed state or secrecy of the replacement keys.

[`ActiveSampledSignature.sampled_helpers`, `provision_bounded`](Atlas.KeySchedule.ActiveSampledSignature.fst)
construct the receipt reader, CertificateVerify input and verifier. A single
verifier covers the canonical certificate in each credential slot and every
alias in every supported setup draw. Its certificate-length bound is fixed
before that draw and does not bound what the adversary may feed. The guarded
one-drive simulation and endpoint correspondence remain premises.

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
| [`ActiveTraceProjection.authentication`, `provisioned`](Atlas.KeySchedule.ActiveTraceProjection.fst); [`ActiveSigningSource.projected_sources`](Atlas.KeySchedule.ActiveSigningSource.fst) | Sample with the driver's full local state, then erase private fields in the trace. This preserves authentication failure probability, strict first cuts, disclosures, signatures and RNG history. First-drive provisionings, per-SID chains and per-drive contracts transfer to the projection; the server contract gives native Finished and signer provenance there. No equality of next-step distributions for sessions with different read-ahead is required. This does not supply a concrete all-phase kernel or a cryptographic reduction. |
| [`ActiveRichAuthentication.authentication`](Atlas.KeySchedule.ActiveRichAuthentication.fst) | Under setup trust, the classical offer and per-drive client/server contracts, `Pr[bad]` is the probability that the **rich** trace has a first violating action. At its actual SID and action position the projected cut yields an unqueried CertificateVerify input, a SHA-256 collision or a fresh Finished tag. Prior productions and signing calls are taken from that exact strict prefix. The coarse setup supplies initializers, not a simulator for rich transitions. This classifies failures; it does not bound their probability. |
| [`ActiveFirstReport.authentication`, `sampled`](Atlas.KeySchedule.ActiveFirstReport.fst); [`ActiveCollisionReport.complete`](Atlas.KeySchedule.ActiveCollisionReport.fst) | In the original authentication game, including sampled provisioning and independent attacker coins, the failure probability is **exactly the sum** of three disjoint first-report probabilities. At the first violating SID and action, first look for two unequal transcripts with the same hash, then for a verified CV input never queried at the intended point; otherwise the accepted Finished is fresh relative to earlier server Finished calls. The collision search uses stamped attempts and prior server entry transcripts, not an existential choice of colliding strings or an input Finished ledger. Classification replays private receipts; this probability identity is **not** a public oracle reduction or a bound by primitive advantages. |
| [`ActiveCollisionGame.extract`, `sampled`](Atlas.KeySchedule.ActiveCollisionGame.fst); [`ActiveReceiptPrefix.accepted`](Atlas.KeySchedule.ActiveReceiptPrefix.fst); [`ActiveTranscriptBounds`](Atlas.KeySchedule.ActiveTranscriptBounds.fsti) | Charge the collision report to a finder that returns two distinct inputs with the same SHA-256 digest. The finder searches prefixes of the accepting client's final transcript against the strict prior signing and server transcripts in its private simulation. It needs neither the ghost receipt nor the exact checkpoint length. The six-message bound `6 * (2^24 + 3)` puts both inputs inside the SHA-256 domain without restricting adversarial network bytes. The sampled inequality still contains signature and Finished **report probabilities**, not their primitive advantages. |
| [`ActiveBufferedEndpoint.initial_client`, `initial_server`, `client_start`, `client_hello`, `server_start`, `read`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | Both roles start at the native fuel boundary with empty read-ahead and physical history. Server startup preserves the receive log and establishes the idle read phase. The client startup law accounts for the global RNG history; its ClientHello write exposes only the allowed prefix. The role-specific probes, client drain, and both roles' network reads carry private cursor and buffer state through to the projected authentication contracts. These operations are not yet a scheduler for all enabled phases. |
| [`ActiveScheduledReport.report`](Atlas.KeySchedule.ActiveScheduledReport.fst) | At the first accepting quantum, use the actual preceding signing attempts and disclosures to compute the per-point report. This needs local native client correspondence, name binding and transcript bounds; it does not show that a public signing-oracle simulator reaches the computed slot state. |
| [`ActiveCredentialProgram.exact`, `sampled`](Atlas.KeySchedule.ActiveCredentialProgram.fst) | Compile an adaptive program of signing attempts, acceptance reports and scalar disclosures to the multi-point oracle without giving the compiler a private key or nonce. A failed draw still costs one signing query. The compiler preserves the query budget and every final-state test, giving a forgery-plus-collision bound averaged over provisioning for programs selected from public certificates. This proves the credential instruction layer, not that the native TLS byte scheduler is such a program. |
| [`ActiveCredentialScheduler.exact`, `experiment`](Atlas.KeySchedule.ActiveCredentialScheduler.fst) | Public alias bindings and scalar-free initializers suffice to dispatch one action exactly as in `ActiveHandshake.step` when interpreted with the real kernel. The recursive credential program samples the attacker's coins, uses only the public action history to choose its next action, and resumes disclosure with the oracle's actual scalar. Given a drive program costing at most its reserved fuel plus one report, the entire interaction costs at most `work + actions` on **all** continuations, including counterfactual replies. The dispatcher and budget do not establish that a concrete drive program implements the native signing and acceptance behavior. |
| [`ActiveCredentialScheduler.experiment_bound`](Atlas.KeySchedule.ActiveCredentialScheduler.fst); [`ActiveSignGeneration.produces`](Atlas.KeySchedule.ActiveSignGeneration.fst); [`ActiveBufferedSigner.simulates`](Atlas.KeySchedule.ActiveBufferedSigner.fst) | At fixed provisioning, the bounded program's credential-report probability, averaged over attacker coins, is at most the sum of its point-specific forgery and collision costs. In the enabled signing phase, a single oracle query without the target scalar gives the same expectation as a native buffered server tick for every continuation. Both retain read-ahead and physical input history and record one attempt, even on RNG or signing failure. The same-run charge is below; the full native drive simulation remains open. |
| [`ActiveCredentialReceipt.accepted`](Atlas.KeySchedule.ActiveCredentialReceipt.fst); [`ActiveOnlineReport.first_report`, `composed`](Atlas.KeySchedule.ActiveOnlineReport.fst) | At the first protected client verification, parse at most five frames from the bounded prefix of the simulated client's transcript. This recovers exactly the signed bytes and CV signature without taking a ghost journal, receipt index, or candidate as input. The parser tolerates messages processed after acceptance and the serializer's empty-certificate branch. Its total mathematical realization uses finite tabulation; no efficient implementation is claimed. The monitor routes the resulting report by intended point, costs at most one query, and sets the slot's report bit on a fresh unmatched signature. Composing it with a faithful signing-only drive gives the scheduler's monitored drive law. |
| [`ActiveCredentialCoupling.marginal`, `simulation`, `security`](Atlas.KeySchedule.ActiveCredentialCoupling.fst) | One joint adaptive experiment carries both the TLS world and private credential slots. Erasing the slots preserves every test of the TLS world. Given the one-drive simulation law, the slot marginal agrees on every test with the bounded online credential program, including under later disclosures, and its report probability is bounded by the sum of the per-point primitive costs. This is a composition theorem, not an assumption that every native phase already has such an interpreter. |
| [`ActiveJointHistory.experiment`](Atlas.KeySchedule.ActiveJointHistory.fst); [`ActiveAuditReplay.interaction`](Atlas.KeySchedule.ActiveAuditReplay.fst); [`ActiveAuditCut.charge`](Atlas.KeySchedule.ActiveAuditCut.fst) | Replaying private credential updates on the actual TLS chronology agrees with online execution on every test of the pair (TLS world, credential slots). At the first fresh unqueried signature, the strict prefix establishes the intended slot's signing history and disclosure status; the bit set at that cut persists through the actual suffix. The reduction does not receive the trace or a forgery candidate. |
| [`ActiveSignatureGame.security`](Atlas.KeySchedule.ActiveSignatureGame.fst); [`ActiveSampledSignature.sampled`](Atlas.KeySchedule.ActiveSampledSignature.fst) | For sampled provisioning and independent attacker coins, authentication failure is bounded by the expected sum of the credential program's per-point primitive costs, plus the SHA-256 collision finder's success probability, plus the probability of a first `Finished` report. The credential program is selected from public setup and attacker coins, not private provisioning. This is conditional on the local drive simulation, history update, and native correspondence laws; it is not a concrete TLS authentication theorem or a bound on the remaining Finished term. |
| [`ActiveSigningAudit.local`, `ordinary_law`](Atlas.KeySchedule.ActiveSigningAudit.fst); [`ActiveBufferedSigner.audited`](Atlas.KeySchedule.ActiveBufferedSigner.fst); [`ActiveSampledSignature.provision`](Atlas.KeySchedule.ActiveSampledSignature.fst) | The provisioning constructor fixes a concrete private audit: look up the decoded point, record **every** attempt there in order (including failed signatures), and leave all other slots unchanged. The bounded-transcript premise rules out the overflow branch on every supported drive. Valid drive ticks have positive fuel; an exhausted work budget is not an invocation. An ordinary normalized, non-signing drive costs no credential queries. For the enabled buffered signing phase with its matching slot, one query gives the native continuation expectation for this same update. |
| [`ActiveLiveBinding.dispatch`](Atlas.KeySchedule.ActiveLiveBinding.fst); [`ActiveLiveSource.signing_slot`, `initialized`, `preserved`](Atlas.KeySchedule.ActiveLiveSource.fst); [`ActiveCredentialCoupling.guarded_simulation`](Atlas.KeySchedule.ActiveCredentialCoupling.fst) | A live server's intended point and projected configuration belong to the same installed signing source. The public point lookup used by `ActiveBufferedSigner.routed_query` selects that source's slot even when multiple leaves encode the point. This follows from the existing initialization and server-step correspondence premises. The credential simulation only needs its one-drive equality on cells satisfying this invariant. The proof covers every public scheduler action, and only **running** successors need preserve the invariant. The guard is private proof data, not a filter on input bytes, failed sessions, or the public program. The total native interpreter and derived-key hybrids remain open. |
| [`ActiveClientAuthReject.generates`, `actual`](Atlas.KeySchedule.ActiveClientAuthReject.fst) | A failed native chain check (including insufficient certificate workspace), or a failed P-256 CV check with a P-256 credential, stops the workflow without processing the action or consuming wire bytes. Both the constructed tick and the converse for a native checked tick retain the endpoint state; neither produces a verification milestone. This does not classify unsupported signature schemes as P-256 failures. |
| [`ActiveClientChainStep.ready`, `generates`, `actual`](Atlas.KeySchedule.ActiveClientChainStep.fst); [`ActiveBufferedEndpoint.client_chain`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | With the workspace within the native limit, the checked validator's success establishes readiness and identifies the accepted peer under the connection's hostname, time and trust store. No separate chain-head or validation-readiness assumption is needed in the buffered constructor. Rejection retains the connection. Neither branch is a Finished acceptance. |
| [`ActiveClientDHStep.generates`, `actual`](Atlas.KeySchedule.ActiveClientDHStep.fst); [`ActiveBufferedEndpoint.client_dh`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | For a pending client with a consistent start and a classical ServerHello, the negotiated group selects the X25519 or P-256 private slot. Successful DH derives the exact secret and drains; an absent slot or failed DH records `LocalFail` and stops with `IllegalTransition`. Both directions follow from the native Pulse contract, without assuming peer generation or curve classification. Both branches preserve buffered input and produce no bytes, randomness, or milestones. This does not replace DH by an ideal key. |
| [`ActiveClientCVStep.generates`](Atlas.KeySchedule.ActiveClientCVStep.fst); [`ActiveBufferedEndpoint.client_p256_cv`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | At an enabled P-256 CV check with a P-256 credential, branch on the native signature predicate. Success records the verified CV and enters the drain phase; failure stops with the pre-check connection. Both retain read-ahead and consume no input, output, or randomness. Neither is a Finished acceptance. |
| [`ActiveClientInstallStep.generates`, `actual`](Atlas.KeySchedule.ActiveClientInstallStep.fst); [`ActiveServerInstallStep.issue`](Atlas.KeySchedule.ActiveServerInstallStep.fst) | Construct all four enabled handshake/application key installations on each endpoint from its native scheduling guard. The client enters drain; the server advances its invocation clock. The native steps agree with the generated post-states, including key material and transcript. The buffered transitions consume no I/O or randomness and create no signing or Finished event. This is installation of **real** keys, not an application-key replacement theorem. |
| [`ActiveServerRefreshStop.generates`](Atlas.KeySchedule.ActiveServerRefreshStop.fst); [`ActiveBufferedEndpoint.server_refresh_stop`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | At ClientHello refresh, the sampled draw and native readiness test determine RNG failure, selection not ready, or a ServerHello sentinel collision. All three keep the buffered state and one private RNG-history entry, with no wire output. A successful non-sentinel draw is not treated as one of these stops. |
| [`ActiveCredentialHistory.replay`](Atlas.KeySchedule.ActiveCredentialHistory.fst) | For every locally routed prefix, updating the credential slots from empty yields exactly the per-point signing histories and disclosure bits computed independently from the scheduler ledger. Report bits evolve by the oracle's report rule. The theorem checks routing but does not itself generate the instructions or establish that a report was emitted at every protected first acceptance. |
| [`ActiveReportRouting.sampled`, `split`](Atlas.KeySchedule.ActiveReportRouting.fst) | Construct a single report history covering **all** protected first acceptances on a sampled execution, with no caller-supplied routing or candidates. Each offending session either sets its credential's sticky report bit or has a strictly earlier attempt on its exact signed transcript. This uses local client-journal correspondence, point provisioning, name binding and transcript bounds. It reconstructs reports from a private trace; it does **not** give the public reduction access to the trace or prove that the online credential program has this distribution. |
| [`ActiveDrain.finished_tail`, `reassembled`](Atlas.KeySchedule.ActiveDrain.fst) | For a completed native client drain that newly reaches Finished verification, extract the parsed tag, local Finished check and exact transcript append. Also derives that receipt from the buffering branch of the native network contract, with no sender input. Does not cover the whole driver. |
| [`ActiveNativeServer.handshake`](Atlas.KeySchedule.ActiveNativeServer.fst) | Runs the indexed Pulse server and projects the ordered signing attempts and Finished productions from its native journal. Includes failed signing attempts and production before a short write; retains RNG, physical I/O and terminal status. |
| [`ActiveServerSignStep.instruction`, `native`](Atlas.KeySchedule.ActiveServerSignStep.fst) | At an actual server CV signing step, one credential instruction on the entry transcript suffices. Its continuation reconstructs the exact successor state, response status, private attempt and public RNG metadata from the signature (or failure) and RNG success bit. It needs neither the nonce nor the scalar, and counts a failed attempt as one query. This does not yet generate the whole scheduler program. |
| [`ActiveServerSignQuantum.native`, `online`](Atlas.KeySchedule.ActiveServerSignQuantum.fst) | At the enabled signing phase the indexed driver must sign, not read, write or skip the query. Its scheduler successor, status, RNG metadata and single journal attempt are reconstructed from the oracle reply. A compiled continuation with budget `q` uses at most `q+1` queries, with the exact native monitor expectation even on failure. |
| [`ActiveFinishedWrite.native`](Atlas.KeySchedule.ActiveFinishedWrite.fst) | At the enabled server Finished phase, derive the tag from the local transcript and handshake key, seal its record, and reconstruct the complete native successor and agreement milestone. The output is only the allowed physical prefix; a zero-byte or short write is a transport failure **after** production, not a missing production. This proves correspondence at the producer; it does not attribute an arbitrary client's acceptance to this producer. |
| [`ActiveServerFinishedWrite.generates`, `handshake_writer`, `action`, `actual`](Atlas.KeySchedule.ActiveServerFinishedWrite.fst); [`ActiveBufferedEndpoint.server_finished_write`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | From a server state satisfying the native invariant and Finished gate, construct the local step without assuming its existence. The writer uses the server handshake traffic material. The private MAC ledger grows by exactly one entry at every write cap, even without an in-profile agreement observation. Buffered input and read-ahead are unchanged. Conversely, at scheduled flight phase 4 with the certificate guard clear and the same write cap, an actual native tick has this successor, clock, prefix, milestones and ledger entry. |
| [`ActiveFinishedDispatch.native_write_query`, `write_cost`, `client_tick`, `reported`](Atlas.KeySchedule.ActiveFinishedDispatch.fst) | One online Produce query at the actual Finished key yields the native tag; a formatter using only the record writer seals the returned tag and exposes the observed prefix. At an enabled client check, Verify reproduces the native decision or wins on a fresh success. Both branches derive the transcript-length bound. A justified first Finished report wins at the actual key and strict-prefix issued list. These one-step equalities do not replace the derived key or provide a whole-run reduction. |
| [`ActiveServerInstall.native`](Atlas.KeySchedule.ActiveServerInstall.fst), [`ActiveFlightWrite.native`](Atlas.KeySchedule.ActiveFlightWrite.fst) | Reconstruct all four scheduled server traffic-key installations and the EncryptedExtensions, Certificate and CertificateVerify writes from the entry state. Installs are silent; writes emit only the physical prefix. The flight-write lemma requires a configured nonempty certificate chain so the native post-step certificate guard does not fail. |
| [`ActiveServerFlightStep.generates`, `action`, `actual`, `after_signing`](Atlas.KeySchedule.ActiveServerFlightStep.fst); [`ActiveBufferedEndpoint.server_flight_write`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | Construct those three write steps and identify any actual tick at the same enabled phase and physical cap. The successor records the full sent event even if the transport emits only a prefix and stops. The writes preserve buffered input, make no signing attempt or Finished entry, and draw no randomness. After a successful native signing step with the certificate guard clear, the next native write gate suffices: the signing result supplies the signature bound and the retained configuration supplies the bounded, nonempty chain. There is no bound on incoming signatures in this argument. |
| [`ActiveServerPostHello.native`](Atlas.KeySchedule.ActiveServerPostHello.fst) | From an enabled entry state, select the installation, flight write, signing attempt or Finished operation. For a valid native step with the scheduled write width, the result agrees on successor, cursor, status, bytes, random-draw history and monitor events. Signing exposes a transcript and a continuation, not a nonce. This is not a reachability proof for `enabled` or a generator for arbitrary drives. |
| [`ActiveSigningOrigin.signer`, `origin`](Atlas.KeySchedule.ActiveSigningOrigin.fst) | Every attempted signature, including a failed call, uses the server's actual pre-CertificateVerify checkpoint. In an ordered session trace starting without a selection, an earlier successful native ServerHello flight established the selection held at that call from its recorded 128-byte draw. A trace starting mid-session can instead inherit its selection. Neither delivered bytes nor an eventual server Finished is assumed. |
| [`ActiveClientIngress.exact`](Atlas.KeySchedule.ActiveClientIngress.fst) | Reconstructs every byte of a bounded native client read from the offered FIFO and its transport widths, including read-ahead, on yield, rejection or exhaustion. This identifies the input to dispatch, not the result of dispatch; it needs no handshake-only or one-record-per-feed premise. |
| [`ActiveClientRecord.run_native`](Atlas.KeySchedule.ActiveClientRecord.fst); [`ActiveDirect.exact`](Atlas.KeySchedule.ActiveDirect.fst); [`ActiveFragment.native_gate`](Atlas.KeySchedule.ActiveFragment.fst) | From offered bytes, residual input and transport widths, decode in the initial or handshake-key epoch. In new or handshaking control, predict the response, consumption and **entire state after drain** for direct dispatch, protected head, fragment buffering and pending delivery, including buffered Finished. An HRR while waiting for ServerHello consumes the record and fails the connection; a wrong-stage HRR is an illegal transition consuming nothing. No `whole_input` or honest-peer-stream premise. The bounded decoder and Finished callbacks are mathematical realizations, not efficient public-key simulators. |
| [`ActiveServerHelloRead.native`](Atlas.KeySchedule.ActiveServerHelloRead.fst) | From the offered FIFO while awaiting ClientHello with the initial read state, predict physical read chunks, response, consumption and the entire successor state. This includes arbitrary ClientHello offers (not just the target group), CCS, alerts, rejected records and exhausted reads. Unlike the client, the server leaves its state unchanged on an illegal transition in this phase. This is receive-side correspondence, not server flight production or a signing-oracle simulation. |
| [`ActiveReadSchedule.server_read`, `server_quantum`](Atlas.KeySchedule.ActiveReadSchedule.fst) | While awaiting ClientHello or client Finished, construct a native server step and next cursor from retained bytes, arbitrary offered bytes, transport widths and independent read/workflow fuel. No peer share or successful parse is supplied. Even a complete record may be retained on fuel exhaustion. On success and failure, physical receive history equals the committed log followed by the residual bytes. The quantum satisfies `ActiveSigningSource.acts` for the installed configuration: no output, draws or signing attempts, and `VerifiedClientFinished` only on entry to application data. |
| [`ActiveClientReadStep.client_read`, `client_quantum`](Atlas.KeySchedule.ActiveClientReadStep.fst) | For a consistent client in active handshake control, construct a valid native read from arbitrary offered bytes and endpoint read-ahead. The real decoder chooses direct dispatch, protected head delivery, buffering, rejection or exhaustion; conclusive reads run the pending-plaintext drain. ServerHello legality follows from the actual parse and offered suites, not an honest-peer assumption. The quantum satisfies `ActiveClientSession.action`, reports the first verification from the post-drain journal and charges only physically read bytes. On nonfailed successors the committed receive log followed by retained bytes equals physical receive history. No input or queued plaintext is exposed by this private correspondence. |
| [`ActiveClientFinishedStep.generates`, `receipt`](Atlas.KeySchedule.ActiveClientFinishedStep.fst); [`ActiveBufferedEndpoint.client_finished`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | From an enabled local Finished check, construct the client step without assuming a valid trace. The Pulse comparison returns true **iff** the received verify-data matches the expected value. A match appends Finished and advances to drain; a mismatch records `tls_bad_finished_error` and stops. Neither branch does I/O or draws randomness. The buffered quantum retains read-ahead and physical history and emits a milestone only for a first verification, including the off-profile case. |
| [`ActiveClientClock.exact`](Atlas.KeySchedule.ActiveClientClock.fst); [`ActiveClientQuantum.quantum`](Atlas.KeySchedule.ActiveClientQuantum.fst) | A forward cursor agrees with native client workflow replay, sharing one tick between a local probe and its drain or read. The action adapter reports physical I/O, just the new RNG draws, and the first Finished verification when it first appears in the native journal. These are projections of a supplied native action, not a byte-driven client kernel. |
| [`ActiveClientReadQuantum.run`, `native`](Atlas.KeySchedule.ActiveClientReadQuantum.fst) | In the client's read phase, generate a scheduler quantum from the entry state, endpoint read-ahead, offered FIFO and transport widths. The comparison to a valid native step proves equality of successor state, cursor, public status, first-acceptance milestones and physical input count (not merely TLS record consumption). Reads emit no bytes and make no RNG or signing queries. Local and write phases are not covered by this quantum. |
| [`ActiveClientReadQuantum.buffered`, `residual`](Atlas.KeySchedule.ActiveClientReadQuantum.fst) | Returns the retained client bytes with the same quantum. For a valid client read under the stated ingress and journal preconditions, the physical history after the read is the new committed log followed by those bytes **if the client has not failed**, including after a protected plaintext drain. This does not construct a valid native step for every non-exhausted client read. |
| [`ActiveServerReadQuantum.quantum_native`](Atlas.KeySchedule.ActiveServerReadQuantum.fst) | In either server read phase, generate the whole successor, cursor, public status and milestones, distinguishing physical consumption from TLS record consumption. The old raw read-ahead is determined by the physical history and committed wire log. The new physical history is exactly the new committed log followed by the returned suffix, even on rejection or exhaustion. No peer transcript or read-fuel/outer-fuel equality is assumed. |
| [`ActiveServerHelloWrite.refresh_native`, `flight_native`, `rejected_native`](Atlas.KeySchedule.ActiveServerHelloWrite.fst) | Compute readiness from the actual offer. For either classical group, a native flight with a given draw and write cap has the computed successor and visible prefix, without a premise that DH succeeds or that the server sends. Rejected DH enters `unexpected_message` **after** selection. If DH succeeds but the send gate fails, the server instead retains the derived state. Neither failure emits bytes. The three pre-selection refresh stops remain distinct; hybrid flight production is not covered. |
| [`ActiveServerSelection.step`, `issue`](Atlas.KeySchedule.ActiveServerSelection.fst); [`ActiveBufferedEndpoint.server_classical_refresh`](Atlas.KeySchedule.ActiveBufferedEndpoint.fst) | Construct the valid native step for each draw and write cap when the driver selects classical, including X25519 and P-256. A successful send logs the whole ServerHello (at most 160 bytes) even if the physical prefix is empty or short. |
| [`ActiveMixedRefresh.issue`, `actual`, `sampled`](Atlas.KeySchedule.ActiveMixedRefresh.fst); [`ActiveHybridStep.buffered`](Atlas.KeySchedule.ActiveHybridStep.fst) | At a driver-configured refresh entry, one draw generates the buffered action for **either** native dispatch. The switch uses the build preference, hybrid offer and stored classical group; merely offering hybrid does not select it. Rejected encapsulation retains the original state, while a failed send gate retains the derived state. The native tick has the same successor, cursor and emitted prefix as this callback. No filter on offered bytes or conditioning on success is needed. |
| [`ActiveRefreshProgram.concrete`, `online`, `classical_law`, `classical_online`](Atlas.KeySchedule.ActiveRefreshProgram.fst) | Compile the refresh draw into local randomized choices at **zero additional credential queries**. Under the per-call RNG law, the compiled expectation equals drawing from the native conditional distribution and continuing with the replay result. The classical callback supplies a result for every draw without requiring the continuation to handle a missing replay. This is a single-step law, not a whole-scheduler simulator or a claim of efficient tabulation. |
| [`ActiveBufferedRefresh.replay`, `law`, `online`](Atlas.KeySchedule.ActiveBufferedRefresh.fst) | At a buffered refresh entry covered by `ActiveServerSelection.entry`, sample from the native per-call RNG law. The resulting distribution has mass one and supports only witnessed server actions with both input buffers retained. For any bounded continuation on the full buffered result, compiling this refresh preserves its expected score and does not increase its credential query budget. The construction does not assume a valid step or discard failed draws. |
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
| [`ActiveSelectedPair.chosen_curve`, `same_command`](Atlas.KeySchedule.ActiveSelectedPair.fst) | With the current local seed in its exponent slot, a classified main-curve peer need not be generated or present in the table. The public cofactor address either rejects or gives the exact real Combine result and reads the honesty bit at that address. For a fixed local seed, commands coincide exactly when the native optional DH results coincide. This does not establish twist coverage, agreement across different local slots, or safety of overwriting exponents for arbitrary peers. |
| [`X25519Wire.shared`](Atlas.KeySchedule.X25519Wire.fsti) and [`ActiveSelectedPair.combine_wire`](Atlas.KeySchedule.ActiveSelectedPair.fst) | For every 32-byte wire share, masking bit 255 and reducing the little-endian coordinate modulo `2^255 - 19` preserves Atlas's entire X25519 result, including rejection. Generated shares are already canonical. When the canonical peer is generated, a Combine at that address installs the secret for the **original** wire bytes, even with matching replacement seeds in the exponent table. Only the store address is normalized; the transcript is not. This does not classify low-order points, prove a guard for unknown exponents, or imply that distinct canonical addresses yield distinct secrets. |
| [`X25519CurveGuard.check`](Atlas.KeySchedule.X25519CurveGuard.fsti) and [`ActiveDH.public_combine`](Atlas.KeySchedule.ActiveDH.fst) | A fixed public probe seed gives the native rejection bit for a wire coordinate represented by an Edwards point `P` with `[q]([8]P) = O`, where `q` is the base-point order. The clamped scalar is `8t` with `0 < t < q`, so acceptance is equivalent to `[8]P != O`. This includes generated coordinates and rejects represented cofactor torsion for every local seed. Neither a secret exponent nor a point witness is an input to `public_command`. With the local seed in its own exponent slot, the command gives the native shared secret at the canonical store address, or rejects before Extract. Wrong widths are rejected. This does **not** prove that every wire coordinate is in the class, handle the twist, or justify treating all equivalent shared values as separate ideal keys. |
| [`ActiveSigningCall.native_call`](Atlas.KeySchedule.ActiveSigningCall.fst) | The one-query simulation preserves the expected value of any continuation test, given a normalized nonce sampler, the corresponding signing law, and the per-call failed/successful draw law. On RNG failure discard the oracle reply; a successful draw can still yield a failed signature. This is a local law, not the credential-selection reduction. |
| [`ActiveAppInstall.fresh`, `persistent`](Atlas.KeySchedule.ActiveAppInstall.fst) | Matching observations address the same directional CAT/SAT outputs. In the ideal functionality a fresh install has the stated sampling law (including collision abort mass); an installed output survives later adaptive operations. This is not indistinguishability from native application-key installation. |

[Regression lemmas](Atlas.KeySchedule.ActiveScenarios.fst) cover failed native
checks, injected/partially consumed bytes, concurrent monitoring, withholding,
later production and tag replay. The byte fixture is a transport test, not a
simulation of TLS. Local suffix theorems do not assert that every accepting
driver execution has already been factored into those receipts.

**Authentication bound for the sampled experiment.**
[`ActivePairNativeSecurity.authentication`](Atlas.KeySchedule.ActivePairNativeSecurity.fst)
bounds `N.experiments ... N.Authentication`, not just a suffix starting at a
successful handshake. For `P = actions * (actions - 1) / 2`, its bound is

```
expected credential reduction cost + SHA-256 collision finder success
  + P * cost(q) + 2 * P * 2^-256
```

`cost(q)` is the Finished-label and online MAC loss plus the D-pattern,
real-to-ideal schedule, and endpoint reduction costs. The same bounds must
hold for the actual Core programs selected at startup. `pair` treats a stop,
refusal, or drive without a client start at the guessed position as zero
charge; it does not condition on a successful draw. The theorem averages over
provisioning, the attacker's independent coins, and all ordered guesses.
There is no unbounded `picked` term left.

This is conditional on the classical client profile and the kernel laws in
`configured`, `phases`, and `native_initial`. In particular, the startup
cursor must have the named initial configuration and empty **endpoint-local**
buffers; the attacker's pending input need not be empty. The actual client
and server dispatchers and directory credentials must realize the same
provisioning as the reduction. These are implementation obligations, not
restrictions on which actions the adversary may take. The theorem does not
yet establish authentication of the Pulse binary, application-key secrecy,
or application-record security.

[`ActiveSessionNames.step`](Atlas.KeySchedule.ActiveSessionNames.fst)
carries any endpoint-local invariant established by the named initializer
and preserved by running drives. A stopped endpoint need not preserve it;
feed, refusal and disclosure do not replace a live endpoint's local state.
[`ActiveNamedConfiguration.at_server`](Atlas.KeySchedule.ActiveNamedConfiguration.fst)
uses the projected signing-step contract to propagate the **actual initial
configuration**. Directory identity therefore needs checking at server
initialization, not at every later scheduler guess. This argument does not
identify two certificates merely because they have the same signing point.

[`ActiveEndpointInitialization.allocation`, `profile`](Atlas.KeySchedule.ActiveEndpointInitialization.fst)
construct public initializers for the credential reduction. For each
provisioned P-256 leaf that fits the server's certificate buffer, the
buffered server initializer equals the one using Pulse's
`Repr.server_initial_state`. Client trust remains an explicit certification
assumption at the configured hostname, anchors and validation time.
[`ActiveEndpointStartup.selected`](Atlas.KeySchedule.ActiveEndpointStartup.fst)
constructs the classical client startup branch of a total kernel. It handles
arbitrary offered input and all sampled failures and refines the native
startup receipt. `server_initial` selects the native server startup for a
provisioned leaf that fits the certificate buffer, with positive tick and
work budgets. It advances the server cursor without consuming any offered
bytes, signing, or emitting a record; the successor remains synchronized.
`server_waiting` handles the subsequent no-action probe when waiting for
ClientHello: it switches from `Tick n` to `Read n`, leaving the FIFO,
read-ahead and wire history unchanged. The read itself and the remaining
branches still use a supplied dispatcher in that kernel.
[`ActiveEndpointHelloIngress.from_initializer`, `scheduled`](Atlas.KeySchedule.ActiveEndpointHelloIngress.fst)
compose it with a concrete ClientHello read dispatcher. From a provisioned
server with more than one tick, the first two positive-work drives leave
offered input untouched, and the third runs the buffered reader. `scheduled`
identifies its law with `ActiveHandshake.step` on an arbitrary live waiting
server in a concurrent world. Only the offered FIFO prefix is read, unread
bytes stay buffered, and rejection and exhaustion are included. The reader
has a separate read fuel and width schedule. Its bounded decoder and
canonical transcript encoding have specification instances; this does not
assume attacker bytes are well-formed or prove later server flights.
[`ActiveServerRefreshRefusal.ingress`, `native`](Atlas.KeySchedule.ActiveServerRefreshRefusal.fst)
cover a decoded ClientHello with no supported cipher suite, or no compatible
signature scheme for the provisioned P-256 identity. If a tick remains,
[`ActiveEndpointHelloIngress.refused_refresh`](Atlas.KeySchedule.ActiveEndpointHelloIngress.fst)
runs the native refresh decision in the scheduler: it attempts the 128-byte
draw **before** rejecting selection, records whether the RNG succeeded,
and consumes no additional input. Exhaustion at the read does not invent
another draw.
[`ActiveEndpointClassicalFlight.ingress`, `scheduled`](Atlas.KeySchedule.ActiveEndpointClassicalFlight.fst)
connect the complementary compatible classical branch to the same buffered
read and actual `Drive`. The registered server configuration supplies its
supported suites, groups and signing scheme. The branch implements both
X25519 and P-256, including missing or rejected peer shares. It preserves
RNG failure, the sentinel check, lack of send room, and short writes: the
public output is the written prefix even when the connection state records
the full ServerHello. [`ActiveClassicalFlight.support`](Atlas.KeySchedule.ActiveClassicalFlight.fst)
proves the normalized draw law produces native receipts on the enabled
endpoint. The finite tables realize bounded cryptographic and encoding
functions, not per-session traces.

The classical restriction is on the target client, not on ClientHellos
delivered to other servers. [`ActiveHybridServerFlight`](Atlas.KeySchedule.ActiveHybridServerFlight.fst)
implements a selected X25519MLKEM768 ServerHello in the composed kernel.
For each 128-byte draw or RNG failure, `native` identifies the entire
buffered quantum with `ActiveMixedRefresh.issue`, including rejection,
the sentinel, and short writes. This is a correspondence result for a
non-target server operation, not a hybrid key-secrecy assumption.
[`ActiveClassicalPreplay`](Atlas.KeySchedule.ActiveClassicalPreplay.fst)
uses the sampled law for either selected flight; the incompatible-offer
branch keeps the connection unchanged. `from_allocation` follows a registered
server through start, probe, and its first read on arbitrary FIFO bytes. If
that read enters `HsClientHelloReceived` and the session remains live, the
next drive satisfies the preplay reduction's dispatch condition. The histories,
bytes, capacities, and positive work budgets of the four drives are independent;
no honest-client forwarding or consecutive global scheduling is required.
`first_refresh` lifts this result to a live server's first refresh in an
arbitrarily interleaved history. The server may have made several reads
before reaching this point; “first” concerns only this session ID.
[`ActiveRefreshOnce`](Atlas.KeySchedule.ActiveRefreshOnce.fst) proves that
every continuing classical or hybrid refresh installs a server selection.
Once installed, it survives every valid native server step, and none of those
steps can produce another ServerHello flight.

For a budget of `a` scheduler actions, put `P = a*(a-1)/2`.
[`ActiveClassicalPreplay.security`](Atlas.KeySchedule.ActiveClassicalPreplay.fst)
bounds the server prediction alarm by `P * 2^-256` under its guarded native
signing projection. [`ActiveClassicalStartupBound.security`](Atlas.KeySchedule.ActiveClassicalStartupBound.fst)
bounds the client startup prediction alarm by the same amount. These are
separate bounds on the interleaved experiment, not an independence claim.

[`ActiveClassicalFirstReport.authentication`](Atlas.KeySchedule.ActiveClassicalFirstReport.fst)
equates authentication failure with the sum of three disjoint first-report
probabilities: signature forgery, transcript collision, and fresh Finished.
The client projection follows each allocated session, including reads of
attacker-chosen bytes; it does not assume every fabricated local state is
reachable. [`ActiveClassicalServerProjection.projection`](Atlas.KeySchedule.ActiveClassicalServerProjection.fst)
derives the corresponding signing projection for the composed server dispatcher
from the residual server dispatcher. It covers arbitrary ClientHello input,
refresh refusal, classical and hybrid server flights, signing and Finished
production; routing by leaf preserves the installed credential even with aliases.

For fixed provisioning and strategy,
[`ActiveClassicalAuthentication.authentication`](Atlas.KeySchedule.ActiveClassicalAuthentication.fst)
bounds failure by the sum of the credential primitive costs, the probability
of reporting a valid hash collision, `P * Hit.picked` and `2 * P * 2^-256`.
`Hit.picked` is the fresh-Finished probability for a guessed ordered action
pair on the actual traces, **not yet a primitive advantage**. The lemma assumes
guarded contracts on the residual dispatcher for both roles, endpoint setup,
and the signing audit and public credential interpreter laws. It does not
establish those laws for a concrete tail or sample the provisioning.

[`ActiveClassicalSampled.sampled`](Atlas.KeySchedule.ActiveClassicalSampled.fst)
lifts that bound to `ActiveHandshake.experiments Authentication`: sample
provisioning first, then independent attacker coins, and average the four
costs over those draws. The strategy sees only the public setup and its
coins. `provision_endpoint` constructs an admissible sample at the native
transcript limit without assuming an audit or interpreter law for the whole
kernel. It still needs the native projection and interpreter of the residual
tail, including a public client drive that matches the residual client's law.

[`ActiveSigningInterpreter.selected_drive`](Atlas.KeySchedule.ActiveSigningInterpreter.fst)
discharges the interpreter equality at a selected server CertificateVerify
signing step. The program finds the credential slot by leaf in the public
directory, makes one signing query, and resumes on the RNG flag and optional
signature, not the signing nonce. The equality covers RNG failure and aliases.
[`ActiveEndpointInterpreter.law` and `audit`](Atlas.KeySchedule.ActiveEndpointInterpreter.fst)
compose that branch with native startup, arbitrary ClientHello input, classical
and hybrid refresh, protected writes and the client dispatcher. The interpreter
uses public leaf membership for refresh; no private credential directory is
passed to the simulated refresh computation. This does not reduce `Hit.picked`
or establish secrecy of a hybrid target.

[`ActiveInstallLaw.kernel`, `flight`, `scheduled`](Atlas.KeySchedule.ActiveInstallLaw.fst)
extend that dispatcher with native server traffic-key installations. The
installed secret is derived from the scheduled epoch, direction, negotiated
algorithm and current transcript; the tick consumes neither input nor
randomness. `after_flight` shows that a continuing ServerHello from an empty
writer slot enters the writer-install branch within its transcript bound;
short writes and exhausted ticks do not count as continuing. After
installing the handshake writer, a server with another
tick and no reader installed selects the handshake reader next. The table
bound is a coverage obligation: longer transcripts still run the supplied
dispatcher, not a new attacker refusal.
[`ActiveExtensionsLaw.scheduled`, `after_reader`](Atlas.KeySchedule.ActiveExtensionsLaw.fst)
and [`ActiveCertificateLaw.scheduled`, `after_extensions`](Atlas.KeySchedule.ActiveCertificateLaw.fst)
cover the next two protected writes: EncryptedExtensions uses handshake
sequence zero, and Certificate uses sequence one and the configured chain.
Both distinguish the full record committed locally from the prefix delivered
under the current write quota. A continuing EncryptedExtensions write selects
Certificate if its native transcript-room check passes.
[`ActiveSigningLaw.after_certificate`, `scheduled`, `native`](Atlas.KeySchedule.ActiveSigningLaw.fst)
connect a continuing Certificate write to the selected P-256 signer when
the provisioned credential matches the negotiated selection and the transcript
is within the input table bound. The signing tick samples one 32-byte draw
with failure probability determined by public RNG history. Both draw failure
and a failed signature after a successful draw count as one attempt; neither
emits a wire record. On signer-ready states the resulting distribution agrees
with the audited buffered signer for every continuation test.
[`ActiveCertificateVerifyLaw.after_signing`, `scheduled`, `produce`](Atlas.KeySchedule.ActiveCertificateVerifyLaw.fst)
distinguish generation from transmission: a continuing signing draw on the
sequence-two writer selects CertificateVerify when its actual signature fits
the transcript gate. The write encrypts that signature and commits the
serialized message to the transcript. If the write continues and another
36 transcript bytes fit, the next native Finished receipt records the
production milestone even when its 58-byte record is only partly written.
[`ActiveProductionLaw.scheduled`, `after_production`](Atlas.KeySchedule.ActiveProductionLaw.fst)
implement that receipt as a total scheduler branch. The encrypted Finished
is computed from the current server handshake traffic secret and transcript;
the production observation, if the profile matches, uses both actual shares
and both epochs' derived secrets. [`ActiveHelloBuffers.reachable`](Atlas.KeySchedule.ActiveHelloBuffers.fst)
proves that the Hello bytes used for those derivations are the canonical
encodings of the stored messages, for every reachable connection. This is
not an extra assumption on the network. A continuing production with a
master secret and an empty server application slot selects the application
writer installation next. [`ActiveServerFlightLaw.production`](Atlas.KeySchedule.ActiveServerFlightLaw.fst)
routes the shared flight dispatcher by the configured leaf; aliases for a
provisioned point use the same signing slot. This covers producing a
Finished, not proving that a concurrent acceptance matches it. Hybrid
first flights and the full joint scheduler law remain open.
[`ActiveNativeStartupInstance.initialized`](Atlas.KeySchedule.ActiveNativeStartupInstance.fst)
discharges the named-client initialization premise of `ActivePairNativeSecurity`
for this kernel. Under the stated trust and projection hypotheses it also gives
the named credential directory, signing profile, and empty initial client start;
it does not establish the contracts for the supplied dispatcher.
[`ActiveClientOnce.stable`](Atlas.KeySchedule.ActiveClientOnce.fst)
proves that after a live client leaves its initializer with a stored start,
no later supported client quantum can clear that start.

[`ActiveClientOfferLaw.dispatch`](Atlas.KeySchedule.ActiveClientOfferLaw.fst)
discharges the offer-dispatch premise for a configured client. In particular,
when the local network buffer is too small to build ClientHello, the driver
can read *before* emitting an offer. This is distinct from the attacker's
write quota, which may deliver only a prefix of an already committed offer.
[`ActiveClientPeerLaw.native`](Atlas.KeySchedule.ActiveClientPeerLaw.fst)
identifies the entire buffered read receipt, including FIFO consumption,
read-ahead and failure state, for arbitrary input bytes. Neither lemma
assumes the server speaks first or that the attacker forwards a valid Hello.
[`ActiveClientDerivationLaw.native`](Atlas.KeySchedule.ActiveClientDerivationLaw.fst)
identifies the next classical DH operation on selected client ticks: it uses
the negotiated group's private key and peer share, drains after a successful
derivation, and stops without output if there is no shared secret. This is
a local transition law, not a secrecy assumption about a peer-chosen share.

[`ActiveClientSetupLaw`](Atlas.KeySchedule.ActiveClientSetupLaw.fst) connects
the offer, DH, and key installs to the client setup machine. On the selected
authentication ticks, the native client validates the configured certificate
chain, checks P-256 CertificateVerify with the validated leaf, and checks
the server Finished tag. A bad Finished produces no acceptance; success
outside the target profile records `VerifiedOutsideProfile`, not target
authentication. [`ActiveClientCheckProjection.implements`](Atlas.KeySchedule.ActiveClientCheckProjection.fst)
proves that installing the four key slots and adding these three checks
preserves the guarded client contract of a supplied tail. It does not prove
that the tail implements the remaining protected reads.
[`ActiveClassicalEndpoints.production`, `acceptance`, and `first_finished`](Atlas.KeySchedule.ActiveClassicalEndpoints.fst)
hold for the **same** composed kernel. On a selected Finished drive, an
existing first cut is unchanged; otherwise the native check's milestone,
if any, records the actual post-state, keys, observation, and **strict**
prior history. This locates where to prove earlier honest production; it
does not itself supply a producer. The kernel is for the classical client
configuration, not the shipped hybrid-enabled default.

The same kernel also has first-cut equations for **atomic** server Finished
verification, where there is no subsequent local verification tick:
[`first_drain` and `first_read`](Atlas.KeySchedule.ActiveClassicalEndpoints.fst).
For a selected drain, [`ActiveClientProtectedDrain`](Atlas.KeySchedule.ActiveClientProtectedDrain.fst)
matches the native cursor, connection, and milestones. A blocked or incomplete
tail stays buffered. Delivering Certificate or CertificateVerify does not
advance the record sequence a second time. Delivering Finished installs the
application reader at sequence zero using the transcript **through** Finished.

For a selected read, [`ActiveProtectedRecordStep.step`](Atlas.KeySchedule.ActiveProtectedRecordStep.fst)
matches the native record decision and intermediate connection on arbitrary
FIFO bytes, including malformed records, direct messages, buffering, and
coalesced heads. `network` then composes that decision with the native drain.
`handles` states the dispatch condition: the direct handler
handled the read (exhausted FIFO or direct Finished), the intermediate state is
inside the bounded drain domain, or it has failed. In these cases the read
quantum matches the native physical history, retained bytes, cursor, and first
acceptance report. [`ActiveProtectedReadCoverage.all_inputs`](Atlas.KeySchedule.ActiveProtectedReadCoverage.fst)
discharges that condition for **every** offered byte string when the transcript
table bound is at least `max_transcript_len + 36`. Thus `protected_read`
identifies the composed drive and first cut without assuming that the handler
returns `Some`. It still requires a selected, readable client and the stated
drive budgets. The kernel also implements the waiting probes after
EncryptedExtensions, certificate validation, and CertificateVerify verification.
`derivation_preserves` extends guarded client projection through DH derivation
when the tail satisfies the guarded contract and the X25519 functions realize
the native operations. Other drives still go to the supplied tail; none are
assumed to be refusals. These first-cut equations are not yet an authentication bound.

**Which local states must project?** An unconditional reachable-postcondition
on *every* drive was too strong. [`ActiveProjectionDomain.unrestricted`](Atlas.KeySchedule.ActiveProjectionDomain.fst)
gives a counterexample: change the initial client's model to `HsStarted`
but leave its event log empty. No normalized drive can both respect the
journal and return a reachable successor. This is not an attack: allocation
does not produce that state. The lock proof now needs post-state consistency
only on changes and milestone reports; a silent stutter inherits what was
already known. [`ActiveInitializedProjection`](Atlas.KeySchedule.ActiveInitializedProjection.fst)
also gives a guarded alternative: first drive from the initializer, subsequent
drives from the same session's last result. Its continuation lemma needs
the invariant on occupied slots and the projected prefix, **not** evidence
that a reduction's substituted random draw was in the real sampler's support.
[`ActivePairEarlyPeer`](Atlas.KeySchedule.ActivePairEarlyPeer.fst) uses this
history-scoped interface. Other reductions still require whole-kernel laws.
Neither repair restricts the scheduler's choices.

[`ActiveRecordSendLog`](Atlas.KeySchedule.ActiveRecordSendLog.fst) constructs
the honest send log at local commitment rather than transport delivery.
Refusal leaves it unchanged. A matching open decodes to the logged plaintext;
a successful nonmatching open is fresh. Separately,
[`ActiveRecordIntegrityGame.security`](Atlas.KeySchedule.ActiveRecordIntegrityGame.fst)
bounds the probability of **any** fresh successful open in a one-key
adaptive AEAD game by `fuel * eps`, where `eps` bounds each indexed
single-forgery, seal-only adversary. The key and IV are sampled independently
of the attacker's tape, the IV may be public, and repeated seal nonces are
refused. The reduction simulates replays from the exact nonce/AAD/ciphertext
log and rejects other opens until it submits its candidate.
[`ActiveRecordIntegrityOracle.security`](Atlas.KeySchedule.ActiveRecordIntegrityOracle.fst)
constructs the bounded SSProve oracle code: its only import is sealing;
the challenger keeps its own log, aborts on nonce reuse, and independently
checks freshness and decryption at submission.
[`ActiveRecordIntegrityCommit`](Atlas.KeySchedule.ActiveRecordIntegrityCommit.fst)
identifies one native data or close-notify commitment with one call to that
handler, including equality of the resulting logs. A fresh accepted native
open then satisfies the challenger's win predicate. These local identities
do not yet embed the two directional TLS record drivers into the adaptive
game or address confidentiality.

**Application-key reduction.** [`ActiveAppNomination.exact`](Atlas.KeySchedule.ActiveAppNomination.fst)
proves equality of the *signed distinguishing gaps*: in the two
authentication-filtered games, a nomination with no eligible first keys
produces the same answer on both sides. Such nominations can be scored as
false without conditioning on eligibility or paying a guessing loss. This
does not assert that either game's individual win probability is unchanged.
The attacker still nominates after seeing its full terminal public history.
[`ActiveAppNominatedPair.origin`, `real`](Atlas.KeySchedule.ActiveAppNominatedPair.fst)
identify the real nominated pair with the application outputs of a matching
strictly earlier server production. The witness splits the trace at first
client verification and leaves the entire later suffix intact. Reading the
pair from this chronology gives exactly the real nominated game's win
probability; this is a real-game equality, not a random-key hybrid.
`ActivePairNativeSecurity.application_budget` charges authentication once;
the remaining loss is distinguishing the **joint** real CAT/SAT outputs
from independent random outputs on those eligible nominations. Bounding
that loss cryptographically is open.

[`ActiveAppFreshPair.fresh`, `random_answer`](Atlas.KeySchedule.ActiveAppFreshPair.fst)
compare two fresh CAT/SAT installations in the ideal output functionality
to the terminal test on independent 32-byte keys. The missing mass is at
most the sum of the two directional prior log lengths times `2^-256`.
Equal keys across directions are allowed. An installed pair is not a fresh
pair: repeating both requests preserves the previously issued values.

[`ActiveAppAddressTest.challenge`](Atlas.KeySchedule.ActiveAppAddressTest.fst)
charges collisions at **first issuance**, not at every nomination. Start
from an output-functionality store with both addresses absent, issue CAT
and SAT there, then run an adaptive continuation in the collision-forgetting
slot model. It may reissue either address or read other handles. If it
does not read either protected address, testing the stored pair on a
matching terminal nomination differs from testing independent bytes by at
most the two prior-log collision costs. The tester uses the nominee's
actual public history. The proof exchanges the two draws with the entire
continuation; it does not assume the final history was fixed at issuance.

[`ActiveAppSuffixLoss.application`](Atlas.KeySchedule.ActiveAppSuffixLoss.fst)
compares the stored pair and an independently drawn pair **with the same
collision-checking functionality on both sides**. Starting with a mapped
honest master secret and both addresses absent, it runs the checked CAT/SAT
commands on the transcript through server Finished, followed by an adaptive
Core continuation. A failed first or second expansion is included, not retried.
[`ActivePairSimulatorIssuance.application`](Atlas.KeySchedule.ActivePairSimulatorIssuance.fst)
identifies the actual two `Fresh` calls on the successful branch.
[`ActiveAppSimulatorFrame.reduce`](Atlas.KeySchedule.ActiveAppSimulatorFrame.fst)
shows that it suffices for the *Core program* not to request either protected
output before its terminal test: the simulator can issue outputs or read a
binder but cannot read CAT or SAT. This is a proof obligation on the reduction,
not a restriction on the network adversary.

The two-sided bound charges the two prior log lengths times `2^-256` plus
the expected **suffix mass difference** between the slot model and the
functionality, averaged over the successful first issuances. This last
term is not proved negligible: a `Supply` of a previously used value to
a different handle in the same log can deliberately cause an abort.

[`ActiveAppGuardedTest.application`](Atlas.KeySchedule.ActiveAppGuardedTest.fst)
removes that residual term for the same two checked commands. If the initial
CAT and SAT logs have `L` entries in total and the continuation makes at most
`q` Core calls on any path, the absolute gap between the two test probabilities
is at most **`(L + 8*q) * 2^-256`**. The reference execution reserves the two
addresses but retains all other collision checks. A deliberate collision
between unrelated entries therefore aborts both games. Only a match against
a hidden key in its own direction is charged; exchanging the two draws with
the reference run permits adaptive guesses without conditioning on success.
[`ActiveAppQueryCost.reduce`](Atlas.KeySchedule.ActiveAppQueryCost.fst)
derives the factor eight for the concrete simulator, including transcript
checks. `q` is a Core query budget, not a count of native scheduler actions.
This theorem requires both nominated addresses to be absent before the two
commands; it does not assume that an arbitrary concurrent prefix has this property.

[`ActiveAppFirstIssue.exact`](Atlas.KeySchedule.ActiveAppFirstIssue.fst)
instead runs an arbitrary adaptive program until its **first write to either
address**, regardless of the session issuing it. Resuming the saved request
and continuation gives the original distribution, including aborts. Other
sessions may issue CAT/SAT at different addresses before this cut. Neither
protected address is present at the cut if both were absent at entry.
[`ActiveAppChosenOrigin.origin`](Atlas.KeySchedule.ActiveAppChosenOrigin.fst)
proves that first `Chosen` writes and runs with no protected write score
zero for the honest-pair store test; this does not declare native mixed-origin
nominations ineligible.
[`ActiveAppOriginBound.core`](Atlas.KeySchedule.ActiveAppOriginBound.fst)
bounds the absolute gap from an empty output store by `8*q*2^-256` plus
the **unconditional probability** of an unresolved first-write pattern.
An immediate failed continuation or a first CAT `Fresh` followed by SAT
`Fresh` is not unresolved. Reverse-order or separated honest writes can
still incur this term. The same budget pays for the prefix and suffix;
there is no guess of the first issuing session. Relating native nominations
to this test and bounding the residual for the native reduction remain open.
[`ActiveAppOrderedIssue.bound`](Atlas.KeySchedule.ActiveAppOrderedIssue.fst)
eliminates the residual for programs whose first honest write is ordered.
Its `application` lemma proves the ordering step for the checked CAT/SAT
commands: a distinct legal pair is disjoint in both directions.
[`ActivePairSimulatorIssuance.application_origin`](Atlas.KeySchedule.ActivePairSimulatorIssuance.fst)
computes those requests for **either** mapped master-row origin: `Fresh`
for an honest row, `Chosen` with the actual derived bytes otherwise. One
direction can issue before the other derivation fails. Classifying a chosen
first write in the output-store test does not show that a native nominee
has honest origin. `ActiveAppFirstIssue.disjoint_prefix` proves that other
Core writes preserve vacancy of this pair, even when they write other
CAT/SAT addresses. This does
not establish ordering for every program generated by the native scheduler.

[`ActiveAppIssuancePrefix.at_application`](Atlas.KeySchedule.ActiveAppIssuancePrefix.fst)
proves that the seven preceding commands of the no-PSK plan preserve
coherence and absence of the pair, including from the empty output store.
[`ActiveAppMasterPrefix.private_prefix`, `handshake_outputs`](Atlas.KeySchedule.ActiveAppMasterPrefix.fst)
establish both honest private rows from the combined-DH initial state and
preserve the mapped master secret across the checked handshake-output
commands on normal returns. Neither local prefix theorem proves freshness
or master-secret provenance for arbitrary concurrent application issuances.

[`ActiveAppPlanGame.schedule`](Atlas.KeySchedule.ActiveAppPlanGame.fst)
runs **all nine commands** from the combined-DH initial component state.
It derives the honest handshake and master rows internally and proves the
same `(L + 8*q) * 2^-256` two-sided bound. Here `L` counts CAT/SAT entries
before the private prefix and `q` bounds the Core continuation **after**
the nine commands. Both nominated addresses must initially be absent and
the continuation must not read them. The two games run the same checked
program; they differ only in the keys supplied to the terminal store test.
Neither side conditions on successful derivation or issuance.

[`ActiveAppAcceptanceIndex.sampled`](Atlas.KeySchedule.ActiveAppAcceptanceIndex.fst)
partitions each filtered native key experiment by the action at which the
finally nominated client **first accepted**. The sum of the contributions
is exact after sampling provisioning, attacker coins, the full chronology,
and terminal nomination. The ordinal is not given to the attacker, and it
is not the time the keys were first issued. Later disclosure and refusal
stay in the history seen by the distinguisher.
[`ActivePairNativeSecurity.indexed_application_budget`](Atlas.KeySchedule.ActivePairNativeSecurity.fst)
therefore charges authentication once plus the sum of the per-action gaps.
Those gaps remain obligations: the partition does not identify a native
concurrent run with the local nine-command Core experiment.

[`ActiveAppAcceptanceCut.experiment`](Atlas.KeySchedule.ActiveAppAcceptanceCut.fst)
freezes the eligible candidate just after its acceptance action, without
freezing the public log or moving the attacker's nomination. For each such
ordinal `j`, [`ActiveAppReportCut.partition`, `experiment`](Atlas.KeySchedule.ActiveAppReportCut.fst)
split its mass exactly over `t < j` and resume the actual scheduler just
after action `t`. What is saved there is a deduplicated list of newly
reported address pairs, **not** the future target. Both roles and all SIDs
are searched, and a tick can report multiple pairs. `online_pairs` gives
an exact sum of singleton-address tests at this same cut, so each summand
resumes with one fixed pair without guessing the terminal SID or assuming
a tick reports just one event. The strict inequality
uses the earlier matching production. A first milestone report is not a
first simulator write; a partial expansion need not report either address.

[`ActiveAppReportStore.fixed_bound`](Atlas.KeySchedule.ActiveAppReportStore.fst)
connects a singleton summand to the ordered output-program theorem. A joint
law must have the resumed native execution (including terminal nomination)
and the surviving checked program as its two marginals. Off the marked bad
event, the terminal state and nominee agree, and a matching eligible
nominee's two self-sourced honest store rows decode to its actual keys.
An ineligible nomination needs no such rows. The resulting two-sided
gap is `(initial output-log size + output-query budget) * 2^-256`
plus twice the probability of mismatch. Missing simulator mass is
represented explicitly; this lemma neither constructs the joint law for
the concurrent dispatcher nor asserts that its mismatch probability is small.

For the downstream record experiment,
[`ActiveRecordNonce.injective`, `seal_step`](Atlas.KeySchedule.ActiveRecordNonce.fst)
prove that, for one installed 12-byte IV, distinct 64-bit sequence numbers
give distinct values of the actual `TLS13.Crypto.Spec.tls13_record_nonce`.
The proof recovers all eight sequence bytes after cancelling the IV. A
successful application seal below the native exhaustion limit advances the
sequence and cannot reuse an earlier nonce in that direction and epoch.
This is a nonce premise for AEAD security, not a bound on accepted
forgeries or a claim that a partial write delivered a complete record.

[`ActiveRecordKeys.security`, `joint_security`](Atlas.KeySchedule.ActiveRecordKeys.fst)
reduce distinguishing the actual TLS record key and IV derived from an
independent epoch-zero traffic secret to two HMAC-SHA256 PRF queries:
the `key` and `iv` label encodings are distinct, and the outputs are
truncated to the suite key length and 12 bytes, respectively. Independent
client and server secrets cost two such advantages for a joint test, not
four queries to a single shared PRF key.
[`ActiveRecordNomination.security`](Atlas.KeySchedule.ActiveRecordNomination.fst)
composes this with `meets_budget`: for a fixed negotiated algorithm, the
gap for testing the nominated session's two directional key/IV pairs is
at most the joint traffic-secret bound plus the two PRF advantages.
Setup, attacker coins, the full public log, terminal SID nomination, and
the `None` answer are preserved. This does not discharge `meets_budget`
for the native endpoints, or replace a record seal/open security game.

[`ActiveRecordCommit`](Atlas.KeySchedule.ActiveRecordCommit.fst) identifies
where that derived material becomes active in the Pulse connection model:
the role-specific install resets the selected direction to sequence zero,
except for the client writer, which switches only at the ClientFinished
commit. `advances` counts successful local application-data and close-notify
sends across any number of refused calls; `next_nonce` proves non-reuse for
the next such seal in the same epoch. These are the post-states of
`LocalSend.try_send_application_data` and `try_send_close_notify`. They
describe producing bytes into the output buffer, not transport delivery.
`wire_image` identifies their parsed ciphertext with the actual AEAD seal
under the pre-commit key, sequence-derived nonce and header AAD.
On the receiving side, [`ActiveRecordOpening.origin`](Atlas.KeySchedule.ActiveRecordOpening.fst)
shows that a canonical accepted protected message either decodes the inner
plaintext of an earlier authenticated encryption in the supplied directional
log, or opens successfully on a previously unlogged `(nonce, AAD, ciphertext)`
tuple. `consumed` shows why a second delivery after a data or close-notify
commit uses a different nonce. The log must still be built from the online
sender and the fresh-open event bounded in the AEAD experiment.

[`ActiveAppOutputChallenge.sampled`](Atlas.KeySchedule.ActiveAppOutputChallenge.fst)
also averages the terminal comparison over provisioning and attacker coins.
Its store is a parameter, and its unit charge for a nonfresh nomination
is **not** a secrecy bound for the scheduler.

On the real side, [`ActiveAppCoreTest.matched`](Atlas.KeySchedule.ActiveAppCoreTest.fst)
executes the nine checked Core schedule commands and two output reads
from the DH state of the two matching local seeds. For a nominated server
observation and bounded transcripts its win probability equals that of
the actual randomized real-key test. This is a **local equality**: it does
not supply the matched seeds to a reduction, prove when a concurrent
execution first installed the addresses, or account for intervening calls.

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

[`ActiveClientProvisioning.sampled`](Atlas.KeySchedule.ActiveClientProvisioning.fst)
likewise moves the client's name-binding premise from each accepting cut to
directory initialization. Every valid native client step preserves the
configuration, including rejected reads and terminal writes. Thus at first
acceptance the intended point and trust configuration come from the same
initial directory lookup; aliases need not have equal certificate bytes.
This derives the credential needed for the three-way classification. It
does not establish that a particular trust store binds a name, generate
server steps, or discharge the signing-source premise.
In particular, `binds_name` quantifies over *all* accepted chains, not
just chains a bounded adversary can obtain. Keeping a CA key secret does
not prove that predicate: a second valid leaf for the same name with a
different point would contradict it. An instantiation using ordinary CA
issuance instead of unique-point trust needs a separate bound for accepting
an unauthorized leaf, not just a CertificateVerify bound.

[`ActiveSigningSource.sampled`](Atlas.KeySchedule.ActiveSigningSource.fst)
removes the remaining *trace-wide* server premises from the classification.
The local contract is that a drive under the installed source projects the
attempts and milestones of one native step, and that a running successor
preserves the configuration and has completed its write. Starting at the
actual directory lookup, the proof retains one source for every drive of
that SID; ledger membership at a strict prefix picks out such a session
even if it has since terminated. The proof does not select the source by
point alone. `provision` constructs the signer from the directory credential
when the native initial configuration installs its certificate.
[`ActiveServerStart.generates`](Atlas.KeySchedule.ActiveServerStart.fst)
discharges the local contract at an enabled server start, not at every phase.
This is still classification in the support of the experiment; it neither
constructs the full kernel nor bounds the probability of its three cases.

**Cofactor-equivalent DH inputs.** [`X25519Cofactor.exact`](Atlas.KeySchedule.X25519Cofactor.fsti)
gives an address computed using two X25519 calls with the same public
constant seed. On the classified curve inputs of `X25519CurveGuard`, two
addresses are equal **if and only if** their native DH results (including
rejection) are equal under any one fixed local seed. To see why, the
constant clamps to `n = 5q - 1`: it kills the cofactor, and `n² = 1 mod q`
fixes the surviving prime-order component. For the converse, an inverse
scalar recovers a projected coordinate from the shared coordinate. This
inverse is used only in the proof, not by the address calculation.
Generated public keys are fixed; [`ActiveSelectedPair.combine_cofactor`](Atlas.KeySchedule.ActiveSelectedPair.fst)
therefore handles a projected peer in a generated exponent slot even after
a same-public-key replacement. The original wire bytes remain signed and
hashed. [`ActiveSelectedPair.chosen_overwrite`](Atlas.KeySchedule.ActiveSelectedPair.fst)
also permits replacement when the reduced peer address represents any
multiple of the base point, without requiring a generated peer or a
peer exponent in the table. There is no corresponding theorem here for twist inputs, unrelated
local exponents, or a shared-value collision between arbitrary pairs.

**First application-key hop.** [`ActiveKeyAuthenticationHop.budget`](Atlas.KeySchedule.ActiveKeyAuthenticationHop.fst)
charges authentication failure once, after averaging over credential setup
and the adversary's random tape. Both modified games run the entire original
interaction, including later disclosures; only the terminal result is set to
false on a bad world. Each win probability can only decrease, by at most
the same authentication-failure probability. Thus an authentication bound
`a` and a gap `g` between the modified games imply `meets_budget a (a + g)`.
Neither bound is supplied by this hop.

**Finished from a fresh ideal server handshake traffic secret.**
[`ActiveFinishedInstall.security`](Atlas.KeySchedule.ActiveFinishedInstall.fst)
starts at `Fresh` followed by `Read` on one previously absent SHT handle in
the SSProve output functionality. For any continuation fixed before issuance,
given the derived record key and IV and making at most `q` online Finished
queries, the probability of a successful fresh verification is at most
`Adv_HMAC(3) + q * (Adv_HMAC(q+1) + 2^-256)`. `install` accounts for
collision aborts in the actual store distribution, without resampling or
conditioning. `matched` identifies the SHT address on a matching signed
prefix, and `repeated` proves that issuing and reading an already stored
honest SHT returns that value without redrawing. This is a single-handle
statement, not a per-session charge.

[`ActiveFirstIssuance.exact`, `fresh_at_cut`](Atlas.KeySchedule.ActiveFirstIssuance.fst)
split any adaptive ideal output-store program immediately **before** its first
issuance of a designated SHT handle. Reads and other handles' issuances run
normally. Resuming the suspended call gives the original distribution exactly,
including `Abort` and terminal `Win`. If the handle was initially absent it
is absent at every normal cut. The cut distinguishes an honest `Fresh`, a
`Chosen` value, and termination without issuance; only the first can start
the fresh-key argument. This does not select a handle retrospectively or
show that a native TLS continuation meets the Finished oracle restrictions.
[`ActivePrefixFinished.security`](Atlas.KeySchedule.ActivePrefixFinished.fst)
averages the honest-issuance bound over the prefix distribution without
conditioning. Its bounded Finished context may depend on the suspended
continuation and the state *before* issuance. The theorem scores only the
honest-issuance branch; it does not bound chosen issuance or native failure.

For a handle selected by the run, [`ActiveHandleAttribution.partition`](Atlas.KeySchedule.ActiveHandleAttribution.fst)
splits the original report probability by the handle's first issuance, without
adding a query. [`ActiveIssuanceIndex.security`](Atlas.KeySchedule.ActiveIssuanceIndex.fst)
charges an honest origin to the ordinal of its output-store call. The loss
factor is the bound on output-store calls, **not** the number of sessions.
Chosen and never-issued origins remain in the bound. For a mixed suffix,
[`ActiveRoutedInstall.routed`](Atlas.KeySchedule.ActiveRoutedInstall.fst)
proves the per-issuance comparison: other handles' operations and repeated
issuances are simulated locally; only Finished production and verification
consume the MAC budget. The suffix can use the target record key and IV but
cannot read the target SHT. The independent-slot simulation upper-bounds
success in the collision-aborting store; it is not a distributional equality.
Applying this to TLS still requires a causal interpreter and a native call bound.

[`ActiveReportHandle.identifies`, `prior_flight`](Atlas.KeySchedule.ActiveReportHandle.fst)
recover the native address from the journal entry at first client verification,
not from the final state of the drive. For a recorded cut with a justified
Finished report, the tag verifies under the Finished key derived from the
observed server handshake traffic secret, and its digest was not previously
produced under that key. An honest server flight in the strict prior history
names the same address (both public shares and the serialized hellos). This
identifies the native peer; it does not prove that the *first ideal-store
issuance* of the address is honest.

[`ActiveHelloReceipt.first_origin`](Atlas.KeySchedule.ActiveHelloReceipt.fst)
checks an endpoint's address before and after each sampled quantum. A change
from no address to an address yields at most one receipt. The first receipt
for the reported handle exists in the strict prior history, and `indexed`
identifies its zero-based scheduler ordinal. This is a native observation:
its first origin can be a client, and its ordinal is not an output-store call
count.

`ActiveHelloReceipt.report_alarm` proves that if this first receipt was a
client's, a server in the strict prior history produced a receipt for a
handle already seen **before that server action**. This ordering matters:
the earlier handle fixes a prediction for the server random without seeing
the next draw. [`ActiveRefreshReplay.sampled_alarm`](Atlas.KeySchedule.ActiveRefreshReplay.fst)
bounds the probability of a new alarm on a buffered ServerHello refresh at
history length `m` by `m * 2^-256`. It covers both refresh branches, RNG
failure, and short writes. Replay is allowed; no unique-share premise is
needed.

[`ActiveSchedulerLoss.security`](Atlas.KeySchedule.ActiveSchedulerLoss.fst)
sums a one-step bound of `m * point` over the adaptive scheduler, including
early stopping. For `a` allowed actions the bound is `a*(a-1)/2 * point`.
This theorem requires the one-step bound for **every** enabled or refused
action at a clean invariant state. [`ActiveRefreshReplay.scheduler`](Atlas.KeySchedule.ActiveRefreshReplay.fst)
instantiates the private repeat alarm on buffered endpoint chronologies.
It discharges quiet actions and **all client drives**, leaving the one-step
bound only for enabled server drives. `refresh` proves that bound on the
sampled mixed refresh law followed by the actual scheduler update.
[`ActiveGhostScore.agrees`](Atlas.KeySchedule.ActiveGhostScore.fst) relates
the private score to ordinary SSProve expectation on the same distribution;
no executable journal decoder or monitor is given to the adversary.
`ActiveHelloReceipt.terminal` carries the client-first report implication
from its strict cut to the terminal history.

[`ActiveReceiptFrame.nonflight`](Atlas.KeySchedule.ActiveReceiptFrame.fst)
proves that **every valid non-flight server action** preserves absence of
the handle, including network rejection, local failure and short writes.
[`ActivePreplay.security`](Atlas.KeySchedule.ActivePreplay.fst) therefore
needs only dispatch correspondence, not a probabilistic premise about a
server drive: on a reached server call the kernel either returns unchanged
state/valid non-flight transitions, or implements the mixed refresh law.
The native invocation fuel need not equal the scheduler's work reservation.

[`ActiveOriginBound.authentication`](Atlas.KeySchedule.ActiveOriginBound.fst)
bounds the actual fixed-setup authentication failure probability by the sum
of the signature and collision report probabilities, the probability of a
Finished report with a first server receipt and **no** repeat alarm, and
`a*(a-1)/2 * 2^-256`. It uses the projected client/server contracts and the
dispatch correspondence above. On the remaining Finished branch,
`ActiveHelloReceipt.matched_first` identifies the precise scheduler tick
of the matching honest flight, its endpoint states, fresh server material,
and absence of that address from **all** preceding native receipts. This is
not yet a statement about which exponent slots exist at that tick, or which
output-store calls the ideal interpreter has issued.

[`ActiveBufferedAuthentication.authentication`](Atlas.KeySchedule.ActiveBufferedAuthentication.fst)
combines this result with the credential and collision games on the **same**
sampled provisioning and independent attacker coins. Its bound is the expected
per-point credential cost, plus the collision finder's success probability,
plus the probability of the remaining Finished branch, plus the birthday loss
above. `application_budget` charges authentication once for the joint test of
the two unused application secrets; it still needs a secrecy bound for the
experiment filtered on authentication. Neither result assumes away malformed
input or conditions the distribution on the absence of a repeat.

The extra dispatch obligation on this setup is
[`ActivePreplay.refresh_phase`](Atlas.KeySchedule.ActivePreplay.fst).
`coverage` uses the installed signing source and the native non-flight frame
outside the ClientHello-received phase; `sampled_refresh` supplies the mixed
refresh distribution at the enabled phase. These are local laws, not a total
buffered kernel. The opposite ordering requires a separate argument:
[`ActiveClientPrediction.native`](Atlas.KeySchedule.ActiveClientPrediction.fst)
bounds the probability that a successful classical client start draws a nonce
already present in a server receipt. The server-first handle property alone
does not establish that the matching client exponent existed at refresh.

[`ActiveStartupOrigin.before_server`, `security`](Atlas.KeySchedule.ActiveStartupOrigin.fst)
give the ordering and probability arguments separately. On a chained native
chronology, take a client with a stored start and a server receipt carrying
that start's client random. If the reverse-prediction monitor is clear and
client initialization has no start, the **same client session** has a strictly
earlier successful `LocalStartHandshake` with that exact start and its native
draw history. `security` bounds the reverse-prediction alarm over the whole
adaptive schedule by `a*(a-1)/2 * 2^-256`, given native client action
correspondence and dispatch at startup-ready states. Server actions and all
non-startup client actions need no additional sampling law. This is a
separate loss from the server-repeat bound.

`ActiveBufferedAuthentication.ordered_authentication` removes both alarms
from the remaining Finished event on the same sampled trace. It charges at
most `a*(a-1) * 2^-256` in total for the two predictions, without assuming
they are independent. `ordered_application_budget` uses that bound once and
still requires the filtered application's distinguishing bound.

[`ActiveBufferedAuthentication.sampled_pair`](Atlas.KeySchedule.ActiveBufferedAuthentication.fst)
binds the remaining report to the accepting client's actual retained private
start, not just to some start producing the same ClientHello. On that sampled
history the client generated its X25519 exponent before the matching server
flight. [`ActiveExponentPrefix.at_flight`](Atlas.KeySchedule.ActiveExponentPrefix.fst)
replays the intervening exponent writes and identifies `Core.combine` at that
flight with an honest DH store write of the native shared value.

[`ActiveIssuanceFrontier.boundary`](Atlas.KeySchedule.ActiveIssuanceFrontier.fst)
gives the ideal SHT generation law at the first receipt, including the store's
collision stop. It relies on the output store having processed only issuances
authorized by receipts up to that point.
[`ActiveBufferedAuthentication.sampled_boundary`](Atlas.KeySchedule.ActiveBufferedAuthentication.fst)
locates such a flight on the sampled residual branch: before that tick the
report handle has no receipt and is fresh in **every** store tracking that
history. It is not a claim that the native trace was sampled with ideal keys.
[`ActiveExponentPrefix.later_issuance`](Atlas.KeySchedule.ActiveExponentPrefix.fst)
rules out an unresolved issuance **of this handle** on every continuation
after that flight: both public shares remain in exponent slots even after
overwrites. An unresolved issuance of a *different* handle still needs a
simulation; it is not an endpoint rejection.

[`ActiveAddressBook.authorized`, `quantum`, `matched`](Atlas.KeySchedule.ActiveAddressBook.fst)
cover a delay between learning the public address and deriving handshake
material. On chained, provisioned native actions, a populated address has
an earlier or current receipt for that handle. At the matching flight the
dispatcher issues `Fresh`; when peer provenance is unresolved it returns a
distinct result rather than issuing `Chosen` or treating the connection as
rejected. Processing a permitted continuation preserves both the receipt
invariant and agreement between the output store's key and log tables.
`suffix_bound` therefore needs no independently supplied replica of those
tables. It bounds a suffix *already expressed* using the hidden-key router.

[`ActiveReceiptOrdinal.suffix`](Atlas.KeySchedule.ActiveReceiptOrdinal.fst)
links this first issuance to the existing output-call audit: if the call
occurs at ordinal `i`, every later normal report of this handle in the
bounded audited program is attributed to `i`, even after repeated fresh or
chosen calls. `i` counts all output calls (including reads), not native
ticks. This proves attribution, not a bound on how often a native report
occurs. The missing step is still to interpret the entire adaptive run,
including unresolved peers and record-key/IV uses, as such an output program
and hidden-key suffix with derived query bounds.

For DH specifically, [`ActiveExponentPrefix.slots`, `honest_wire`](Atlas.KeySchedule.ActiveExponentPrefix.fst)
show that replaying native exponent writes preserves public-key provenance.
A canonical peer address present in that table suffices for honest `Combine`
with the original wire input, including after overwrites. The SHT monitor
still uses the transcript and its wire shares; a canonical DH lookup is
not a proof that two SHT handles can be identified.

[`ActiveMixedFinishedStep.server`, `client`](Atlas.KeySchedule.ActiveMixedFinishedStep.fst)
implement the two target Finished operations in the mixed suffix language.
A server production appends one digest to the online query history even when
the write cap is zero; only the capped record prefix is sent. A client check
uses the native success/failure result and stops with score one precisely on
a fresh successful check. Both lemmas work for an arbitrary incoming digest
history and a continuation that may call the store.

[`ActiveRoutedCheck.reported_check`, `suffix_check`](Atlas.KeySchedule.ActiveRoutedCheck.fst)
identify a winning check using the actual interleaved history. A digest enters
`seen` only on a server tick at the target handle that appends a sent Finished
event. Every such digest has a native production under the accepting client's
MAC key. The report's freshness against the full production ledger therefore
implies freshness for this list, including when it starts empty at the first
issuance. The theorem does not infer a production from delivered bytes.

[`ActiveTargetMaterial.reported`](Atlas.KeySchedule.ActiveTargetMaterial.fst)
also identifies the SHT **before** a client checks Finished. At the ordered
honest pair's handle, any reachable client or live server with installed
material has the report's SHT. Handle equality gives the exact hello bytes
and the unordered pair of public shares; DH agreement suffices even if a
different session used a different seed with the same public key. This is
one-way: unequal handles need not yield unequal keys. `sampled_boundary`
carries this fact, the fresh digest, and the first-issuance witness at the
same sampled cut.

[`ActiveSiblingRecords.open_record`, `client_reader`, `server_write`](Atlas.KeySchedule.ActiveSiblingRecords.fst)
use just the record key and IV for the other server-handshake traffic. The
opener meets the `ActiveClientRecord.native` contract for arbitrary buffered
bytes up to the native capacity, including malformed input. For
EncryptedExtensions, Certificate, and CertificateVerify, the sealer produces
the native wire record and its exact capped prefix. These are local
correspondences, not yet a scheduler: `seen` examines a completed quantum.
The adaptive suffix must issue its queries before their replies are available
and reproduce every public response, including failures.

[`ActiveReceiveCheck`](Atlas.KeySchedule.ActiveReceiveCheck.fst) separates the
structural receive gate from its Finished check. Choosing whether to dispatch
a record directly, consume its head, or buffer it requires no MAC query.
For a direct receive or pending-buffer probe, the decision needs only a
`Verify` reply when an eligible Finished is parsed. With the real MAC, these
decisions recover the native receive status and byte count, or the drain
status, residual buffer and delivered event. A successful direct or drained
Finished requires a query for the parsed tag.
[`ActiveReceiveDrive.native`](Atlas.KeySchedule.ActiveReceiveDrive.fst)
connects those decisions to a completed buffered network drive, including
FIFO exhaustion. There are at most two checks: one for direct processing and
one for the drain. If the drain delivers a message, its terminal probe is in
a control state that cannot query Finished, even if the next prefix parses
as Finished. In the mixed router, `direct_win` and `drain_win` give score
one for the corresponding successful check on a previously unproduced digest.
`accepts_direct` and `accepts_drain` identify the query when the native
control first moves to `HsServerFinishedVerified`: its tag is the parsed
Finished and its transcript is the one immediately before appending that
message. The proof does not infer a check from a later driver's status.
[`ActiveReceiveRouter.buffered_bound`](Atlas.KeySchedule.ActiveReceiveRouter.fst)
charges at most two checks for a direct decision followed by a pending
decision, for **both** oracle replies, not just the native path. This is a
bound on that composition, not a query count for the complete scheduler.

At `HsCertificateVerifyVerified` the tighter bound is **one check for the
entire record and drain**. [`ActiveWaitingFinished.network`](Atlas.KeySchedule.ActiveWaitingFinished.fst)
constructs that decision from the opened wire bytes, pending buffer, sequence
number, transcript length, and structural metadata, without projecting a
native post-state to choose the second operation. A direct Finished leaves
the drain unable to check another tag on either reply. A buffered fragment
instead uses the incremented read sequence number; a ChangeCipherSpec
preserves it. The real interpretation returns the native status and consumed
length and reports a tag exactly when the drive reaches Finished verification.
Outside that stage, [`ActiveReceiveStage.network`](Atlas.KeySchedule.ActiveReceiveStage.fst)
proves that a coalesced receive cannot enter `HsCertificateVerifyVerified`.
Both the record and its subsequent drain use the structural gate alone and
reproduce the native status, consumed length and final state. Thus no other
active receive stage needs a Finished check.

[`ActiveTargetInteraction.run`](Atlas.KeySchedule.ActiveTargetInteraction.fst)
interleaves these reads, capped server Finished writes, random choices, and
non-target output-store calls. [`ActiveTargetSteps`](Atlas.KeySchedule.ActiveTargetSteps.fst)
identifies its real `Send` and `Receive` scores with the corresponding native
operations. A short write still records production. A fresh successful
receive scores one; a rejected or repeated check continues with the actual
reply. [`ActiveTargetTrial.security`](Atlas.KeySchedule.ActiveTargetTrial.fst)
bounds this interaction **at a fresh target installation** by
`eps_label + fuel * (eps_mac + 2^-256)` for any adaptive controller of at
most `fuel` turns. Its fuel counts interaction turns, not Atlas scheduler
actions. It does not yet construct the controller for all native control
states and unrelated issuances, or discharge the native ordinal bound.
The probability here is that of an ordinary SSProve output-store program:
[`ActiveTargetReplay.trial_exact`](Atlas.KeySchedule.ActiveTargetReplay.fst)
interprets `Fresh`, `Read`, then the interleaved suffix, and proves equality
with the mixed score, including aborts and repeated digests.
[`ActiveTargetBudget.trial`](Atlas.KeySchedule.ActiveTargetBudget.fst)
bounds its output calls by `fuel + 2` on all replies. This count is for the
target trial, not for the prefix of an arbitrary native handshake.

[`ActiveFocusedDH.exact`](Atlas.KeySchedule.ActiveFocusedDH.fst) embeds two
selected X25519 samples in the real Core game. Between the samples the
reduction may run any local distribution depending on the first **public
share**. It requests the second share and combines only if the selected
flight has the same raw client share; `matched_flight` identifies that
branch from the server's **pre-flight** ClientHello on the ordered witness.
Neither continuation receives a selected exponent. For a session whose
seed the reduction sampled locally, `owned_exact` permits any wire peer
(including twist inputs, low-order shares, and wrong lengths) with exactly
native acceptance/rejection. `budget` charges at most three Core calls
beyond the continuation. A mismatch is a reduction exit, not a native
rejection. This does not show that a complete native scheduler can be run
between the samples, that an early exit loses no counted report for a
correct guess, or that independent local simulation remains sound after
idealizing the selected schedule.

[`ActiveFocusedSecurity.security`](Atlas.KeySchedule.ActiveFocusedSecurity.fst)
applies `TLS.Security.bound` to this program. Its real side is the explicit
two-seed expectation, not an unchecked Core interpreter: the transcript
checks remain in force on every continuation. The ideal side is the SSProve
output simulator running the same program, under the primitive premises and
with canonical limit at least `2 * (n + 3)` for suffix budget `n`.
[`ActiveFocusedRefresh.exact`](Atlas.KeySchedule.ActiveFocusedRefresh.fst)
separately embeds the server's **single fallible 128-byte draw**: the
failure weight depends on the prior public RNG history; on success only the
middle 32-byte seed is generated inside Core. The continuation gets the
public share, the 32-byte server random and the remaining 64 bytes. A
failed draw neither aborts the experiment nor writes an exponent.
[`ActiveFocusedStartup.exact`](Atlas.KeySchedule.ActiveFocusedStartup.fst)
handles the corresponding classical client startup: three distinct fallible
draws, with `Generate` only for a successful second draw. The auxiliary draw
still runs after either of the first two fails. Its failure policy uses the
width/success history, not the missing private exponent. Equality with a
native startup score requires pointwise agreement of the caller's continuation
with that score; it is not a construction of the endpoint continuation.

[`ActivePairAuthentication.authentication`](Atlas.KeySchedule.ActivePairAuthentication.fst)
now charges the remaining native Finished event to a guess made **before**
the adaptive run. For `n` allowed actions the coefficient is
`n*(n-1)/2`. The guessed positions count all scheduler actions, including
refusals. A counted pair identifies the accepting client's successful
startup, its public X25519 share, and a later server drive that first
installs the reported handle at that server. Coverage, not uniqueness of
all pairs passing the test, suffices for this upper bound. For fewer than
two actions there are no pairs and no residual contribution.

[`ActivePairCut.exact` and `score`](Atlas.KeySchedule.ActivePairCut.fst)
split the **native** scheduler after it chooses the action at the guessed
server position but before it draws randomness or emits bytes. Resuming
without filtering gives the original distribution of complete states.
For the guessed score, only an enabled server drive whose pre-flight
ClientHello contains the public share from the guessed startup, selects
X25519, and does not take the hybrid flight can contribute. The selection
fact comes from the matched flight; share presence alone does not prove
it. All other choices at that position, including early stopping,
can be scored zero without running their suffix. This is a proof about a
private score, not an instruction for Atlas to reject those actions.
It establishes when it is safe to skip the guessed server drive, not how
to simulate the selected client's earlier actions without its exponent.

[`ActivePairRefresh.positive`](Atlas.KeySchedule.ActivePairRefresh.fst)
identifies a positive continuation at that cut with the expectation over an
actual buffered refresh, under the kernel's per-drive dispatch premise.
It does not condition the random draw on success. For a matching classical
ClientHello, [`ActivePairHelloGame.exact`](Atlas.KeySchedule.ActivePairHelloGame.fst)
reproduces the native reply and the private ServerHello receipt using
checked Core `Generate`, without revealing the server exponent. RNG failure,
selection failure, the HRR sentinel and insufficient transcript room produce
no receipt. A capped or fuel-exhausting write can produce a receipt even
though the public status is failure. The receipt carries the full transcript;
only the capped record prefix goes on the wire. This equality holds for
tests of that receipt and reply, not arbitrary tests of the native secret
state or of the remaining scheduler.

[`ActivePairStartupGame.exact`](Atlas.KeySchedule.ActivePairStartupGame.fst)
reproduces the *buffered* client startup reply, all three RNG success bits,
and the stored offer with its selected X25519 exponent removed. The
reduction retains the independent P-256 draw. Erasing the X25519 exponent
preserves the entire ClientHello, not just its X25519 extension. Neither
the offer nor the RNG bytes are network outputs.

[`ActivePairClientLock.guarded`](Atlas.KeySchedule.ActivePairClientLock.fst)
rules out an enabled X25519 derivation by the guessed client at every
boundary from its startup through the instant before the guessed flight.
It applies to every counted position pair on a chain of native client
steps with consistent client successors and no receipt-timing alarm.
Such a derivation already has a hello handle. Once acquired, that handle
persists even through a receive that processes Finished while draining a
buffer. A different handle contradicts the acceptance journal; the same
handle contradicts first issuance at the server. No rejection rule for
malicious peer shares is needed. This pathwise argument does not yet
construct the adaptive continuation or prove its post-flight score.

[`ActivePairCheckpoint.authorizes`](Atlas.KeySchedule.ActivePairCheckpoint.fsti)
proves that the checked parser accepts the native ClientHello and ServerHello
transcript for the selected X25519 pair. `ActivePairHelloGame.agrees` identifies
that transcript with the native `TH_SH` checkpoint and its SHT address with
the Finished monitor's address, even when the transport writes no bytes.
[`ActivePairHandshakeKeys.exact`](Atlas.KeySchedule.ActivePairHandshakeKeys.fst)
then relates checked DH combination, seven no-PSK schedule commands and two
private traffic-secret reads to the Atlas keys at the actual fallible server
refresh. The equality preserves the post-command Core state for the continuation;
neither traffic secret is sent to the network.

[`ActivePairKeyGame.security`](Atlas.KeySchedule.ActivePairKeyGame.fst) applies
the key-schedule real-to-output-simulator bound to the composed client startup
and selected server turn. All branches cost at most `12 + n` Core calls for
an `n`-call suffix: two generates, one combine, seven schedule commands and
two reads. Local sampling, including the intervening choice of flight, uses
no Core calls. The canonical limit must be at least `2 * (12 + n)`. This
is a bound for that program, **not yet for the original scheduler**: the
intervening simulation and post-flight continuation must implement its
native choices and winning event, not just satisfy the query budget.

[`ActivePairFlightCommit.exact`](Atlas.KeySchedule.ActivePairFlightCommit.fst)
reconstructs the scheduler world after the selected classical refresh,
given the projected successor local state. It preserves every other slot,
the pending input, disclosure and acceptance ledgers, and the remaining
work and output reservations. The RNG history records a successful draw
even when no receipt was issued. `resumes` samples the next action from the
native strategy on exactly its public history, at no additional Core query
cost. [`ActivePairInterleaving.exact`](Atlas.KeySchedule.ActivePairInterleaving.fst)
then runs ordinary scheduler actions up to termination or the first enabled
drive of a selected endpoint. Resuming there gives the native interaction;
off-target drives use the native kernel, and a refused selected drive does
not stop the scheduler. Its `masked` lemma lets the two selected locals
differ without changing observations at this boundary.
[`ActivePairFlightSuffix.after_issue`](Atlas.KeySchedule.ActivePairFlightSuffix.fst)
applies this cut to an actual issuing refresh. Both selected locals are erased
from the boundary, and the two traffic-secret answers are private to the
continuation. This equality is for observations of the boundary, not of
the erased native history.

[`ActivePairJournalCut.exact` and `projection`](Atlas.KeySchedule.ActivePairJournalCut.fst)
give the same stop a chronological interpretation: resuming recovers the
distribution of the **whole past**, while forgetting that past at the stop
recovers the world scheduler. `frame` preserves each selected endpoint's
last drive up to the stop (it need not remain connected).
[`ActivePairJournalScore.after_issue`](Atlas.KeySchedule.ActivePairJournalScore.fst)
therefore compares the actual `Pair.hit` residual with the private Core
continuation **if** the comparison holds at each supported chronological
stop. This local score obligation is not yet discharged for every stop.

[`ActivePairServerInstall.issued`, `writer`, `read`](Atlas.KeySchedule.ActivePairServerInstall.fst)
identify the real CHT/SHT answers with the secrets expected by the native
server, then with its sequence-zero writer (SHT) and reader (CHT).
[`ActivePairInstallBoundary`](Atlas.KeySchedule.ActivePairInstallBoundary.fst)
preserves those facts until the next enabled selected server drive.
[`ActivePairInstallCommit.after_hello`](Atlas.KeySchedule.ActivePairInstallCommit.fst)
executes the two installations on distinct scheduler choices, stopping or
handing control back if another selected action intervenes. It charges work
and output quota even though neither drive emits bytes; a last-tick
installation exhausts the invocation. Neither installation adds a Core call.
[`ActivePairEncryptedFlight.resumes`](Atlas.KeySchedule.ActivePairEncryptedFlight.fst)
reconstructs an enabled EncryptedExtensions or Certificate write from the
record key and IV, including the capped public prefix, the full private
transcript update and the next adaptive choice. It does not cover the
not-ready path, CertificateVerify signing or client input processing.

On the ideal-store side,
[`ActivePairIdealTrial.security`](Atlas.KeySchedule.ActivePairIdealTrial.fst)
allows the Finished trial to read CHT and then SHT in the order used by
the handshake schedule. The initial controller state can depend on the CHT
answer. `ActivePairIdealReads.freeze` proves equality of the entire result
distribution, including the final store: an already installed honest CHT
can be fixed before an SHT issuance without conditioning away aborts.
`pair_security` proves the same bound,
`eps_label + fuel * (eps_mac + 2^-256)`, starting **before either issuance**:
`Fresh CHT; Fresh SHT; Read CHT; Read SHT` in a store where both handles
are absent. [`ActivePairIdealPrefix.established`](Atlas.KeySchedule.ActivePairIdealPrefix.fst)
derives honest CHT storage and SHT absence on normal branches of the first
issuance; it does not discard collision abort mass.

[`ActivePairSimulatorAccess.program`](Atlas.KeySchedule.ActivePairSimulatorAccess.fst)
confines `Fresh` and `Chosen` in the checked output simulator to the original
output handles of the Core requests; it does not prohibit binder reads.
[`ActivePairSimulatorPrefix.prefix_frame`](Atlas.KeySchedule.ActivePairSimulatorPrefix.fst)
proves that two generations, their combine, and the first five no-PSK schedule
commands leave the entire remote output store unchanged on normal returns.
For an adaptive Core program, including `ActivePairKeyGame.game`,
[`ActivePairSimulatorCut.no_issuance`](Atlas.KeySchedule.ActivePairSimulatorCut.fst)
gives the same frame up to its first potential output issuance. The cut returns
the unexecuted request with its original continuation; `observed` proves that
resuming it leaves the output-simulator observation unchanged for either
choice of score on `Win`. These statements are about the remote store, not
the private mapping or HS key.

[`ActivePairSimulatorIssuance.plan`](Atlas.KeySchedule.ActivePairSimulatorIssuance.fst)
handles the last two commands of the actual plan. Given a matching parsed
hello and a mapped, honestly stored SHA-256 HS parent within the canonical
level limit, the checked implementation issues `Fresh` at the original CHT
handle, then `Fresh` at the original SHT handle. A rejected hash or expand
can stop it before either issuance or between them. The first expansion does
not change the HS store or its parent mapping. No `Chosen` call or extra
issuance is possible in this block.
[`ActivePairSimulatorScore.simulator`](Atlas.KeySchedule.ActivePairSimulatorScore.fst)
includes both subsequent Core reads; its controller gets the two answers, not
the simulator state.
[`ActivePairSimulatorTrial.security`](Atlas.KeySchedule.ActivePairSimulatorTrial.fst)
therefore gives the same Finished bound for this four-command block from that
local state and an agreeing remote store with both handles absent. Neither
simulator aborts nor remote collision stops are conditioned away.

[`ActivePairPrivateStages.prefix`](Atlas.KeySchedule.ActivePairPrivateStages.fst)
proves the private-store part for the five canonical commands **after
Combine**. Starting with the SHA-256 roots, an honest DH entry and empty
schedule stores (`NoPSKExecution.initial`), every normal return has dishonest
ES/ESALT and honest HS/HSALT/AS entries at their canonical handles. Exponents
and stores outside those five names are unchanged. The theorem tracks the
honesty bits, not equality of the randomized HS bytes with real HKDF output.
[`ActivePairPrivateCommands.prefix`](Atlas.KeySchedule.ActivePairPrivateCommands.fst)
reduces a checked private command prefix to local mapped execution;
[`ActivePairPrivateMap.handshake`](Atlas.KeySchedule.ActivePairPrivateMap.fst)
relates the checked HS extraction to its canonical write when the two parent
mappings and honest DH input are available.

[`ActivePairPrivateTrial.security`](Atlas.KeySchedule.ActivePairPrivateTrial.fst)
removes the HS-state and vacant-slot premises for the **12-call simulator
experiment starting from initial stores**. It runs both X25519 Generates,
Combine, the seven no-PSK schedule commands, and the CHT/SHT reads.
[`ActivePairPrivateDH.checked`](Atlas.KeySchedule.ActivePairPrivateDH.fst)
shows that Combine obtains the honest DH entry even if the two public shares
coincide. [`ActivePairPrivatePrefix.checked`](Atlas.KeySchedule.ActivePairPrivatePrefix.fst)
then establishes the HS mapping and honest stored value on every normal return
of the five private commands. The selected hello bytes may depend on both
public shares; an incompatible hello scores false. For the bounded Finished
controller the probability is at most `eps_label + fuel*(eps_mac + 2^-256)`,
without conditioning on distinct shares, matching hellos, or successful
private setup. This experiment is not the concurrent native scheduler.

[`ActivePairControllerFinished.security`](Atlas.KeySchedule.ActivePairControllerFinished.fst)
gives the **real checked Core** bound for a flight selected adaptively after
startup. The waiting computation can stop, or sample a server flight as a
function of the startup receipt. The bound is the Finished term above **plus**
the D-pattern, real-hybrid chain, and endpoint reduction costs for that same
Core program. The query budget is 12 (canonical limit at least 24);
the controller's local draws are not Core calls. The proof accounts for
startup and refresh failures without conditioning. On issuance it uses the
actual returned server share; incompatible hello bytes fail the checked
route. [`ActivePairAdaptiveFlight.selection`](Atlas.KeySchedule.ActivePairAdaptiveFlight.fst)
discharges the setup part on supported selections.
[`ActivePairControllerReplay.ideal`](Atlas.KeySchedule.ActivePairControllerReplay.fst)
shows why the trusted continuation can replay the output functionality:
the two distinct, initially empty handshake slots contain exactly the keys
returned by its two reads. This is an equality of scores from the initial
store, not permission for the controller to read raw SHT or inspect simulator
state. The receipt and controller state are private to the reduction; the
network strategy still sees only the public log.

[`ActivePairControllerInterleave.exact`](Atlas.KeySchedule.ActivePairControllerInterleave.fst)
implements an intervening scheduler segment as one local distribution draw
of the Finished controller. Up to the next enabled selected drive (or stop),
its score equals that of the native scheduler for continuations of the
redacted boundary, including weighted choices and abort mass. The draw
makes no output or MAC queries. For an enabled server EncryptedExtensions
or Certificate write, [`ActivePairControllerWrite.exact`](Atlas.KeySchedule.ActivePairControllerWrite.fst)
also covers the selected drive itself: it seals the record using the key
and IV siblings, commits the capped reply, then runs the intervening
scheduler segment. This correspondence requires the native write phase and
record state; it does not assume the selected drive succeeds or that all
bytes are delivered.

Signing and sending CertificateVerify are separate drives.
[`ActivePairSigningCommit.signed`](Atlas.KeySchedule.ActivePairSigningCommit.fst)
matches the redacted successor against the actual buffered signing quantum
for each nonce outcome. It records the signing attempt and the RNG success
bit even when signing fails; it does not treat an empty network reply as
a silent step. For the later enabled send,
[`ActivePairEncryptedFlight.verify_exact`](Atlas.KeySchedule.ActivePairEncryptedFlight.fst)
matches the signed CertificateVerify ciphertext at record sequence 2, its
capped output, transcript update and successor write state. Neither result
treats a CertificateVerify as a Finished production.

For an enabled **server Finished** drive,
[`ActivePairControllerProduction.exact`](Atlas.KeySchedule.ActivePairControllerProduction.fst)
matches the native prefix and status, adds the transcript hash to the
controller's production history, and runs the scheduler until the next
selected drive or stop. This holds at cap zero: no wire bytes are released,
but the production still precedes the next scheduler action.
[`ActivePairProductionCommit.production`](Atlas.KeySchedule.ActivePairProductionCommit.fst)
keeps the actual milestone in the native chronology. The controller does
not reconstruct its key-bearing agreement record:
[`ActivePairMonitorErase.until`](Atlas.KeySchedule.ActivePairMonitorErase.fst)
proves the intervening scheduler segment is insensitive to the agreement
audit, first keys, eligibility, server acceptances and bad flag, for scores
of the erased boundary. It does **not** erase those fields from the
authentication event being proved.

On the client, a journal receipt identifies the first accepting **model
event**, not necessarily the final state of a driver call.
[`ActiveClientReadJournal.network`](Atlas.KeySchedule.ActiveClientReadJournal.fst)
shows why the final control is accepting for a completed network read with
a new receipt: reception either stutters or adds one event; the subsequent
drain cannot move an already accepted client out of that state. If the
drain first records acceptance, its single delivered message is decisive.
[`ActivePairControllerRead.buffered`](Atlas.KeySchedule.ActivePairControllerRead.fst)
uses the actual FIFO input and covers exhaustion as well as yield and
rejection. A new receipt at a fresh transcript digest in the waiting phase
scores one. [`ActivePairControllerDrain.accepted`](Atlas.KeySchedule.ActivePairControllerDrain.fst)
gives the corresponding result for a separately scheduled drain with an
installed server handshake traffic secret.
[`ActivePairControllerVerify.exact`](Atlas.KeySchedule.ActivePairControllerVerify.fst)
covers enabled local verification: a new milestone implies a successful
check.

The controller need not reproduce every production by an alias.
[`ActivePairControllerHistory`](Atlas.KeySchedule.ActivePairControllerHistory.fst)
proves the inclusion needed for freshness: `produced` adds the selected
native writer's digest to both histories even at zero output capacity, and
`interleave` preserves inclusion through arbitrary intervening scheduler
actions. At the selected cut, `reported` transfers freshness of the
reported Finished digest to any such controller history. `sampled` locates
that cut and handle for each guessed-pair hit on the supported native
experiment. None of these histories is a new public input.

[`ActivePairReceiptInput`](Atlas.KeySchedule.ActivePairReceiptInput.fst)
identifies the transcript in the Finished report byte-for-byte with the
input to the accepting check, for local verification, a standalone drain,
and a completed network read. For a read, `read_phase` derives the waiting
phase from the receipt rather than assuming it. With the history inclusion
at that cut, [`ActivePairReceiptScore`](Atlas.KeySchedule.ActivePairReceiptScore.fst)
proves that each of these checks scores one.
[`ActivePairNativeReadScore.accepted`](Atlas.KeySchedule.ActivePairNativeReadScore.fst)
instantiates the read result directly on `ActiveBufferedEndpoint.read` in
the handshake read epoch. It uses the scheduled width function, pending
bytes and driver fuel; it requires neither a supplied completed-drive
witness nor a successful transport outcome. This is a terminal-branch
result. A nonaccepting read need not be terminal for the native session.

For handshake-epoch reads before the Finished-check phase,
[`ActivePairRecordTurn.endpoint`](Atlas.KeySchedule.ActivePairRecordTurn.fst)
matches the native driver's record decision, response status, physical
consumption and remaining FIFO on a conclusive read, and forwards
exhaustion without a record decision. Neither case can create a first
acceptance. Record opening is internal to the controller and adds no
Finished or output-store query.
After the ServerHello phase, [`ActivePairRecordTurn.replay`](Atlas.KeySchedule.ActivePairRecordTurn.fst)
also recovers the next cursor, including failure and exhaustion. On a
successful read it reconstructs all structural metadata, transcript bytes,
read sequence and pending plaintext from the opened record and the initial
projection. This covers a direct message, a buffered fragment, and a record
whose head and buffered tail are processed in the same drive.
[`ActivePairRecordResume.exact`](Atlas.KeySchedule.ActivePairRecordResume.fst)
composes this turn with the scheduler using a constant false ServerHello
gate; the controller does not need the native connection to test the gate.
In the waiting phase,
[`ActivePairWaitingTurn.endpoint`](Atlas.KeySchedule.ActivePairWaitingTurn.fst)
relates a conclusive native FIFO read to two controller turns: open the
record, then either move or verify Finished. The private continuation
retains both the record decision and the drain reply. A fresh accepted tag
wins; otherwise the score equals that continuation's score. If the client
is still waiting and no message was drained, these data determine the
exact fragment buffer and record sequence, and the transcript is unchanged.
[`ActivePairReadResume.exact`](Atlas.KeySchedule.ActivePairReadResume.fst)
now composes that read with the next selected native drive or stop. On
every successful read, including acceptance at a previously produced digest,
`ActivePairWaitingTurn.recorded` recovers the phase, transcript, sequence
and residual fragment. Rejection and exhaustion resume the adversary with
the failed session marked dead, rather than ending the entire experiment.
The scheduler debits newly consumed physical bytes, not the count removed
from the buffered record.

[`ActivePairClientReader.enter`](Atlas.KeySchedule.ActivePairClientReader.fst)
now dispatches the selected client's post-ServerHello handshake-epoch
network reads and standalone drains in one controller. On a live selected
drive, [`ActivePairReaderFrame.exact`](Atlas.KeySchedule.ActivePairReaderFrame.fst)
recovers the offered bytes, write cap and remaining actions with both
selected locals blanked and the private monitor erased. The controller
chooses whether to ask about Finished from its prior phase and the record it
has opened. All its internal successors decrease a rank starting at three,
including the turn that samples the next scheduler boundary. A fresh win
can stop earlier; no extra turn is needed to hand control back. This is a
bound for **one installed client receive drive**, not for a whole flight.

[`ActivePairReaderState.successful`, `drain_exact`](Atlas.KeySchedule.ActivePairReaderState.fst)
recover the full structural metadata, transcript, sequence, residual
plaintext and driver clock on success, including direct and drained
Finished. A network read advances the sequence by at most one; a standalone
drain cannot increase it. [`ActiveSiblingRecords.readers`](Atlas.KeySchedule.ActiveSiblingRecords.fst)
provisions one total family of native openers for a fixed sequence budget
before the adaptive run.

[`ActivePairClientReader.at_cursor`](Atlas.KeySchedule.ActivePairClientReader.fst)
also handles the two local client credential checks. It distinguishes a
driver tick from a drain at the same protocol phase. The reader retains the
decoded Certificate and CertificateVerify on direct reads, fragmented
heads and drained tails. [`chain_exact`, `cv_exact`](Atlas.KeySchedule.ActivePairClientChecks.fst)
recover the native decisions from that projection: at validation the stored
leaf is the chain head; at signature verification the transcript ends in
the received CV. Removing its actual serialized length recovers the signed
prefix even for coalesced messages. Verification pins the authorized
**point**, not the peer's certificate encoding. A mismatched wire scheme is
an ordinary rejection, not an excluded adversary input. Both local checks
commit zero FIFO bytes and resume the scheduler; success first puts the
driver in `Drain` with its tick count unchanged.

At ticks awaiting Certificate, CertificateVerify or Finished, no local
action is enabled for any output capacity. The reader replays this idle
probe by moving to `Read` without consuming a driver tick or FIFO byte.
[`ActivePairLocalDrive`](Atlas.KeySchedule.ActivePairLocalDrive.fst) proves
that each of these probes and both credential checks reproduce the native
cursor, public status, receive state and empty I/O, entropy and event
lists. `resume_exact` preserves the continuation score when scheduling the
next drive, including after a rejected credential terminates this session.

[`no_separate_finished`](Atlas.KeySchedule.ActivePairReceiptInput.fst)
rules out the standalone local Finished check for reachable endpoints: its
enabling state `HsServerFinishedReceived` is unreachable. This does not
rule out acceptance on a read or drain.

[`ActivePairCheckedMachine.flight`](Atlas.KeySchedule.ActivePairCheckedMachine.fst)
builds a flight for the checked Core experiment. After ServerHello, its
controller retains both the selected client reader and the selected server
writer. Driving one does not discard the other. Scheduling uses the
redacted endpoint table and strips the private monitor; the continuation
receives the client handshake answer, not the server handshake traffic
secret. A phase not owned by either handler goes to the caller's `other`
continuation, not to global termination.

[`ActivePairWriterSteps`](Atlas.KeySchedule.ActivePairWriterSteps.fst)
relates the writer's phase, transcript, ticks and record sequence to the
native buffered server through both installations, EncryptedExtensions,
Certificate, signing and CertificateVerify. `interleave` preserves a live
writer's alignment until its next selected drive; a closed writer cannot
reappear at an enabled server drive. `production` relates the Finished
reply and shadow world to the native write and carries its digest into
the next scheduler boundary's same-handle history. This includes capacity
zero: the public prefix is empty, but production still precedes any later
acceptance.

[`ActivePairWriterSign.sampled`](Atlas.KeySchedule.ActivePairWriterSign.fst)
relates the writer's signing commit to the native successor **for each
nonce outcome**. The redacted world retains the signing attempt and the
width/success RNG history, including when a draw succeeds but signing
fails. `selected`, `installed` and `written` track the selected credential
from the classical ServerHello through the intervening operations;
`ready` uses it and the provisioned nonempty chain to justify the native
signing call. `exact` averages the actual dispatcher's signing branch over
the native per-call nonce law: any continuation assigning equal scores to
aligned successors has the same expectation on both sides. It does not
assume signing succeeds or that the current failure weight is constant
across histories. [`ActivePairWriterStart.issued`](Atlas.KeySchedule.ActivePairWriterStart.fst)
initializes the writer from the checked traffic answers at an issued native
ServerHello. [`ActivePairStartScore.exact`](Atlas.KeySchedule.ActivePairStartScore.fst)
matches the first scheduler draw after that drive on arbitrary boundary
scores, given the prior client projection.

Before the guessed refresh, [`ActivePairStartupCommit`](Atlas.KeySchedule.ActivePairStartupCommit.fst)
hides only the selected client. The startup receipt records all three
draw outcomes and erases the selected X25519 private key from the offer.
[`ActivePairRefreshWait.exact`](Atlas.KeySchedule.ActivePairRefreshWait.fst)
stops at an intervening enabled client drive or at the guessed action
ordinal. Resumption uses the action already sampled, including refusal
or termination; it does not sample again or consult the future server ID.
[`ActivePairOfferWait`](Atlas.KeySchedule.ActivePairOfferWait.fst) uses
this cut to run the startup drain, ClientHello write, post-write drain,
local probe and pre-ServerHello reads as separate drives. On closure,
unrelated sessions keep running. A successful ChangeCipherSpec read can
lead to another probe; each read consumes a driver tick. After receiving
a peer hello, the wait hands off the next unexecuted boundary.
[`ActivePairOfferCursor`](Atlas.KeySchedule.ActivePairOfferCursor.fst)
distinguishes an internal network buffer too small for the send (the
native probe advances to a read) from a short physical write (the local
transcript contains the whole ClientHello, but the caller sees only the
capped prefix and failure).

[`ActivePairOfferView`](Atlas.KeySchedule.ActivePairOfferView.fst) builds
the prior client projection and the ServerHello eligibility test from
the configuration, erased offer and serialized transcript.
[`ActivePairOfferRead.exact`](Atlas.KeySchedule.ActivePairOfferRead.fst)
matches the buffered endpoint on arbitrary offered bytes and read widths:
FIFO consumption, read-ahead, physical input history, driver cursor and
status agree. When execution continues, a ChangeCipherSpec preserves the
connection model and a ServerHello contributes its parsed handshake bytes
to the transcript. The input need not come from the guessed server.
[`ActivePairRefreshSelect.selected`](Atlas.KeySchedule.ActivePairRefreshSelect.fst)
matches the native refresh receipt for each draw: it checks the guessed
action, server phase and public share before redacting the server, and
uses the current RNG history for the width-128 draw.
[`ActivePairOnlineFlight.flights`](Atlas.KeySchedule.ActivePairOnlineFlight.fst)
connects the prefix and selector to the checked flight, given the remaining
phase handlers. Its total continuation is tabulated on the client random,
public X25519 share and independent P-256 draw, never the selected exponent.
[`ActivePairNegotiatedFlight.security`](Atlas.KeySchedule.ActivePairNegotiatedFlight.fst)
applies the same checked-game bound when the AEAD depends on the selected
ServerHello; there is no extra guess or factor for the suite. This bounds
the Core game, not the probability of the native bad event.

After the server refresh, the flight keeps the client's unfinished offer or
key-installation phase across server turns. On a matching hello,
[`ActivePairClientKeys.derive`, `install`](Atlas.KeySchedule.ActivePairClientKeys.fst)
identify the native client write and read materials with the checked CHT and
SHT answers, respectively. Each direction starts at sequence zero; each
installation and its drain use separate scheduler actions.
[`ActivePairClientSetup`](Atlas.KeySchedule.ActivePairClientSetup.fst) accounts
for exhaustion at each drain and reconstructs the installed reader's view.
Only the native correspondence uses the exponents and shared secret.

A transcript mismatch stops the reduction, **not** the native connection.
[`ActivePairClientLock.peer_transcript`, `guarded`](Atlas.KeySchedule.ActivePairClientLock.fst)
show why this matters: once both hellos are stored, the scored client's hello
checkpoint must equal the selected handle's transcript, and before the guessed
server refresh it cannot already have both hellos. This also covers a peer
hello selecting a different group.
[`ActivePairOfferJournal.exact`, `ordinal`](Atlas.KeySchedule.ActivePairOfferJournal.fst)
give the pre-refresh wait a chronological interpretation: projecting out the
private past gives exactly the scheduler's wait distribution, and resuming the
already sampled action recovers the native run. The guessed boundary has
exactly the requested action index, including when non-drive actions precede
it. [`ActivePairOfferSplice.exact`, `score`](Atlas.KeySchedule.ActivePairOfferSplice.fst)
extend this to repeated selected client drives: erase their private before/after
journal and the distribution is exactly `ActivePairCut.before`, including the
pending action sampled at the guess. Scoring that boundary gives the original
native pair-hit probability.

[`ActivePairOfferCoupling.exact`](Atlas.KeySchedule.ActivePairOfferCoupling.fst)
relates repeated drives of a tracked client to `ActivePairOfferWait.until`.
For any test of the cursor and redacted boundary, its expectation in the
online wait equals its expectation in the private journal replay. The latter
runs `ActiveChronology.step`, including all intervening sessions. It stops
where the online cursor stops, not necessarily at the guessed action.
[`ActivePairOfferResume.exact`](Atlas.KeySchedule.ActivePairOfferResume.fst)
separately proves that resuming the *already sampled* native choice at each
such stop gives the full native continuation score, even for a test of the
private past. This identity needs no kernel dispatch premise.

[`ActivePairStartupCut.score`](Atlas.KeySchedule.ActivePairStartupCut.fst)
expresses the native pair-hit probability as an expectation at the first
guessed action. A drive that does not install a new client startup contributes
zero. At a viable cut where that same drive uses the realized classical
startup law, [`ActivePairStartupResidual.exact`](Atlas.KeySchedule.ActivePairStartupResidual.fst)
integrates the prefix proof over all startup draws. A failed draw leaves no
stored offer and scores zero; the equality does not condition on success.
For a successful draw, the score uses the public share from *that receipt*.
[`ActivePairOfferTicket.fold`](Atlas.KeySchedule.ActivePairOfferTicket.fst)
proves that checking its equality with the ticket in the private history at
every scored leaf leaves the expectation unchanged. This includes both
intervening scheduler actions and serviced drives of the selected client;
the strategy does not receive the private history or the exponent.
On successful draws, [`ActivePairOfferResidual.exact`](Atlas.KeySchedule.ActivePairOfferResidual.fst)
preserves the native hit probability and charges it only at eligible guessed
server actions. The score there still depends on the private native history;
it is not yet bounded by the negotiated SSProve flight.

[`ActivePairNamedStartup.first`](Atlas.KeySchedule.ActivePairNamedStartup.fst)
recovers the actual name-indexed initializer on a client's first serviced
drive. A refused drive does not count. At a viable cut, `scored` uses
[`ActiveStartupRealization.dispatch`](Atlas.KeySchedule.ActiveStartupRealization.fst)
to replace the existential share functions by realized ones without changing
the startup distribution, including failed draws. This does not show that a
previously serviced, stuttering client is at its initializer.
[`ActiveClientPrefixDispatch`](Atlas.KeySchedule.ActiveClientPrefixDispatch.fst)
selects the prefix operation from the buffered endpoint state; its local
dispatch theorem still needs to be instantiated by the experiment kernel.

At a positive guessed server drive, given distinct session IDs, the original
startup ticket and refresh dispatch, [`ActivePairRefreshMass.selected`](Atlas.KeySchedule.ActivePairRefreshMass.fst)
proves that the redacted selector returns a ready server with room to
serialize its ServerHello. The native score is exactly the uniform refresh
draw's **native continuation score** times the native RNG success weight:
a failed refresh issues no address. This neither assumes a positive network
output capacity nor equates the native failure policy with the selector's
policy. In the upper-bound program, `ActivePairOnlineFlight.flights` forces
**only the selected refresh** to sample fresh material. The writer still
receives its supplied policy, the other sessions retain their kernel, and
the startup policy is a separate argument to the Core game.
[`ActivePairUniformRefresh.compare`](Atlas.KeySchedule.ActivePairUniformRefresh.fst)
compares the native refresh to that real SSProve handshake-key turn,
provided the continuation inequality holds for every *issued* receipt.
The comparison discharges non-issuance, including the reserved ServerHello
random. An interrupted physical write that logically issued a ServerHello
is **not** discarded.

[`ActivePairAfterPeer.compare`](Atlas.KeySchedule.ActivePairAfterPeer.fst)
discharges issued receipts for which the controller starts closed. If the
client already received a mismatching ServerHello, its transcript address
and the address of its first report persist to the end of the same trace;
they cannot describe a hit for this pair. If the client stopped before the
refresh, an old report cannot have this refresh in its strict past. Neither
argument conditions the future strategy on native support for the forced
draw.

At a positive guessed drive,
[`ActivePairRefreshClient.protected_client`](Atlas.KeySchedule.ActivePairRefreshClient.fst)
recovers the protected client cell from the startup ordinal and the native
continuation, rather than requiring the strategy to nominate a partner.
[`ActiveRefreshChain.live` and `configured`](Atlas.KeySchedule.ActiveRefreshChain.fst)
recover a usable certificate chain from server provisioning and the endpoint
size bound. Nonemptiness follows from the DER identifier consumed by the
actual X.509 parser; the buffer bound alone would allow an empty chain.
[`ActivePairRefreshMaterial.selected`](Atlas.KeySchedule.ActivePairRefreshMaterial.fst)
uses that chain and the *native* start-name history to resolve both aliases
on the redacted plan. Its `live_prefix` lemma proves that a positive native
score rules out both a stopped client and a client that received its peer
hello before the refresh. Thus every issued receipt at such a cut starts
client setup at `Offer`, not `Closed` or key derivation.

[`ActivePairRefreshEntry.issue` and `start`](Atlas.KeySchedule.ActivePairRefreshEntry.fst)
show that redacting the selected cut again does not lose the drive and
that the controller's initial scheduler distribution has the same
expectation as the native scheduler for every test of the redacted
boundary. [`ActivePairAwaitReport.compare`](Atlas.KeySchedule.ActivePairAwaitReport.fst)
discharges every path that ends before another selected drive. Other
sessions can run or disclose keys during that interval; they cannot
produce a first report for the chosen client. The remaining premise is
only about supported selected drives, not arbitrary final histories.

[`ActivePairSetupOffer.round`](Atlas.KeySchedule.ActivePairSetupOffer.fst)
compares a resumed `Offer` drive under the prefix dispatch law. A
mismatching ServerHello makes the native continuation score zero. For
a continuing setup cursor, the native operation and the controller agree
on the consumed bytes and public reply, and on the distribution observed
at the next redacted boundary. This includes a read that consumes zero
bytes. It is a one-drive result, not yet an induction through key
installation and the encrypted flight.

[`ActivePairSetupOffer.derive`](Atlas.KeySchedule.ActivePairSetupOffer.fst)
connects a tracked `Received` cursor to the native client DH step when
the already-selected drive has positive native target charge.
[`forced_future`](Atlas.KeySchedule.ActivePairAfterPeer.fst) extends
both checked journals through that drive and subsequent adaptive actions;
the proof does not ask the adversary to select the drive again. The
indexed startup fixes the original private client share. The receipt
handle fixes the transcript and the **unordered** pair of public shares;
the actual ClientHello fixes their order, including when both shares are
equal. An inconsistent handle has zero native failure probability. The
derived native write and read secrets equal the client and server answers
of the real handshake-key computation, respectively.
[`ActivePairWriterStart.paired`](Atlas.KeySchedule.ActivePairWriterStart.fst)
relates such a client key origin to the server's issued refresh. Equality
of the **bytes** through ServerHello forces equality of both parsed
hellos by the generated handshake codec, so the AEAD algorithm used for
installation is also the one selected by the writer. Equality of a
transcript hash alone would not justify this step.

[`ActivePairSetupInstall.run`](Atlas.KeySchedule.ActivePairSetupInstall.fst)
then relates the native drains, both key installations, and the read probe
to the setup cursor, preserving buffered input and accounting for tick
exhaustion. On success the installed reader has sequence number zero.
[`ActiveClientKeyDispatch`](Atlas.KeySchedule.ActiveClientKeyDispatch.fst)
selects the native operation from the actual key slots and driver clock,
without inspecting the reduction cursor. Its `resume` lemma identifies
the native continuation distribution if the kernel executes that local
operation. [`ActivePairSetupRound.silent`](Atlas.KeySchedule.ActivePairSetupRound.fst)
compares a key-setup quantum with no public I/O, draws or milestones to
the corresponding scheduler draw. This includes the successful DH step
as well as install, drain and probe. Exhaustion contributes zero even when there is
an old report; success leaves a comparison only at subsequent supported
selected drives.

On an intervening server handshake-key installation,
[`ActivePairWriterInstallRound.coupled` and `compare`](Atlas.KeySchedule.ActivePairWriterInstallRound.fst)
use the same `installation` and `scheduled` functions as
[`ActivePairServerWriter.drive`](Atlas.KeySchedule.ActivePairServerWriter.fst).
Both directions preserve the client's last journal entry across the drive and
the scheduler interval. If the server runs out of ticks, the writer closes
but the client can still report: the comparison retains the client continuation
rather than charging this branch zero. Resumption from the selected native
drive requires the kernel to dispatch the corresponding install quantum.

[`ActivePairWriterOutputRound.native`](Atlas.KeySchedule.ActivePairWriterOutputRound.fst)
identifies the native EncryptedExtensions, Certificate and CertificateVerify
quanta with their real-key writes, including the emitted prefix and the writer's
next phase. `scheduled` and `compare` relate the resulting public reply and
next scheduler draw to the native world. They do not require full delivery or
an empty milestone list. These one-drive comparisons still require the bound
at subsequent supported drives; they do not prove the post-refresh induction.

[`ActivePairWriterSigningRound.compare`](Atlas.KeySchedule.ActivePairWriterSigningRound.fst)
compares the writer's signing round over the native nonce distribution, including
failed draws. [`ActivePairFinishedScore.round`](Atlas.KeySchedule.ActivePairFinishedScore.fst)
composes logical Finished production with the controller's `Send` and following
scheduler draw. The produced digest is covered by the native history even when
the output cap is zero. Both comparisons still need a bound at later selected
drives.

On the client side, [`ActivePairAuthentication.certified`](Atlas.KeySchedule.ActivePairAuthentication.fst)
derives strict-past freshness from the native ordered-pair certificate. It is
part of the guessed event, not a restriction on the strategy or a requirement
that a forced refresh have positive native probability.
[`ActivePairReceiptCharge.driven`](Atlas.KeySchedule.ActivePairReceiptCharge.fst)
shows that after a reporting drive a digest already in the controller's
production history contributes zero *future* guessed-hit probability. The
proof uses the persistent first report, the guessed startup's owner, and the
handle issued at the guessed server position; it does not require the drive
to be the last action. `read` and `drain` bound accepting native quanta by
their respective real-key router scores. `drain_round` also covers an empty
milestone list: a stopped client contributes zero, and a running client uses
the recursive bound at supported later drives. The dedicated local verify
action is disabled on consistent client states
([`ActivePairReceiptInput.no_separate_finished`](Atlas.KeySchedule.ActivePairReceiptInput.fst)).
[`ActivePairReadRound.round`](Atlas.KeySchedule.ActivePairReadRound.fst)
gives the corresponding inequality for a waiting client's split record-open,
tag-check and scheduler turns. At a reporting read the actual tag-check reply
identifies acceptance, including when the read exhausts its clock. Only a
running, nonreporting read requires a comparison at later selected drives.
These are local round results: neither one supplies the induction hypothesis
or identifies the entire checked online program with the native execution.

At a guessed server drive with positive native charge,
[`ActivePairRefreshMaterial.prepared`](Atlas.KeySchedule.ActivePairRefreshMaterial.fst)
identifies the masked scheduler cut and the provisioned handlers and proves
that every issued receipt starts at the live client offer. This uses positivity
at the guessed drive, not positivity of each forced refresh draw.
[`ActivePairControllerFinished.issued_leaf`](Atlas.KeySchedule.ActivePairControllerFinished.fst)
identifies the real Core leaf for such a receipt: the derived client answer
initializes the chooser, the server secret supplies the record key, IV and
Finished key, and replay starts with the recorded output store and empty
production history. [`ActivePairOnlineEntryScore.real_entry`](Atlas.KeySchedule.ActivePairOnlineEntryScore.fst)
then bounds native post-refresh mass by that **same Core leaf**, conditional
on the comparison at the subsequent selected drives.

[`ActivePairLaterDrive.retained`](Atlas.KeySchedule.ActivePairLaterDrive.fst)
preserves both selected journals, the issued handle and production-history
coverage through intervening actions. It also gives the exact remaining
action count at the next drive. After client key installation,
[`ActivePairInstalledScore.selected`](Atlas.KeySchedule.ActivePairInstalledScore.fst)
transports a joined-machine comparison through the checked-answer and setup
wrappers without charging an extra turn for handoff. Neither fact proves the
comparison across all client, writer and server-tail turns.

For an installed client, [`ActivePairReaderTurns.selected`](Atlas.KeySchedule.ActivePairReaderTurns.fst)
shows that the joined machine can execute one selected read, including its
tag check and commit, in at most three turns. Selection already executes
the opening turn. [`ActivePairLocalRound.round` and `recursive`](Atlas.KeySchedule.ActivePairLocalRound.fst)
charge an aligned native probe, chain check or signature check to this
machine: a running successor uses the comparison at strictly smaller
action counts, for which `3*(remaining+1)` leaves sufficient turns.
This is a reader bound, not a bound for a complete flight. The separate
[record-sequence invariant](Atlas.KeySchedule.ActivePairReaderBudget.fst)
starts at zero on installation and justifies the provisioned opener at
the reader's current sequence. It must still be carried through the joint
induction. For a buffered drain, `ActivePairReaderTurns.drain` gives the
actual reader's two alternatives: a fresh Finished verification wins
immediately; otherwise the scheduler resumes with the evaluated drain result.
[`ActivePairDrainDrive.selected`](Atlas.KeySchedule.ActivePairDrainDrive.fst)
uses that equation to charge the native `client_drain` quantum directly to
the joined machine at the selected boundary. Its smaller-drive hypothesis
is needed only for a running drain with no milestone, not for a receipt
produced on the last tick.

For a network read, the relevant distinction is the client's phase
**before** opening the record, not whether the adversary supplied a valid
Finished. [`ActivePairWaitingRound.native`](Atlas.KeySchedule.ActivePairWaitingRound.fst)
compares the native read in the waiting phase with the installed reader,
including FIFO exhaustion, record open, and the tag check.
[`ActivePairEarlyRound.native`](Atlas.KeySchedule.ActivePairEarlyRound.fst)
handles reads in the other installed phases: they cannot report Finished,
but a running read can change the transcript and record sequence.
[`ActivePairReadSuccessor.running`](Atlas.KeySchedule.ActivePairReadSuccessor.fst)
identifies the successor projection, native cursor, physical input and pending
bytes in both cases; it does not assume that a record consumes the entire FIFO.
[`ActivePairNetworkRound.selected`](Atlas.KeySchedule.ActivePairNetworkRound.fst)
combines them at the actual joined boundary using the native traffic keys
and the opener at the current sequence number. Only a running read without
a milestone needs the smaller-drive comparison.

[`ActivePairWriterTurns.lifted`](Atlas.KeySchedule.ActivePairWriterTurns.fst)
accounts for a writer's distinct cost: one writer operation, then one
`Between` turn to sample the next boundary. Applied to Finished production,
[`ActivePairFinishedScore.selected`](Atlas.KeySchedule.ActivePairFinishedScore.fst)
charges the native quantum within those two turns. Given a selected live
server drive, [`ActivePairWriterSelection`](Atlas.KeySchedule.ActivePairWriterSelection.fst)
follows both dispatches (the joined boundary and the writer's own masked
cut); the Finished branch yields the actual `Send`, at the selected cap.
The proof carries the issued handle and adds the produced transcript digest
to the covered history, even at cap zero. The remaining score premise is
at strictly smaller scheduler drives, not at this `Send`. It still needs
the joint induction over the client and server; the server need not remain
live for the client to continue.

[`ActivePairWriterRoom.refresh`](Atlas.KeySchedule.ActivePairWriterRoom.fst)
initializes the server invariant from the issued native refresh. The wire
parser bounds the serialized peer ClientHello by 16,640 bytes; the constructed
classical ServerHello contributes at most 122. This is a consequence of a
successful parse, not a restriction on what the adversary can send. The proof
accounts for each subsequent transcript extension, so every live writer has
room for its next message. It also retains the issued handle, the unread
transport bytes, and the selected credential until signing.
[`ActivePairWriterDispatch.flight` and `.after_finished`](Atlas.KeySchedule.ActivePairWriterDispatch.fst)
identify the dispatched quantum or signing law from the native clock and
the Pulse `next_local_action` contract, including the post-Finished install,
probe, and read. They do not instantiate the whole experiment's kernel or
discharge the joint score induction.

On the client side, [`ActivePairReaderRoom.room`](Atlas.KeySchedule.ActivePairReaderRoom.fsti)
derives the reader's transcript limit from the reachable connection's
checkpoint at each installed phase from ServerHello receipt through
CertificateVerify verification. Thus `prepare` cannot discard a selected
read, drain or local operation because a peer supplied an oversized transcript.
[`ActivePairJointState.probed`](Atlas.KeySchedule.ActivePairJointState.fst)
initializes the installed reader at sequence zero from the native key installs.
`prepared` and `enabled` cover every live installed phase: the actual clock
selects read or drain, and at a local tick the reachable certificate and
verification flags determine whether to validate, verify, or probe.
[`ActivePairReaderDispatch`](Atlas.KeySchedule.ActivePairReaderDispatch.fst)
identifies that operation from the Pulse client's `next_local_action_exact`
contract. Its `resume` still needs the kernel to dispatch the native operation.

[`ActivePairReaderReceipt`](Atlas.KeySchedule.ActivePairReaderReceipt.fst)
proves that a reachable client in a reader phase has not already accepted
Finished. This matters for coalesced input: on a running read or drain with
no new milestone, [`ActivePairReaderContinuation`](Atlas.KeySchedule.ActivePairReaderContinuation.fst)
preserves the handshake epoch, both installed traffic slots, reader clock,
physical input and read-ahead. A successful Finished is a separate branch;
it switches the reader to application keys. A read increases the sequence
bound by at most one; a drain or local tick does not increase it.
[`ActivePairJointRead.committed`](Atlas.KeySchedule.ActivePairJointRead.fst)
relates this successor to the one consumed by `ActivePairNetworkRound`,
including when the read shuts down only the client.

[`ActivePairInstalledInduction`](Atlas.KeySchedule.ActivePairInstalledInduction.fst)
compares the **journal continuation at the selected client drive**, not just
the probability after the drive. `smaller` transports the induction
hypothesis across supported scheduler interleavings, retaining the startup
position, checked history, and action budget. `network`, `drain`, and `tick`
use that hypothesis for the native read, buffered drain, certificate
validation, CertificateVerify, and idle probe. Their right-hand side runs
the controller for `3*(remaining+1)` turns on the actual redacted cut.
`client` combines these cases using the actual clock and local scheduler
decision. `installed` performs strong induction on remaining drives of
**either** role: it needs native client dispatch witnesses and a server
induction step. The server cases now cover both key installations, encrypted
flight writes, the sampled signature (including RNG failure), Finished
production, and the install/probe/read tail. `server_finished` adds the
transcript digest to the controller history on production, even if the write
cap prevents full delivery.
[`ActivePairInstalledKernel.comparison`](Atlas.KeySchedule.ActivePairInstalledKernel.fst)
combines both roles without assuming an inequality on any selected drive.
It still requires native dispatch witnesses at reachable drives and
matching provisioned handlers. `handoff` transfers its bound to the online
controller at the installed cursor.

[`ActivePairPendingKeys.client`](Atlas.KeySchedule.ActivePairPendingKeys.fst)
extends the comparison backward through every selected client setup drive.
An adversarial ServerHello need not match the issuing server: a mismatch
has zero charge for this guessed pair. On a positively charged derivation,
the proof recovers the original client share and compares the actual hello
checkpoints to identify the negotiated AEAD and both handshake secrets.
Installation, drain (including fuel exhaustion), and probe then use the
native dispatch decision. The probe hands the installed reader to the
online controller without treating its older client projection as current.
[`ActivePairPendingWriter.comparison`](Atlas.KeySchedule.ActivePairPendingWriter.fst)
discharges the smaller-drive hypotheses for both endpoints, including server
signing, partial Finished writes, and the server tail before client installation.

[`ActivePairJointEntry.issue`](Atlas.KeySchedule.ActivePairJointEntry.fst)
constructs the two-endpoint invariant from the actual issued refresh draw
and a tracked live offer or matching received ServerHello. `later` preserves it, the original startup
position, and the sequence/action budget at subsequent selected drives.
[`ActivePairIssuedComparison.refresh`](Atlas.KeySchedule.ActivePairIssuedComparison.fst)
lifts the two-endpoint probability comparison over the actual refresh draw,
not just draws that issued a ServerHello. RNG failure and receipts that
cannot match contribute no native success. The later signing policy need
not equal the failure policy of this refresh draw.

At a positively charged scheduler guess,
[`ActivePairRefreshMaterial.at_guess`](Atlas.KeySchedule.ActivePairRefreshMaterial.fst)
identifies the plan, provisioned handlers and private draw law whose score is
the native charge. `bound_source` shows that using the directory credential's
concrete signer leaves that draw law unchanged when its identity matches the
endpoint configuration. [`ActivePairIssuedComparison.drive`](Atlas.KeySchedule.ActivePairIssuedComparison.fst)
bounds the drive's charge by the score of that flight, under the native
dispatch and provisioning premises. `guessed` identifies the actual selected
flight and `offers` carries the comparison across intervening actions.
[`ActivePairStartupFlightScore.security`](Atlas.KeySchedule.ActivePairStartupFlightScore.fst)
then averages over the client's three startup draws and applies the negotiated
Core bound. `ActivePairNativeSecurity.authentication` lifts that bound over
the outer scheduler and setup as described above.

[`ActivePairInstallScore.selected`](Atlas.KeySchedule.ActivePairInstallScore.fst)
uses the same two turns for server write-key and read-key installation.
Both operations preserve the covered digest history and issued handle.
The next drive uses the writer's actual successor (including closure on the
last tick), rather than assuming that installation always advances the flight.

[`ActivePairSignScore.selected`](Atlas.KeySchedule.ActivePairSignScore.fst)
compares the native signing distribution, including nonce failure, with the
joined writer's `Draw`. Its two samples have different purposes: the first
fixes the signing reply and the second schedules the next boundary for that
reply. [`ActivePairSealScore.selected`](Atlas.KeySchedule.ActivePairSealScore.fst)
handles EncryptedExtensions, Certificate, and CertificateVerify. It uses the
actual formatter, record key and IV; the committed prefix and writer status
depend on the adversary's output cap. Both results retain a smaller-drive
premise, not a full-flight bound.

After production, [`ActivePairTailScore.selected`](Atlas.KeySchedule.ActivePairTailScore.fst)
charges the aligned server's install, probe, or buffered read to **one**
joined turn. The writer no longer owns the drive: the joined chooser calls
the server-tail fallback, which samples the next cut directly. The score
uses the returned server cursor or `Closed`, while keeping the client
state. This distinction matters when the client can still accept after
the server stops.

While the client is still in `Offer` or `Keys`,
[`ActivePairPendingScore.offer` and `.keys`](Atlas.KeySchedule.ActivePairPendingScore.fst)
compare its native drive to one turn of the online chooser. A running,
resumable client needs the comparison only at a strictly smaller drive.
An Offer transition with no matching setup continuation has zero **target
charge**; this does not require the native TLS client to reject the input.
The [plaintext read proof](Atlas.KeySchedule.ActivePairOfferRead.fst)
rules out a first Finished receipt from the actual read and journal, even
when the read stops. The server score lemmas use the same native operations
in both client modes. [`PendingScore.execution` and `.single`](Atlas.KeySchedule.ActivePairPendingScore.fst)
retain the pending cursor and checked key answer: install, sign, seal and
Finished each cost two turns, while the post-Finished tail costs one.
[`WriterTurns.joined` and `.joined_single`](Atlas.KeySchedule.ActivePairWriterTurns.fst)
give the corresponding installed-client runners. These local bounds
still require alignment at the selected drive and comparison at its
smaller successors. [`LaterDrive.checked_at`](Atlas.KeySchedule.ActivePairLaterDrive.fst)
transports the two client journal contracts to actual successor branches,
including across intervening actions on unrelated sessions.

The open comparison concerns **nonclosed** issued receipts: the native
first bad report must be charged to a fresh verification by the same Core
controller, within its turn and sequence bounds. The Core advantage bound
cannot be substituted for that comparison.

The online equality does require a **local dispatch law**: on an aligned
live client prefix, the provisioned kernel must return the particular native
read, drain, probe or ClientHello write. The [step proof](Atlas.KeySchedule.ActivePairOfferSteps.fst)
derives the cursor, public reply, FIFO consumption, CH/SH checkpoints and
masked-world commit from those operations; it does not assume a score
inequality. [`ActivePairOfferStartup.selected_exact`](Atlas.KeySchedule.ActivePairOfferStartup.fst)
integrates that equality over the three startup draws, using the same public-share
table as the negotiated flight. Failed startup has no flight. This theorem
starts **at** the selected startup and compares a test of the selected plan;
it does not say that this test dominates the native authentication event.

[`ActivePairServerTailSteps.start`, `exact`](Atlas.KeySchedule.ActivePairServerTailSteps.fst)
relate server Finished production and each subsequent drive to the online
server continuation. An interrupted write or final tick closes the drive;
otherwise the server installs application write keys, probes, and reads with
the client handshake traffic key at sequence zero. A CCS read preserves the
model and returns to the probe with its actual buffered suffix. An accepted
client Finished on the last tick still reports exhaustion, not success.
`accepted` proves that even then the native state records client Finished,
installs the application read key at sequence zero, and emits the verification
milestone.
[`ActivePairServerTailSchedule.native`](Atlas.KeySchedule.ActivePairServerTailSchedule.fst)
proves equality of continuation expectations at each such drive, including
the intervening scheduler choices. Its test sees the writer phase and redacted
boundary, not the native monitor. This is a local equality, not an induction
that scores the first fresh client verification. The negotiated controller
now stops rather than delegating an unhandled boundary to a supplied fallback.

[`ActivePairEarlyPeer.received`](Atlas.KeySchedule.ActivePairEarlyPeer.fst)
proves that the *native resumed* pair-hit score is zero if the tracked
client cursor has already received a ServerHello after the guessed client
startup and at or before the guessed server action (before executing it).
It reconstructs the first bad acceptance from each putative winning history
and applies `ActivePairClientLock.guarded`; it does not assume that the
server guess was reached or that resumption chooses the same action again.
It uses the native client step and successor-consistency contracts and a
valid chronology at the cut. It applies to nonmatching peer hellos too.

[`ActiveSessionNames.real`](Atlas.KeySchedule.ActiveSessionNames.fst)
recovers each allocated session's start name and intended point from the
public log on every native branch, including disconnected sessions and
unregistered client names. [`ActivePairFlightTools.at_guess`, `provision`](Atlas.KeySchedule.ActivePairFlightTools.fst)
use those names, not a reverse lookup by point. A selected protected pair
with a bounded nonempty server chain resolves even after masking the two
locals. The negotiated flight uses the chain from the selected server
configuration, the client configuration's trust parameters, the configured
certificate workspace, the negotiated record algorithm, and the server
alias's signer. Its opener agrees with the native one up to `b.actions`;
this provisioning lemma does not itself bound a reachable sequence number.

The experiment-level composition above accounts for the remaining stop cases
and substitutes the Core bound for the native residual. Instantiating dispatch
for the same provisioned byte-driven kernel remains open.

[`ActivePairDrainResume.exact`](Atlas.KeySchedule.ActivePairDrainResume.fst)
does the same for standalone drains with installed server handshake traffic.
It reconstructs the next driver cursor even when its tick budget expires
on delivery. A delivered Certificate or CertificateVerify does not consume
a second record sequence number; Finished installs the new read epoch at
sequence zero. The reconstructed transcript uses the consumed prefix of
the buffered plaintext, with equality to native serialization proved by
the wire parser's round trip.

[`ActivePairControllerRounds`](Atlas.KeySchedule.ActivePairControllerRounds.fst)
alternates a selected operation with sampling its continuation distribution.
Mapping the continuation preserves the operation's oracle program, so a
winning verify stops before the interleaving is sampled. Its suffix budgets
two turns per such round. This does not establish how many rounds a native
execution needs; a split waiting read is not a single selected operation.
On the native side,
[`ActivePairJournalFuel.exact`](Atlas.KeySchedule.ActivePairJournalFuel.fst)
replays the full chronological distribution with at most one selected
drive per remaining action. It includes failed drives, early strategy stop
and arbitrary intervening actions, without resampling any selected choice.
The still-missing bound concerns target turns per reachable native drive.

[`ActivePairVerifyResume.exact`](Atlas.KeySchedule.ActivePairVerifyResume.fst)
handles the nonwinning branches of the local Finished check: after a
failed check or a successful check at a previously produced digest, the
controller score equals the score after the actual native scheduler runs
to the next selected drive or stop. The shadow scheduler receives only the
public reply; the actual acceptance journal is retained on the proof side.

Two distinct obligations remain before this yields native authentication:
connect the selected scheduler startup and its intervening public actions to
the checked setup on reaching branches, and show that the native selected-session continuation is bounded by
the Finished controller for the chronological first-acceptance event. Neither
is an assumption on the network adversary.

[`TrafficExpandBlock.block`](Atlas.KeySchedule.TrafficExpandBlock.fsti) proves
that the native AES-128 or ChaCha20 key, IV and Finished key are the specified
prefixes of three HACL* HMAC results. Their encoded inputs (including the
HKDF counter) have lengths 14, 13 and 19. The [three-query reduction](Atlas.KeySchedule.ActiveTrafficPRF.fst)
uses that separation to replace the outputs jointly and then applies online
MAC security. It needs no separate HKDF assumption for this hop.
[`ActiveTrafficWriter.matches`, `check_matches`](Atlas.KeySchedule.ActiveTrafficWriter.fst)
give the corresponding one-step equalities for server writes and client
checks. The remaining reduction must construct this continuation for the
whole adaptive TLS run and justify its SHT issuance in the ideal store. In
particular, the fresh-handle bound is **not** yet a bound on the probability
of a Finished report in the native experiment.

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
[`ActivePairForcedStartup.before_refresh`](Atlas.KeySchedule.ActivePairForcedStartup.fst)
also covers draws **outside** the original sampler's support. For any three
specified startup draws (including failures), the resulting client step
preserves the occupied client domain through the interleaved wait for the
guessed refresh. `rejected_refresh` proves that an issued ServerHello for
which the tracked client cannot resume contributes zero to the guessed
Finished event, using projection only on occupied slots.
For a matching refresh, [`ActivePairIssuedComparison.drive`](Atlas.KeySchedule.ActivePairIssuedComparison.fst)
carries the occupied-slot invariant through the live flight, conditional on
the selected endpoint operations agreeing with the reader and writer.
[`ActiveClassicalPendingDispatch.client`](Atlas.KeySchedule.ActiveClassicalPendingDispatch.fst)
discharges the pending client-key operation for the composed classical
endpoint, including derivation, installation, drain, and probe.
[`ActiveClassicalReaderDispatch.installed`](Atlas.KeySchedule.ActiveClassicalReaderDispatch.fst)
discharges installed client dispatch: certificate validation, CertificateVerify,
probe, drain and protected reads of arbitrary input. `at_cut` obtains the
reader's verification point from the client's actual start name and the
trusted directory, not from the server selected by the guess. The dispatch
lemma requires the configured name and read-budget tables to cover the
selected client, the leaf table to cover a wire certificate, and the action
budget to fit in 64 bits. On the server, [`ActiveClassicalWriterDispatch.after_finished`](Atlas.KeySchedule.ActiveClassicalWriterDispatch.fst)
proves agreement for application write-key installation, the scheduler probe,
and reads after producing Finished. [`ActiveServerFinishedIngress.native`](Atlas.KeySchedule.ActiveServerFinishedIngress.fst)
covers arbitrary input, including partial records and accepted client Finished
(which installs the application read keys).
[`ActiveClassicalLiveWriter.live`](Atlas.KeySchedule.ActiveClassicalLiveWriter.fst)
covers the preceding server flight through Finished, including randomized
CertificateVerify signing with the credential selected from the directory.
[`ActiveClassicalPairDispatch.dispatch`](Atlas.KeySchedule.ActiveClassicalPairDispatch.fst)
joins both client cases and both server cases for one endpoint. Its server
reader settings are fixed before the guess; the selected profile must agree
with them. [`ActiveClassicalHandshakeBound.sampled`](Atlas.KeySchedule.ActiveClassicalHandshakeBound.fst)
uses that dispatch in the outer guessing experiment. For `P = actions*(actions-1)/2`,
it replaces the `P * Hit.picked` term in `ActiveClassicalSampled.sampled` with
`P * ActivePairNativeSecurity.cost q`. The credential cost, collision-report
probability and `2*P*2^-256` nonce term are unchanged. The theorem averages
over the sampled setup and adversary coins; no target name or session is
fixed by the endpoint setup.

This bound is **conditional on provisioning**, not yet a theorem for a
particular Pulse build. Besides the primitive-game assumptions, it requires
the signing audit and endpoint projections for the remaining operations,
shared server reader settings, and directory and certificate coverage.
`ActiveClassicalHandshakeBound.provision` obtains the checked setup from
those residual laws. In particular, the caller no longer has to assume
them for the post-Finished reader itself:
[`ActiveServerFinishedInterpreter`](Atlas.KeySchedule.ActiveServerFinishedInterpreter.fst)
proves both projections and the signing-game law for that reader. The
reader handles the sequence-zero handshake key and IV corresponding to
the stored traffic secret; other states go to the supplied endpoint
continuation, not to a fabricated rejection. The client reader
uses `read_budget = None`: it follows the native cursor without a separate
table-size cutoff. The occupied-slot invariant, not a platform-specific
assumption about the maximum `size_t`, proves that native clocks fit.
There is no separate `2^64-1` cap on scheduler actions. The opener table
indexes by the low 64 bits of the record counter:
[`ActiveProtectedOpening`](Atlas.KeySchedule.ActiveProtectedOpening.fst)
proves that this gives the same decoded plaintext on every wire input.
It does not truncate endpoint state, authorize a send, or establish nonce
freshness after exhaustion. The classical profile still requires
`not TLS13.KEX.client_offers_hybrid`.
`make -j24 -C proofs/crypto/bridge verify-classical OTHERFLAGS='--z3refresh --ext optimize_let_vc'`
checks an opt-in Pulse KEX implementation with precisely that client offer
disabled. The server preference is unchanged. It checks the same KEX
interface, uses a separate cache, and exports `ClassicalSecurity.authentication`
and `ClassicalSecurity.application` without the build-flag premise. This
specializes the theorem to a profile; it does not discharge provisioning or
claim anything about the shipped hybrid client's security.
`indexed_application` carries this same authentication cost into the joint
application-key experiment, **assuming** a real/random gap bound at each
first-acceptance index. It does not discharge those gaps or prove record
confidentiality or integrity.

[`application`](Atlas.KeySchedule.ActiveClassicalHandshakeBound.fst) instead
sums the losses for first reports strictly before each acceptance index.
[`ActiveAppReportBudget.sampled_index`](Atlas.KeySchedule.ActiveAppReportBudget.fst)
averages over the actual scheduler cuts, setup, and adversary coins, charging
only newly issued address pairs. Each witness must relate the resumed native
nomination to a bounded, ordered SSProve program started with both addresses
vacant. Its charge includes `collision(initial store size + fuel)` and twice
the probability that the coupling fails. No bound on that failure probability
for the concrete endpoint follows from the accounting.

[`ActiveAppCoreTest.computational`](Atlas.KeySchedule.ActiveAppCoreTest.fst)
performs a computational hop on each side of the terminal test, rather than
requiring a statistical coupling of real traffic secrets to uniform rows.
The same bounded Core prefix produces the optional nomination in both
programs. A present nomination causes both programs to read the two selected
outputs; only the response given to the distinguisher changes. A missing
nomination contributes zero in this *filtered* game. Each real-to-simulator
hop pays the SSProve primitive cost for the prefix plus two queries.
`ideal_score` proves that the simulator reads the two installed rows on a
present nomination and that neither the reads nor the final distinguishing
test change the prefix distribution. `adaptive_middle` bounds that gap by
the expected output-store collision charge. Only **in the simulator** is the
execution split: the target addresses may depend on the prefix at that cut,
must still be vacant there, and must be issued in order without the suffix
reading their values before the challenge. Other sessions may continue to run.
`computational_application` combines these bounds with authentication, without
requiring a coupling between real keys and ideal rows. `native_exact` derives
**both** real-Core test scores from a single relation between real executions:
the native nominee and acceptance index determine the public history, client
ID and output addresses; only a present target requires the two corresponding
honest real-Core rows. A stopped Core branch can match an absent target, not
a present one. `sampled_bound` averages over the actual setup and adversary
coins. The outstanding witness is an executable Core prefix and suffix for
the concrete scheduler, with this real-only simulation and the simulator's
access and issuance properties. Conditioning the computational hops on the
actual private state *after* first issuance does not supply that witness.
[`installed_schedule`](Atlas.KeySchedule.ActiveAppCoreTest.fst) proves the
real-row part for a matched flight: starting from the combined DH state, the
nine checked no-PSK commands install both rows at the nominated addresses.
It does not establish that state, or preservation of the rows, in a shared
store under arbitrary interleaving.

**Record privacy with independent material.**
[`ActiveRecordPrivacy.security`](Atlas.KeySchedule.ActiveRecordPrivacy.fst)
compares two one-direction AEAD oracles. The real oracle decrypts every
submitted packet. The ideal oracle encrypts zeros of the same inner length,
delivers the original inner plaintext on an exact nonce/header/ciphertext
lookup, and rejects unlogged opens. Both refuse nonce reuse on seal. For
`q` adaptive queries and a uniformly sampled key and IV, the final-bit gap
is at most `q * eps_INT-CTXT + eps_privacy`. The latter is a seal-only,
nonce-respecting real-or-zero primitive advantage; the IV can be public.

[`ActiveRecordDuplex.sampled`](Atlas.KeySchedule.ActiveRecordDuplex.fst)
extends this comparison to **one interleaved adversary** and two independent
directional key/IV pairs. Both IVs are public. Each reply can determine the
next direction, query, or final bit. Two single-key replacements give a gap
of at most `2 * (q * eps_INT-CTXT + eps_privacy)` for `q` total requests,
averaged over independent adversary coins. When the reduction must simulate
the other real direction, [`ActiveRecordOpener.concrete`](Atlas.KeySchedule.ActiveRecordOpener.fst)
agrees with native open even on out-of-range packets; these are not excluded
from the adversary's requests.

[`ActiveRecordDuplexCommit`](Atlas.KeySchedule.ActiveRecordDuplexCommit.fst)
connects individual canonical transitions to that oracle. A committed data
or close-notify send returns the wire ciphertext, updates the sender's log
at commit, and leaves the opposite direction's log alone. A successfully
decoded protected record opens to an inner plaintext that parses as the
accepted message. The latter implication says nothing about unsuccessful
native reads.

This is still an independent-material oracle theorem, not the installed TLS
channel. The installation-time key replacement must preserve matching peers'
shared material and cover use before nomination. Native sends and reads,
including short writes, alerts, refusals and sequence exhaustion, must refine
the duplex experiment.

Conversely, `actual` reconstructs the successor and cursor of an enabled
native startup from its recorded draws. The Pulse `try_start_handshake_traced`
contract pins the unused classical hybrid-public bytes to the initialized
buffer, so this is equality of states, not just equality of ClientHello
bytes. This is one phase of the scheduler, not a complete kernel.

[`ActiveClientHelloStep.generates`](Atlas.KeySchedule.ActiveClientHelloStep.fst)
constructs the native write step for the enabled ClientHello action. It
derives the 1766-byte buffer bound from the generated serializer, rather
than assuming that the packet fits. The journal reflects logical production
even when the peer sees a truncated prefix. [`ActiveClientProbe`](Atlas.KeySchedule.ActiveClientProbe.fst)
constructs the no-action probe: it reuses the same fuel for a permitted read
and fails without reading at a prohibited epoch.
[`ActiveClientDrain`](Atlas.KeySchedule.ActiveClientDrain.fst) constructs a
complete native drain from the pending plaintext alone. An incomplete or
blocked message stays buffered. A delivered tail message is followed by a
terminal probe, and a Finished verification is reported by comparing the
actual journals. `actual` proves that every valid drain from that state has
the same successor, cursor, public I/O and milestones. These generators
do not supply a complete two-role network read/write loop.

**Cost of guessing an acceptance.** [`ActiveCutGuess.authentication`](Atlas.KeySchedule.ActiveCutGuess.fst)
proves `Pr[bad] = actions * Pr[hit]` for any fixed kernel and adaptive strategy.
The guess is an action position chosen independently **before** the run;
`hit` tests whether the earliest offending first acceptance occurs there.
The witness names the actual client and its strictly earlier history, not
a partner supplied to the game. Refusals and disclosures occupy positions,
an early stop cannot create a hit, and zero actions give zero authentication
failure. This accounts for guessing a cut, not embedding a signing or DH
challenge or bounding the probability of the selected event.

[`ActiveCredentialCount.sampled`](Atlas.KeySchedule.ActiveCredentialCount.fst)
bounds routed credential operations by `work + actions` on the actual
chronology. Each attempted signature, including failure, consumes one
operation; each disclosure or first-acceptance report consumes at most one
per action. This bounds the routed trace, not all continuations of a
yet-to-be-constructed oracle program.

**Shared Core execution.** [`ActiveSharedSlots.generate` and
`retained`](Atlas.KeySchedule.ActiveSharedSlots.fst) concern the actual checked
`Generate(29)` handler: on a normal return the public share indexes a resident
private seed with that public image. This remains true after an arbitrary
adaptive Core continuation, even if another generation overwrites the slot.
It is the public image, not the seed, that is preserved. `suffix` also preserves
all previously occupied slots from any state with well-formed exponent slots.
[`ActiveSharedFlight.installed`](Atlas.KeySchedule.ActiveSharedFlight.fst)
executes one public Combine and nine no-PSK derivations on the original shared
store, including cached derivations. Its DH premise is significant: the handle
must be fresh or already contain the honest native value. A first Combine with
a then-absent peer exponent can cache a dishonest row; a later generation
does not upgrade it. Slot persistence does not discharge that premise.

[`ActiveSharedFlight.pair_issued` and `pair_cost`](Atlas.KeySchedule.ActiveSharedFlight.fst)
use the same two checked generations with an arbitrary adaptive Core program
between them. At the second generation, a returned share absent from both
ends of every earlier DH log entry rules out a cached row for **any** peer.
For a matched observation the installation program then produces the two
honest application rows. The exception is charged against the actual state
before that generation: [`ActiveSharedPreplay`](Atlas.KeySchedule.ActiveSharedPreplay.fst)
sums the X25519 public-image point probabilities over the logged endpoints.
This is not a uniform 256-bit guess bound. Nor is the intervening Core program
yet an interpretation of the native scheduler.

[`ActiveSharedRefresh.native`](Atlas.KeySchedule.ActiveSharedRefresh.fst)
bounds the probability that a classical server refresh actually issues a
share in that list, for any fixed pre-call Core store and RNG history. The
seed is bytes 32–63 of the native 128-byte draw; failed draws contribute
zero, and a successful draw need not produce a receipt. The attempted-hit
probability is exactly the checked-generation probability times the
history-dependent RNG success probability. This does not identify the
joint law of the store and native history at an adaptively selected cut.
`ActiveSharedRefresh.peer_preplay` also bounds issuance for an arbitrary
selected X25519 peer share, with no witness that a client generated it.
`ActivePairHelloGame.peer_receipt` proves the buffered reply in both DH
branches: rejection issues nothing; acceptance uses the actual capped
ServerHello bytes and status. This is a native law, not a public test for
DH rejection. Core's total `DH.completion.shared` returns zero on rejection;
using that zero as a successfully derived native secret would be incorrect.
`ActiveClassicalRefreshCut.arbitrary_peer_cut` instead has the Core
continuation test the supplied share using a fixed public probe scalar.
Its two successor marginals are unconditional; the receipt comparison pays
only if this validity bit differs from the native draw's bit. Rejection by
both is a matching failure, not an exception. `honest_probe` rules out the
discrepancy for honest public shares. A useful bound for arbitrary shares
still needs an X25519 validity theorem, or another simulation of rejection.
[`ActiveClassicalRefreshCut.cut`](Atlas.KeySchedule.ActiveClassicalRefreshCut.fst)
does construct the **one-step** joint execution at a given selected classical
server drive. Its common sample is the native 128-byte attempt. One projection
is the complete `ActiveChronology.step` successor, including the public reply
and private history; the other has the law of the checked Core turn, including
its updated exponent store. Receipts agree on every draw, including failure,
not just conditional on successful transmission. The kernel dispatch is
proved for this branch rather than assumed.

[`ActiveClassicalStartupCut.cut`](Atlas.KeySchedule.ActiveClassicalStartupCut.fst)
proves the corresponding one-step result for a selected client startup drive.
The joint sample includes all three fallible draws. The checked store records
a successful X25519 draw even if another draw fails and no offer is issued.
For an issued offer, [`ActiveSharedStartup.retained`](Atlas.KeySchedule.ActiveSharedStartup.fst)
preserves the occupied exponent slot and its public image through arbitrary
checked Core work. This does not assume that the adversary forwards the offer,
or establish that the intervening Core work simulates the native scheduler.

[`ActiveOfferRefreshNative.prefix`](Atlas.KeySchedule.ActiveOfferRefreshNative.fst)
connects these drives on a single joint path, starting at a selected client
startup. The checked program spends at most two Core queries. It follows
interleaved scheduler actions and the client's cleartext offer phases until
the pending action is exposed; a distinct server's selected X25519 refresh
uses the actual peer bytes and the failure policy at that history. If the
action is not selected, native resumption still executes the pending action.
On selection the native endpoint and Core use the same refresh draw. The
two marginal laws are unconditional. On the *same* supported paths,
`ActiveOfferRefreshNative.replies` also identifies the bytes, status and
issued transcript with the native quantum unless the two X25519 validity
bits differ. This comparison does not require a credential-source witness.

[`ActiveOfferRefreshCommit.prefix`](Atlas.KeySchedule.ActiveOfferRefreshCommit.fst)
continues that comparison to the next drive of either selected endpoint (or
termination). Its two-query Core program retains the refresh RNG success bit
internally: even when the network sees a rejection, the reduction can account
for the right RNG event. Outside validity disagreement, the reconstructed
world has the native law for every test of the redacted next boundary, using
the actual remaining fuel. The native marginal includes skipped paths; the
boundary comparison concerns attempted refreshes. It does not interpret the
next protected drive or establish client acceptance.

[`ActiveOfferProtectedBoundary.experiment`](Atlas.KeySchedule.ActiveOfferProtectedBoundary.fst)
binds this prefix to one Core program. An issued refresh commits DH and reads
the two handshake keys *before* more scheduler actions. The program then
samples the next boundary from the reconstructed world. When the negotiated
handlers are available, it starts the existing protected client setup,
reader, and server writer there, without sampling a second refresh or giving
the controller an exponent. A rejected refresh resumes without handshake
keys; unhandled cases have explicit continuations rather than a success
default. The program uses at most `12+q` Core queries if the fallbacks use
at most `q`. `real` identifies the selected controller's Finished test;
`ideal` bounds its ideal score under the label/MAC assumptions when the
shared ideal store satisfies the stated fresh-slot conditions. Neither
lemma yet identifies that test with first native acceptance for every path
or establishes those ideal-store conditions along the composed experiment.

[`ActiveOfferKeyBoundary.keys`](Atlas.KeySchedule.ActiveOfferKeyBoundary.fst)
identifies the stamped program's two handshake answers and its exact Core
store after derivation on a matching, transcript-compatible issuance from
the initial store. The continuation resumes from this store, not a fresh one.
[`ActiveOfferAcceptanceBoundary.replay`](Atlas.KeySchedule.ActiveOfferAcceptanceBoundary.fst)
bounds the native probability of the first bad report charged to `(i,j)`
from a jointly tracked, waiting post-issuance state by the real Core replay
on its agreeing committed copy. If the original controller has `turns`
rounds, the controller at the sampled boundary uses `turns-1`: drawing
the boundary used one round. This is a conditional **suffix** comparison;
it does not assume that a missing flight or an unmatched prefix has zero
score. A global bound still needs to establish the entry and dispatch
conditions, or account for their failure, on the actual path distribution.

[`ActiveOfferHandlers.experiment`](Atlas.KeySchedule.ActiveOfferHandlers.fst)
instantiates the protected controller from the client profile, the server's
initialized leaf chain, and the actual start names, rather than assuming a
handler callback for the negotiated suite. In particular the post-Finished
record decoder is selected **by suite**; AES-GCM and ChaCha20-Poly1305 do
not share a decoder. `at_guess` proves that lookup returns the same
certificate verifier and writer as `ActivePairFlightTools.selected` at a
tracked, selected cut with a provisioned client and bounded server chains.
The table does not identify aliases merely because their public points match.
[`ActiveOfferCoverage.covered`](Atlas.KeySchedule.ActiveOfferCoverage.fst)
lifts that conclusion over the entire sampled startup and interleaved offer
prefix from a tracked, named client cut. Under the stated native setup and
guarded signing projection, every selected refresh has the correct handlers.
The bounded-directory premise is on the setup, not on adversary-selected
bytes: nonempty chains follow from the actual certificate-key parser.

[`ActiveOfferValidity.difference`](Atlas.KeySchedule.ActiveOfferValidity.fst)
bounds the gap in either direction for a Boolean test of the redacted next
boundary. Its cost is an expectation over the *actual* offer path. A skipped
refresh costs zero; a selected peer costs the probability of RNG success at
that history times the probability that a fresh 32-byte scalar's validity
bit differs from the fixed probe on that peer. `exact` proves this is the
probability of the mismatch event, and `classified` proves its contribution
is zero for the curve class of `X25519CurveGuard.check`. This does not treat
unclassified inputs as impossible or give a negligible bound for the twist.

For the **targeted authentication score**, the positive-charge histories
are narrower than the full experiment. [`ActiveOfferReachability.classical`](Atlas.KeySchedule.ActiveOfferReachability.fst)
proves on the joint law that a selected refresh at an offer boundary with
positive native `(i,j)` charge never has a probe mismatch. `paths` preserves
the exact native start at index `i` (including `None`), offer cursor and
remaining action budget. `charged_at` uses the report's existing guard to
deduce that the selected peer equals the public share of that very startup
draw and that an issued receipt starts live client setup. This is not an
honest-share restriction on scheduler inputs, nor a zero discrepancy claim
for arbitrary record or application-key observations.

[`ActiveOfferIssuedEntry.supported`](Atlas.KeySchedule.ActiveOfferIssuedEntry.fst)
also rules out missing plans at positive-charge offer boundaries under the
native preplay-dispatch and named-configuration premises. It recovers the
server credential by its recorded start name and the buffered endpoint for
that exact source and clock. For an issued draw at such an entry, `issued`
constructs the joint native state after the actual drive, with the same
receipt, transcript, handle and decoded handshake answers. No server is
selected retrospectively by searching for a matching Finished.

[`ActiveOfferChargedMass.classical`](Atlas.KeySchedule.ActiveOfferChargedMass.fst)
gives an **equality** for the native first bad report charged to `(i,j)`,
starting at the viable guessed client-start drive. Its right-hand side is
the expectation on the same joint paths used by the Core program: an
eligible guessed action uses its native continuation with the sampled
refresh outcome; other boundaries contribute zero. This zero comes from
the chronological report proof, not a change to the scheduler. The equality
accounts for native mass; it does not itself replace the continuation by an
ideal Finished experiment.

[`ActiveOfferIssuedEntry.classical`](Atlas.KeySchedule.ActiveOfferIssuedEntry.fst)
sharpens that equality: only paths on which the guessed drive **issues a
ServerHello** contribute to the native report probability. The expectation
still ranges over every draw; it is the score, not the draw law, that is
zero on unissued paths. Issuance is read from the receipt, not inferred
from successful network output: an output cap can leave issued bytes pending.

On a matching issued path,
[`ActiveOfferKeyBoundary.native_keys`](Atlas.KeySchedule.ActiveOfferKeyBoundary.fst)
identifies the answers and post-derivation store of the real Core route.
Separately, [`ActiveOfferIdealWait.protected`](Atlas.KeySchedule.ActiveOfferIdealWait.fst)
bounds the Finished test **from the initial ideal output store**. The next
network boundary may depend on the committed public reply. Its distribution
does not depend on either fresh handshake answer, so it can be averaged
outside both answer draws, without assuming that it has total mass one.
Neither lemma proves that the executable ideal prefix reaches that store
with the matching peer on every path; positive *native* report probability
is not an executable test for use in the ideal experiment.

[`ActiveClassicalHandshakeBound.checked_real`](Atlas.KeySchedule.ActiveClassicalHandshakeBound.fst)
now bounds that native `(i,j)` report probability by the success probability
of **one executable real Core program**. It starts at the named, viable
client drive, uses the same startup and refresh draws, reads the issued
handshake answers, then resumes the scheduler after the committed server
reply. The program uses at most `12 + q` Core queries if both fallback
continuations use at most `q`. The checked-endpoint specialization discharges
the per-drive dispatch and directory premises of
[`ActiveOfferRealBound.real`](Atlas.KeySchedule.ActiveOfferRealBound.fst);
it still assumes a provisioned endpoint and the stated chronological cut.
This is a one-sided real-program comparison, not yet a primitive-advantage
bound. In particular, the query budget alone says nothing about the
success bit of an arbitrary fallback in the ideal experiment.

[`ActiveOfferPublicPeer.shadow`](Atlas.KeySchedule.ActiveOfferPublicPeer.fst)
establishes an invariant useful for that ideal-side proof: on every supported
outcome of the executable startup wait, the cursor either retains the
original public X25519 share or has no share. This includes early reads,
partial writes and failed startups. `matches` checks that retained share
against the selected server peer; `matched` proves that a successful check
identifies the public key returned by the original Generate. It does not
consult native history or restrict the network scheduler. The real bound
above is for the **guarded** program: `ActiveOfferPublicPeer.preserves`
proves that every path with positive targeted native report mass passes both
the public peer check and the issuance check. Zero-mass paths need not pass.
On the ideal side, [`ActiveOfferIdealWait.issued`](Atlas.KeySchedule.ActiveOfferIdealWait.fst)
bounds the actual continuation after matching, committed issuance when the
selected plan has handlers. It starts from the store containing both generated
exponents and includes Combine, both handshake-key reads and the resumed wait.
[`ActiveOfferIdealWait.ideal`](Atlas.KeySchedule.ActiveOfferIdealWait.fst)
lifts this bound over the entire executable program at the cut, with both
fallbacks returning false. The Generate-only prefix correspondence preserves
the mapping and output stores; the averaging includes skipped refreshes,
failed draws, rejected shares and absent handlers. These cases are not
conditioned away.

[`ClassicalSecurity.checked_cut_authentication`](profiles/Atlas.KeySchedule.ClassicalSecurity.fst)
composes the guarded real and ideal comparisons for the **same** 12-query
program. For a named, provisioned, viable start and guessed pair `(i,j)`,
the native first-report probability is at most `ActivePairNativeSecurity.cost q`:
the Finished-label and tag bound plus the D-pattern preprocessing, Core
hybrid and output-simulator costs. The primitive
assumptions are for this program, with `m.limit >= 24`; the Finished query
budget is the reader turn bound for the native action limit. This is a bound
at one chronological cut, not yet an unconditional bound for sampled Pulse
executions or a replacement theorem for application traffic secrets. There
is no separate refresh-DH preplay charge at this cut: `initial_fresh` starts
from the empty store. This does not remove the native prediction terms.

[`ClassicalSecurity.guarded_authentication`](profiles/Atlas.KeySchedule.ClassicalSecurity.fst)
lifts the cut bound to the sampled `Authentication` experiment. A client
whose start name has no credential remains in the scheduler: its intended
point stays absent throughout that session, so it contributes zero to a
protected first report at the guessed positions. A repeated drive after
startup contributes zero to the startup guess. The proof averages the other
cuts, then sums over ordered position pairs before averaging setup and
adversary coins. With `P = pairs 0 b.actions`, the bound is the expected sum
of credential-signature costs, the transcript collision probability,
`P * cost q`, and `2 P * 2^-256`. It requires the checked setup's projection
and signing-monitor contracts and the primitive bounds for the guarded
programs; it does not instantiate those contracts for an arbitrary Pulse
driver.

`guarded_application` and `guarded_nominated_records` use this same
authentication bound. They still require `ActiveAppCoreTest.coupled_at`
for each eligible issuance index: the real application rows and the two
ideal replacements must correspond to the same native execution and
nomination. The record theorem starts its duplex script **after** nomination.
Neither theorem establishes security of native application traffic that
begins before nomination.

[`ActiveOfferSchedule`](Atlas.KeySchedule.ActiveOfferSchedule.fst) uses the
selected server's peer bytes and issued ServerHello transcript as inputs to
`Combine`. `keys_at` gives the actual two handshake-key answers for a matching
startup share from an initially fresh Core store; `authorized` proves parser
compatibility from the selected server's consistent state. `initial_fresh`
rules out DH preplay for this two-Generate prefix from the initial store;
`preplay_bound` instead averages the public-image charge over the actual
pre-refresh stores for an arbitrary starting store. `matching` establishes
application rows on matching checkpoints returned by a later continuation.
None of these results identifies that continuation with the protected native
scheduler through acceptance or first installation.

[`ActiveAppAfterReads`](Atlas.KeySchedule.ActiveAppAfterReads.fst) connects
one native server Finished production to the real application rows without
restarting `Combine` or rerunning the handshake derivations. `interleaved`
starts at the store left by `keys_at`: every normal return from intervening
checked Core work extends that store and preserves its invariants.
`scheduled_rows` uses the selected server writer's actual plaintext Finished
body (even on a capped write) and the retained hello transcript. For matching
local receipts the native drive reports production, and the two application
Expands give that report's client and server traffic secrets in the extending
store. Existing rows may be reused. For this production, `issuance` identifies
the first-report index in every supported chronological successor: it is this
drive's position if neither endpoint previously reported the address pair,
and the previous position otherwise. Later ticks cannot change that index.
This is a **real-game, one-drive** correspondence; it does not construct the
joint law of native and simulator executions through nomination.

For the same two Expands, `ideal_suffix` bounds the ideal output test from
an honest simulator master at the address already fixed at ServerHello.
It requires vacant application addresses and a bounded continuation that
does not read the protected outputs. The real store extension is not evidence
of ideal vacancy or of those access restrictions.

In the ideal game, [`ActiveAppPlanGame.combined_wp`](Atlas.KeySchedule.ActiveAppPlanGame.fst)
starts with the two generated shares in the component store. It runs the actual
`Combine`, seven handshake derivations and two `GetOutput` calls. On a normal
return the continuation receives both answers, the simulator retains the honest
master, and the external store is coherent with its original CAT and SAT tables
unchanged. A missing output aborts; the proof does not assign it a dummy key.

[`ActiveAppIdealInstall.after_combine_cut`](Atlas.KeySchedule.ActiveAppIdealInstall.fst)
starts that program with empty external tables and samples a compatible Finished
checkpoint **after** the two answers, without giving the prefix the later
transcript. Every supported cut satisfies `ActiveAppCoreTest.at_cut` for the
two application Expands and an address-filtered nomination continuation. The
continuation must be bounded and must not read either protected output. A
collision or interrupted second Expand need not produce a nomination. The
filter applies to the eventual nomination, not the scheduler's earlier choices.
`terminal_installed` derives terminal installation from this cut certificate;
it is no longer an independent premise of `certified`.

This proves the ideal branch for a sampled checkpoint, **not** that the
concurrent native scheduler implements that sample. In particular, another
session can issue application rows between ServerHello and Finished.
`interleaved_pair` proves that both Expands of an honest, disjoint pair preserve
the protected master and the two vacancies even when they update the same CAT
and SAT tables. It does not require the other pair to be fresh.
`earlier_issuance` derives this disjointness from native chronology when the
other pair was reported in an earlier tick and the protected pair has not yet
been reported: sharing even one directional address would imply sharing both.
What remains is to match the actual Core operations to those reports on the
same run, including ticks without a report and repeated reports.

On the real side, [`ActiveAppAfterReads.production_joint`](Atlas.KeySchedule.ActiveAppAfterReads.fst)
pairs a matching native server Finished drive with the two checked Core
Expands. Both projections are exact distributions. The shared store remains
valid, extends the previous one, and contains rows for all tracked server
productions in the resulting history. This step requires the matching hello
receipts and a resident handshake prefix; it does not cover an arbitrary
peer share. It does not require the two application addresses to be new.

[`ActiveAppQuiet.public_accounting`](Atlas.KeySchedule.ActiveAppQuiet.fst)
proves for the whole adaptive native experiment that public replies determine
slot liveness, the next slot, and the remaining ingress, egress and work
budgets. A partial write charges the reserved capacity, not the number of
bytes emitted. `paired` matches an administrative action or a refused drive
with a zero-query Core return, preserving all rows and advancing the online
monitor, including disclosure under an alias.
`public_turn` obtains the point from the first certificate for that name in
the public setup and calls the scalar disclosure function only for an actual
corruption action. Equal points are therefore treated as the same disclosure
even when their certificate encodings differ.
[`ActiveAppClientTicket.paired`](Atlas.KeySchedule.ActiveAppClientTicket.fst)
does the corresponding step for a selected native client Finished check.
It compares the received tag to the handshake-key calculation. A mismatch
produces the failure reply and no verification; a successful out-of-profile
check still consumes the client's first-verification slot. In profile, the
ticket uses the validated leaf, the two shares and the transcript through
Finished, without computing or reading the application secrets. This step
assumes the handshake traffic key is already available.
[`ActiveAppNominationJoint.online_terminal`](Atlas.KeySchedule.ActiveAppNominationJoint.fst)
shares the adversary's public nomination draw. It preserves both marginals
even on authentication failures; off failure the selected address ticket
agrees with the native first verification. The monitor compares no application
secrets. The remaining obligation is a joint scheduler **before** that draw:
accounting for the public schedule alone does not simulate the replies or
Core calls made by an enabled endpoint.

`charged_simulation` converts such a pre-nomination law to `ActiveAppCoreTest.coupled`,
without requiring every server production to have honest Core rows. For a
chosen predicate on productions, it suffices to install and preserve honest
rows for the tracked ones. Both marginals still include every execution. The
exception is a native authentication failure, an uncovered saved candidate,
or a stopped Core execution paired with a valid native nomination. These
exceptions must be bounded; choosing a predicate is not a freshness filter.
`exception_mass` gives the exact charge before nomination: the probability
of native failure or an uncovered candidate, plus the expected probability
of a valid nomination on the remaining stopped paths. A stopped run with
only invalid nominees contributes zero to that second term. The two terms
are disjoint, not two separate charges for the same failure.
In particular, a server may produce Finished for an attacker-chosen share:
`TLS.Core.combine` marks its DH row honest only if the peer exponent is also
present. A ledger demanding honest rows for *all* productions cannot be
justified merely because the server is honest.
`ActiveAppAfterReads.other_writer` handles a selected server writer whose
parsed ClientHello does not offer the tracked X25519 share. It retains the
native ciphertext prefix and status, including transport failure on a short
write and fuel exhaustion on a complete write. The monitor advances and the
tracked ledger is unchanged; no application read or write is needed for this
turn. This does not establish how the scheduler obtained that connection's
handshake traffic key.

[`ActiveAppShareOrigin.sampled`](Atlas.KeySchedule.ActiveAppShareOrigin.fst)
traces each saved in-profile candidate's share to its own native client
startup, via the accepting client's Finished journal. The tracking
predicate can therefore depend on the history rather than guessing the
nominee's share in advance. This establishes origin by acceptance, **not**
origin before server production. `preplayed` records whether any client
startup issued a share appearing in an earlier server Finished production;
`advance` preserves the ledger of previously tracked productions on every
turn without such a hit. The per-index `application` bound charges native
authentication failure or a saved candidate on a preplayed trace, plus the
disjoint stopped-path residual above. It still requires the real
pre-nomination joint law and the ideal certificate for the same program.

[`ActiveAppShareRounds.nomination`](Atlas.KeySchedule.ActiveAppShareRounds.fst)
bounds that native alarm by the authentication-failure probability plus
`expense`. On the actual adaptive schedule, `expense` sums charges in
expectation up to the first preplay or termination. A charge is incurred
only on an enabled drive of a live client that has not yet started. Fix the
entire prior history: the charge is the probability that a fresh X25519
public share lies in the list from prior server Finished productions.
[`ActiveAppShareRisk.image_bound`](Atlas.KeySchedule.ActiveAppShareRisk.fst)
bounds this by the sum of the public-share point probabilities, including
repetitions. This is not the point probability of a 256-bit private seed.
The proof permits failure on any of the three startup draws and makes no
independence assumption about the attacker's schedule. This accounts for
preplay, not the separate stopped-Core residual.
`ActiveAppShareRounds.application` uses that charge directly: the per-index
gap is at most `Test.cost r + 2 (Pr[authentication failure] + expense +
expected stopped-Core residual)`. It needs the client projection only on
reachable endpoint states. The pre-nomination coupling and certification
of its Core program remain premises; the bound is not yet a theorem about
the installed native record channel.

[`ActiveAppStartupLedger.startup`](Atlas.KeySchedule.ActiveAppStartupLedger.fst)
couples the selected client's actual drive to checked generation. The same
draw determines its public reply, RNG history, monitor update and exponent
slot; failure does not discard either marginal.

For a server answering an arbitrary X25519 wire share,
[`ActiveAppPeerFlight.native_issuance`](Atlas.KeySchedule.ActiveAppPeerFlight.fst)
starts from the exponent table **after** the sampled server write. Off a
prior DH-handle hit and a public-probe mismatch, the checked refresh receipt
equals the native receipt. For an issued, bounded transcript accepted by the
checked parser, the server-oriented `Combine`, all seven handshake derivations,
and the CHT/SHT reads give the Atlas traffic secrets to any continuation.
The final store is independent of that continuation and retains the master
row. The three rows inherit the DH honesty bit: the peer exponent need not
be resident. This is byte correspondence, **not** secrecy for an unowned peer.
[`ActiveAppPeerCombine.accepted`](Atlas.KeySchedule.ActiveAppPeerCombine.fst)
handles cached DH separately: it preserves the old row, without asserting
that its bytes equal a fresh native calculation. Neither exception is a
restriction on the attacker; their mass still has to be accounted for when
composing the online game.

[`ActiveAppRefreshLedger.refresh`](Atlas.KeySchedule.ActiveAppRefreshLedger.fst)
gives one joint distribution for the selected scheduler drive and the checked
refresh, including failed draws, refusals and partial writes. The private
joint witness marks both exceptions without telling the strategy whether
either occurred. Its prior-hit probability is bounded by the charge on the
pre-drive store, and its probe-mismatch probability is exactly that of the
128-byte draw at the current RNG history. Even on marked paths the scoped
ledger is preserved and the native monitor advances. Startup and refresh
both preserve previously issued exponent slots, including when a repeated
public share overwrites its exponent. This means *an* exponent with the same
public image is resident, not that the private bytes are unchanged.
`ActiveAppPeerFlight.turn` gives the unconditioned Core marginal after
continuing the refresh with handshake reads or the non-selected continuation.
It needs at most eleven Core calls beyond the continuation: generation,
combination, seven derivations and two reads.
`ActiveAppRefreshLedger.clocked_refresh` couples that readback and the native
drive in one law. The controller records `(128, success)` at the RNG branch:
a successful draw can still produce a failed network reply. For an issued,
in-budget transcript that parses, `ActiveAppPeerFlight.resident` proves the
checked reads return normally from the actual DH row, including on cache hits
and native probe disagreements. This is a statement about **Core**, not an
assertion that a rejected native exchange has a shared secret. Malformed or
unissued transcripts go to the no-read continuation. Both marginals and both
exception probabilities survive these reads; the resulting store still
contains previously tracked application rows and exponent slots.
The one-drive law does not establish that the strategy's entire schedule can
be replayed using those continuations, or bound the total mismatch probability.

[`ActiveAppTurnRisk.checked_startup`](Atlas.KeySchedule.ActiveAppTurnRisk.fst)
also bounds the chance that a new client offer names a share in an existing
Core DH row, even if the server has not yet produced Finished. The charge is
computed on the pre-startup store, not on a list of completed handshakes.
`refresh` factors the probe-mismatch mass into the probability of a successful
128-byte draw times the disagreement probability on its 32-byte exponent.
This is not a claim that disagreement on arbitrary X25519 inputs is negligible.

At a later Finished production,
[`ActiveAppPeerWriter.scheduled`](Atlas.KeySchedule.ActiveAppPeerWriter.fst)
executes the two application expansions on the interleaved store from just
the resident master and the server's local receipt. No matching client
receipt or empty application store is required. The result pairs the actual
writer-kernel turn with the checked execution and preserves the tracked
production ledger, provided that a tracked production has an honest master.
For an unowned peer the bytes still agree, but the rows do not count toward
that secrecy claim.

[`ActiveAppPeerIdeal.first_issuance`](Atlas.KeySchedule.ActiveAppPeerIdeal.fst)
uses the **same** server-oriented `Combine`, seven derivations and two reads
as the real-side proof. From two generated shares and the initial ideal
output store it certifies a first pair at a Finished checkpoint sampled
after those reads, for a bounded continuation that does not read the
protected pair. Reversing the `Combine` arguments does not reverse the
exponent writes: when the public shares coincide, the two commands are
already identical. `populated_issuance` allows prior entries in the ideal
output store: the store must be coherent, and for each supported checkpoint
both selected addresses must be vacant and the continuation must leave them
unread. The simulator mapping and exponent initialization are unchanged.
This does not certify reissuance of an occupied pair or establish unreadness
for the concrete scheduler.

At nomination, [`ActiveAppDiverged.terminal`](Atlas.KeySchedule.ActiveAppDiverged.fst)
allows the native and checked histories to disagree on a previously marked
path. Each side then nominates using its own public log; if Core has stopped,
it stays stopped and the native nomination still runs. Both marginal laws
are exact. Such a path costs one unit of conditional exception probability,
not an additional charge for every subsequent mismatch. An unmarked path
retains the existing exclusion and stopped-nominee accounting. This lemma
does not bound the probability of reaching nomination with the mark set.

[`ActiveAppPrefixWalk`](Atlas.KeySchedule.ActiveAppPrefixWalk.fst) constructs
one joint run from local turn couplings. `marginals` projects that run to
native chronology and to [`ActiveAppScheduler.run`](Atlas.KeySchedule.ActiveAppScheduler.fst).
On synchronized paths the strategy samples once from the common public log;
after the first divergence each side runs its own remaining schedule. Either
strategy may stop early. `cost` gives the exact first-divergence probability
and `supported` preserves the clean-state invariant on the same run.
These are composition theorems: the controller still needs concrete local
couplings for every action. Its checked turns must preserve mass; an SSProve
`Abort` is not a terminal `Win`, and `budget` alone cannot prove that fact.
`normalized_at` only needs mass and invariant preservation on the checked
states admitted by the controller, not for reads from arbitrary empty stores.
[`ActiveAppPrefixTest.application`](Atlas.KeySchedule.ActiveAppPrefixTest.fst)
appends nomination to this run and bounds the per-index native unused-key
gap by `Test.cost r + 2 * E[charge]`. The reduction must be certified for
that exact program. The caller supplies local action laws, a clean ledger
invariant, and the initial state, **not** a coupling for the complete play.

[`ActiveAppController.application_budget`](Atlas.KeySchedule.ActiveAppController.fst)
starts at the empty endpoint world and initialized Core store. Its bound is
`Test.cost r + 2 * (adaptive turn budget + expected clean nomination remainder)`.
The budget averages over the strategy's next action on the current public
log. Administrative turns contribute zero; an enabled turn pays its local
risk, and only synchronized successors accrue more risk. The remainder keeps
the native exclusion and stopped-nominee terms on paths that have not diverged.

`startup` and `refresh` construct the joint laws for the selected client
startup and server refresh, respectively. The controller keeps the sanitized
client offer under its session ID even though startup emits no bytes; it does
not expose the offer to the strategy or retain the selected X25519 private
exponent. Refresh preserves these offers and both execution marginals. Its
local charge is bounded by the prior-root risk plus the probe-disagreement
probability for the actual peer; the proof does not exclude twist inputs.

[`ActiveAppFlightPlan`](Atlas.KeySchedule.ActiveAppFlightPlan.fst) accounts
for the consumed ClientHello and buffered remainder. `refresh_tick` uses the
latest ingress for that session to select the builder, readiness, and output
room. No selection means that this branch does not handle the drive, not
that the attacker must refrain from making it.

[`ActiveAppFlightCache`](Atlas.KeySchedule.ActiveAppFlightCache.fst) retains
both handshake read answers on a routed refresh. On a clean refresh every
other session keeps its previous lookup and issuance-time evidence. The
per-session cursor starts at the hello transcript. The selected
EncryptedExtensions, Certificate and CertificateVerify write laws append
their handshake bodies in order, not the ciphertext or the emitted prefix.
A non-running write clears the slot. `writer_tick` takes only the builder,
controller state and session ID; only a completed cursor supplies the
transcript for the two application expansions. `provisioned_write` relates those
commands to a Finished drive of the full endpoint kernel, including its
chronology entry, with the point from the selected credential binding.
The controller neither stores the issuance-time honesty bit nor exposes it
to the strategy.

[`ActiveAppCachedWalk.application`](Atlas.KeySchedule.ActiveAppCachedWalk.fst)
uses the cache-bearing state from the empty world through adaptive nomination.
A clean state requires issuance evidence for **every** occupied slot. A
disconnect clears its slot; other administrative actions retain the evidence.
The sampled refresh branch preserves both marginals, including on divergence.

[`ActiveAppIngressReplay.experiment`](Atlas.KeySchedule.ActiveAppIngressReplay.fst)
proves that replaying the public history reconstructs each tracked live
server's initial state, pending FIFO, and buffered endpoint up to refresh.
`prefix_turn` executes startup, probe and reads from this replay. `refresh_law`
derives the credential binding, endpoint invariant and selected cursor from
the replay and the arrival journal, without requiring a native cell or signing
source as input. A missing replay image is a dispatch miss, not an attacker
restriction.

[`ActiveAppRefusedTurn.law`](Atlas.KeySchedule.ActiveAppRefusedTurn.fst)
couples the provisioned endpoint to the dispatched command on a replayed
incompatible ClientHello, with zero divergence. Both random outcomes return
the same empty failure reply, but the controller records the actual success
bit for the next RNG call. The refused session loses its cache entry; every
other session retains its issuance evidence. This branch is disjoint from
normal refresh and imposes no restriction on the next attacker action.

[`ActiveAppCachedStartup.lift`](Atlas.KeySchedule.ActiveAppCachedStartup.fst)
lifts a related client-startup distribution to the flight cache. It preserves
the native marginal and the startup receipt marginal after updating the
controller. The divergence probability is exactly the probability of a
previously used DH root in the startup receipt, not an additional charge per
cached session. `startup` instantiates the lift at the provisioned client
endpoint and the stopped Core command, with divergence bounded by the
prior-root risk in the pre-turn store.
[`ActiveAppClientReplay.startup`](Atlas.KeySchedule.ActiveAppClientReplay.fst)
obtains that initial client cell from public allocation and drive history.
Its `experiment` establishes client and server replay on the same run.

[`ActiveAppProtectedWrite.drive`](Atlas.KeySchedule.ActiveAppProtectedWrite.fst)
relates a selected protected write to a step of the full provisioned kernel.
The controller derives the key and IV from the cached server handshake answer.
It matches the emitted prefix and status, retains the Core store, and records
the native successor transcript on success. A short write or exhausted clock
clears the cursor. `installed` establishes the key/IV correspondence at the
server handshake write-key installation, given its matching handshake parent
and resident cache entry; `read_install` preserves it across the read-key
installation. `install_pair` takes a ready ServerHello-sent cell with enough
ticks for both installs and proves that the second install reaches
EncryptedExtensions with the original hello transcript and cached record
keys. `signing_cursor` relates the next CertificateVerify message
to the sampled signing reply, including failure and last-tick exhaustion.
`law` couples a selected write to the adaptive walk with exact native and
stopped-Core marginals and zero divergence. `dispatch` delegates a missing
address or cache miss to the remaining dispatcher.

[`ActiveAppWriterReplay`](Atlas.KeySchedule.ActiveAppWriterReplay.fst)
reconstructs the selected writer's algorithm, chain, and remaining clock
from the public history. [`ActiveAppWriterSign`](Atlas.KeySchedule.ActiveAppWriterSign.fst)
uses the private signing reply, not the empty public output, to select the
CertificateVerify bytes. Its signing law preserves both marginals without
making that reply visible to the network adversary.

[`ActiveAppWriterAgreement`](Atlas.KeySchedule.ActiveAppWriterAgreement.fst)
links the native hello fields to the same shared secret and issuance-time
honesty bit as the cached DH row. `refresh_link` establishes this link on
the actual selected X25519 refresh distribution: on a clean outcome, a
retained entry implies a live server cell whose native step and issuance
row come from the same draw. A short ServerHello write can issue a Core
receipt but cannot leave a runnable writer cursor. Retiring that cursor
does not erase the receipt or change the bytes the adversary sees.
The peer share need not be honest; prior-root
hits and probe disagreement remain charged branches. `protected_turn` preserves the link
through the actual selected write or removes the cursor on failure.
`finished` reconstructs the protected transcript from the native Finished
checkpoint and proves the provisioned production step without taking a
completed agreement or an independently supplied honesty bit. It still
requires the linked cache entry, a selected live writer, and its credential
binding. `verify_then_finished` uses the successor of the actual
CertificateVerify write: a failed write leaves no Finished command, and
a successful selected write with sufficient room supplies the transcript
for production. Refresh, protected writes, signing, installation and
administrative steps preserve links for other sessions. These per-turn
proofs do not yet establish the Finished premises by induction
over every enabled action of the adaptive experiment.

[`ActiveAppOriginWalk`](Atlas.KeySchedule.ActiveAppOriginWalk.fst) keeps
that link for every SID on its synchronized branch. On divergence it retains
both the native state and the stopped-Core result. The strengthened state
does not change the public strategy. On the composed public dispatcher,
[`ActiveAppOriginDispatch`](Atlas.KeySchedule.ActiveAppOriginDispatch.fst)
proves both marginals for client startup, selected server refresh and refused
refresh. Startup charges a prior DH-row hit; selected refresh additionally
charges probe disagreement. Refusal retains both entropy outcomes and has
zero divergence charge. [`ActiveAppOriginIngress`](Atlas.KeySchedule.ActiveAppOriginIngress.fst)
proves the zero-charge server ingress case: public replay before the refresh
has no ServerHello, so it cannot already own a linked writer entry.
[`ActiveAppOriginRouting.drive`](Atlas.KeySchedule.ActiveAppOriginRouting.fst)
combines these four cases using the public log, pending flight plan and
controller state. A missing plan or uncovered drive still needs a joint law
for the **same** dispatch program; it is neither dropped nor assigned zero
cost. The branch bound applies before sampling the drive outcome, not only
after a successful write.

[`ActiveAppDispatchNormal`](Atlas.KeySchedule.ActiveAppDispatchNormal.fst)
proves mass one and store validity for the combined public command when its
remaining-drive handler is normalized, even away from synchronized native
states. Normalization is not a native/Core coupling for that handler.

[`ActiveAppOriginWriter`](Atlas.KeySchedule.ActiveAppOriginWriter.fst)
proves that a linked writer entry rules out both a fresh-client dispatch and
a pre-refresh server dispatch for its SID. Selected handshake-key installs,
protected EE/Certificate/CertificateVerify writes and signing therefore run
on the same public controller as startup and ingress. They preserve all
other server origins with zero divergence charge. Signing uses one nonce
for the native turn and the controller update, including when signing fails.
These are selected-turn laws: they do not assume that every connection
which starts eventually reaches these stages, nor prove that every
protected write has already acquired the required record keys.

[`ActiveAppOriginFinished.law`](Atlas.KeySchedule.ActiveAppOriginFinished.fst)
couples a selected server Finished drive on that controller to the two Core
application-secret derivations. The cached handshake read supplies the secret;
the plaintext Finished extends the transcript even when the public write is
capped or the server clock expires. The coupling has both marginals and zero
divergence charge, records production, retires this writer, and preserves the
origins of other sessions. It requires replay to identify the native writer
stage and clock, the selected credential, and a linked, signed cursor.

The Finished handler checks the transcript mode and shares before issuing
the Core commands. A selected native writer passes this check; a rejected
controller transcript goes to the remaining-drive handler, not to a
fabricated success. `dispatch_normal` proves normalization if that handler
is normalized on this turn and every cached writer has a resident master
row. `synchronized_backed` proves residency on synchronized states, and
`backed_frame` preserves it under store extension with the cache unchanged.
Store validity alone does not supply residency for an arbitrary cache.

[`ActiveAppBackedController.controller`](Atlas.KeySchedule.ActiveAppBackedController.fst)
preserves residency even when the covered commands change the cache after
divergence. The remaining handler must preserve residency too.
[`ActiveAppReplayWalk.turns`](Atlas.KeySchedule.ActiveAppReplayWalk.fst) uses
the actual Finished controller and derives fresh-client and server-ingress
replay agreement from the provisioned initial state. It applies the startup,
ingress, refresh and refusal laws on adaptive histories without a replay
premise on the network strategy. Strengthening the walk's proof state
preserves both marginals and the exact probability of divergence; an already
marked execution is not required to re-synchronize.

[`ActiveAppFirstInstallReplay.round`](Atlas.KeySchedule.ActiveAppFirstInstallReplay.fst)
extends this induction through both server-side handshake-key installations,
EncryptedExtensions, and the native state ready to write Certificate. For a
running X25519 refresh, the serialized hellos occupy at most 16,762 bytes.
With tables covering that length, `turns` couples the two installs and the
EncryptedExtensions write at zero additional divergence. It also couples
the Certificate write: a live Extensions cursor contains the native
transcript, and replay proves that this is the hellos followed by the
serialized EncryptedExtensions. The native sequence numbers are 0
and 1 respectively; the key, IV and certificate chain come from the reached
session. A short write or exhausted clock has the native failure outcome,
not an assumed successful delivery.

The origin used here is an existential proof about the selected DH exchange,
not a field exposed to the adversary. [`ActiveAppReachableCells.domain`](Atlas.KeySchedule.ActiveAppReachableCells.fst)
transfers it using equality of the public log and the allocated session cells
on the support of the actual native step. Neither the public controller nor
the strategy consults this proof.

On a running Certificate successor, `FirstInstallReplay.certified` also
identifies the native signing transcript, sequence number 2, and the
credential selected at refresh. `ReplayWalk.turns` couples the signing
attempt at zero additional divergence when the Certificate cursor fits the
signing table and the leaf resolves in the provisioned directory. Both
sides use the same nonce draw and signing result, including failure.
[`ActiveAppWriterAgreement.signature_receipt`](Atlas.KeySchedule.ActiveAppWriterAgreement.fst)
ties a live Signature cursor to the native signature bytes and transcript.
It is preserved when other sessions run; the public log alone, which does
not contain the signing result, would not suffice.

For tables covering the implementation's maximum transcript length as well
as the hello bound, native replay also establishes the CertificateVerify
writer's clock and record algorithm after signing. `turns` therefore couples
the selected CertificateVerify write, including short-write and last-tick
outcomes, at zero additional divergence. A running write leaves a Signed
cursor containing the native transcript through CertificateVerify.

On a subsequent selected Finished drive, `turns` applies
`ActiveAppOriginFinished.law` using the reached server's credential, clock,
record algorithm, and native connection invariant. No assumption about
these fields is imposed on the network strategy. The size argument uses
the hello bound, the transmitted chain length, and the CertificateVerify
encoding (`8 + signature length`), leaving room for the 36-byte Finished.
With matching primitive and parser tables, the two Core application-secret
derivations and native Finished production have zero additional divergence.
The production event is not a delivery event: this includes a final tick
or an output quota too small to send the complete record.

On the client side, [`ActiveAppClientOfferTurn.sampled`](Atlas.KeySchedule.ActiveAppClientOfferTurn.fst)
starts replay at the actual joint startup draw. The Core receipt initializes
the offer cursor; failed draws leave no cursor. The seed retains input
already queued at startup. From that point, public feeds, drives, refusals,
disconnects and actions on other sessions suffice to track the cursor
through receipt of ServerHello. `reached` proves that a selected offer turn
has the native reply and FIFO consumption and preserves every live server
writer origin without a Core call. [`ActiveAppClientOfferSeed.registered`](Atlas.KeySchedule.ActiveAppClientOfferSeed.fst)
constructs that seed from the startup receipt, clock, and the accepted feeds
in the prior public log, preserving both startup marginals. `ReplayWalk.replay`
carries the pre-start FIFO invariant from initial allocation.
[`ActiveAppClientRegistration`](Atlas.KeySchedule.ActiveAppClientRegistration.fst)
recovers a session's startup position and queued input from the public log
and its erased offer from the controller's receipt list. Failed startup creates
no registration. On a selected offer drive, `reached` preserves the replay
invariant for *all* registrations, as does `quiet` on administrative actions.
`sampled` proves the lookup recovers exactly the registration installed by the
joint startup draw, with neither marginal conditioned on successful startup.
If ServerHello selects P-256,
`alternate_reached` predicts the native success or failure without consuming
input or making a Core query. It uses the auxiliary scalar in the receipt,
not in the strategy's view.
[`ActiveAppClientDispatch.selected`](Atlas.KeySchedule.ActiveAppClientDispatch.fst)
pairs these offer and P-256 commands with the actual native step, with both
marginals and zero additional divergence on a selected turn. On a miss the
dispatcher delegates to the remaining handler. Neither receipt of ServerHello nor successful DH
counts as authentication.

For X25519, `locate` searches the controller's live writer cache for both
share coordinates **and the exact hello transcript**. A superseded entry is
not a match. On a hit, `matched` uses the earlier client offer receipt to
establish the DH row's honesty bit.
[`ActiveAppClientPrimaryDH.from_writer`](Atlas.KeySchedule.ActiveAppClientPrimaryDH.fst)
identifies the native shared secret with the result of the client-oriented
Core `Combine`, even if another scalar for the same public key has replaced
the original exponent. It preserves the matching handshake and master rows.
This is a selected-turn result, not a restriction that the attacker deliver
a matching ServerHello. The adaptive walk still needs to establish the
registration invariant across its remaining branches, account for unmatched
inputs, and dispatch client key installs and protected reads through Finished.

[`ActiveAppControllerBudget.program`](Atlas.KeySchedule.ActiveAppControllerBudget.fst)
bounds the actual scheduler plus nomination program by `fuel * calls` Core
queries. Here `calls >= 11` must cover the remaining drive handler. The
covered refresh uses at most 11 queries (Generate, Combine, seven schedule
operations and two handshake-secret reads); startup uses at most one and
server Finished at most two. Administrative turns and nomination add none.
This is a bound on reduction work, not a restriction on network actions
or a proof that the ultimately nominated pair was vacant at first issuance.

[`ActiveAppReplayWalk.application`](Atlas.KeySchedule.ActiveAppReplayWalk.fst)
instantiates the budgeted joint-key bound for this controller. It still
requires a coupling and charge for remaining drives, a certified Core
reduction for the same program, and bounds on the divergence budget and
terminal remainder to obtain secrecy. In particular, the selected server
flight is not a proof that every accepting client has a strictly earlier
matching production, or that both nominated secrets are unread in the
ideal game. These laws do not establish the installed-record or Pulse result.

[`ActiveAppPeerHistory`](Atlas.KeySchedule.ActiveAppPeerHistory.fst) ties the
honesty bit to the DH row **at issuance**. `birth` uses the offer slots at
that point. `startup` preserves the bit's implication for every earlier
flight unless the new offer hits a prior DH root, even if that flight has
not produced Finished yet. The mark is exactly the event bounded by
`ActiveAppTurnRisk.checked_startup`. `ActiveAppPeerWriter.stamped` uses this
invariant at production instead of assuming the observation is honest.
The handshake commands and both application expansions preserve the entire
exponent table. `ActiveAppTurnRisk.classified_refresh` gives zero probe loss
for classified wire shares without filtering deliveries; it makes no claim
about unclassified twist coordinates.

`ActiveClassicalRefreshCut.issued_schedule` uses that very same Core store
when the native turn issues a matching share, the client slot is resident,
and the charged preplay event did not occur. It commits the DH row **before**
interleaving, not an application row based on a future transcript.
[`ActiveSharedFlight.delayed_install`](Atlas.KeySchedule.ActiveSharedFlight.fst)
then runs an arbitrary checked continuation returning optional transcript
checkpoints. If it returns matching checkpoints, the public program runs
the nine derivations and installs both native application rows. Its budget
is `q + 10` for a continuation bounded by `q`. Neither the commit nor the
intervening program needs the future Finished value. This result does not
yet supply the continuation that implements the native scheduler.
[`ActiveAppCoreTest.charged_bound`](Atlas.KeySchedule.ActiveAppCoreTest.fst)
shows how to use such a law: for one acceptance index, if both real
marginals are correct and the rows correspond outside an event on the joint
trace, the unused-key advantage is at most `cost r + 2 Pr[event]`. Both
tests pay for the exception; ideal first-issuance premises remain necessary.
The classical profile's `charged_application` averages that charge over
setup and attacker coins and sums over possible first-acceptance indices.
It requires a certified public program and a joint law at each supported
setup and coin choice for each such index, not a law conditioned on a
successful nomination.

**Records after nomination.** The classical profile exports
[`nominated_records`](profiles/Atlas.KeySchedule.ClassicalSecurity.fst). For the
same handshake adversary and its subsequent duplex script, the gap is at most
the computational application-key bound plus
`2 eps_PRF + 2 (q eps_INT-CTXT + eps_privacy)`. This inherits the endpoint
and Core simulation premises of the handshake bound. `charged_nominated_records`
uses the charged application bound in the same experiment, without charging
the handshake exception again per record. In both versions the prefix ends before
either challenged key is used. [`ActiveRecordWireRead.exact`](Atlas.KeySchedule.ActiveRecordWireRead.fst)
establishes decoder correspondence on arbitrary input, not correspondence
of the whole buffered driver. Its `buffered_exact` applies to the reception
returned by `ActiveReadSchedule.receive`: read-fuel exhaustion does not call
the record oracle, and a protected frame on the retained bytes plus consumed
FIFO prefix uses one open. The continuation receives the native decoder
result and the replay log is unchanged. This does not prove subsequent
driver dispatch or sequence-number updates.

[`ActiveRecordParallel.fleet`](Atlas.KeySchedule.ActiveRecordParallel.fst)
constructs the separate multi-connection record experiment. With `m >= 1`
independently sampled duplex key/IV pairs (one independent key and IV per
direction), one adaptive script sees the IVs and selects a connection,
direction and request after each reply. With `q` requests **in total**, its
final-bit gap is at most `2 m (q eps_INT-CTXT + eps_privacy)`. The proof
simulates the other connections locally with their own replay logs; it does
not require a preassigned budget or an independent adversary per connection.
This bound does not assert that native TLS installations yield independent
material. The installation-time theorem still needs a single scheduler/Core
coupling accounting for first issuance, shared addresses, and record traffic
before nomination, together with the native I/O trace refinement.

[`ActiveRecordInstallation.traffic_security`](Atlas.KeySchedule.ActiveRecordInstallation.fst)
starts one step earlier than the independent key/IV game: each direction
starts with an independent uniform traffic secret and derives its key and IV
with the TLS record labels. A fresh address gets a slot on installation; a
repeat returns the same IVs and preserves both replay logs. The same script
can send or open records immediately, while other addresses are still being
installed. For capacity `m` its gap from the ideal channel is at most
`m (2 eps_PRF + 2 (q eps_INT-CTXT + eps_privacy))`, with one global record
budget `q`. This removes the need to assume independently sampled **keys and
IVs** at the record boundary, not the need to justify replacing the native
**traffic secrets** by independent ones at first installation.

[`ActiveRecordDirections.traffic_security`](Atlas.KeySchedule.ActiveRecordDirections.fst)
allows the two directions of an address to be installed separately. A script
gets only that direction's IV and can use it before the opposite direction
is installed. Reinstalling either direction retains its replay log. With
`steps <= n+1` the allocator cannot refuse a legal install: there are `n+1`
slots and an instruction creates at most one. The bound is the one above
with `m = n+1`, including opens and seals before any nomination. This is
still the independent-traffic-secret hybrid. Native refinement must show
that a writer cannot reuse a nonce under the same address (or charge that
event), not reset the shared log when another endpoint installs that address.
[`ActiveRecordAddressCommit.send`](Atlas.KeySchedule.ActiveRecordAddressCommit.fst)
identifies that event exactly for an enabled native seal: the concrete record
service refuses iff the nonce is already in the address/direction log.
Otherwise it returns the native ciphertext and prepends the native entry;
in either case every other address/direction log is unchanged.
`ActiveRecordAddressCommit.receive` runs a buffered native read on an
enabled address and direction. A protected frame uses one global record
query, resumes with the native decoder result, and preserves all logs.
Exhausted read fuel, clear frames and public parse rejection take no record
query. This identifies one read, not the entire native scheduler.
