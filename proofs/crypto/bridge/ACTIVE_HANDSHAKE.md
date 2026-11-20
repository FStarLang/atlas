# Active handshake experiment (review baseline)

This is a target for the no-PSK, no-HRR, X25519, SHA-256, P-256 leaf/CV
profile. Configure the endpoints to offer only this profile; do not throw away
runs on which the peer sends something else. Do not use `Public.causal`.

**Setup and trust.** Start with one protected hostname and one signing key
shared by all honest server instances (not one key per session). Sample the
key using the signature game's key generation; provision the corresponding
leaf. Fix time, trust anchors and public configurations before play. The trust
assumption is about certification: every chain that Atlas `validate_chain`
accepts for this name binds the protected verification key. It is not a
premise about the network, Finished, or who produced a signature. Key equality
here means the decoded public point, not the DER encoding. The attacker has
public credentials and its own keys for other names; it can implement either
peer without starting a local session. No other service signs with the
protected key, and no reveal, corruption, client authentication or later
compromise is modeled.

**Interaction.** [`ActiveHandshake.experiments`](Atlas.KeySchedule.ActiveHandshake.fst)
draws public setup and the private kernel jointly, once per experiment.
Independently sampled attacker coins can be retained across scheduling,
nomination and the final test. A fixed randomized strategy sees only public
setup, its own coins and its own previous
actions and replies. Start allocates a fresh local ID of the chosen role.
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
`min(per_drive, work_left)` units of fuel even on failure. The native kernel
must account for its primitive calls per unit; a fuel argument alone does not
prove that property. Refusal and
fuel exhaustion do not remove probability mass. The real local kernel must
implement the native parser, residual buffers and RNG sampling, not choose
events to satisfy the theorem. Input is never restricted to handshake bytes.
Even if a feed contains Finished and extra records, **do not call application
record open or seal**, including for alerts, before the challenge. Leave
read-ahead buffered or report closure without testing an application key. This
is a restriction on the endpoint API, not an eligibility check on the attacker.
Review this cut against the actual connect/accept paths before exposing a
terminal key: an observable application decryption check would invalidate it.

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
earlier violation. Use non-injective agreement (one witness suffices).

**Two target inequalities.** For every strategy within the bounds above:

1. `Pr_real[ever a protected client acceptance without a prior match] <= eps_auth`.
   Include every protected client, even if its leaf, transcript or keys differ
   from every server's. Do not condition on success or demand server acceptance.
2. Stop before any application records. After seeing the public history the
   strategy nominates one client ID and gets either its pair of epoch-zero
   application traffic secrets or two independent uniform 32-byte strings.
   In both worlds return the same unavailable marker for absent/nonaccepted
   IDs. Use the first acceptance, even after disconnect. Do not check for a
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

**Review decisions.** Confirm the single protected-key trust setup (including
aliases of its public point), non-injective matching, coarse status and
disconnect leakage, earliest acceptance rather than outer connection success,
and the terminal two-secret challenge rather than a full ideal record service.
The quantitative costs are obligations, not parameters that can be assumed
small. Factor prefix origin into chosen-message signature forgery and SHA-256
collision; then show the authenticated shares have honest provenance, derive
the handshake secrets and rule out a different protected suffix/Finished.
Account for share/nonce collisions, record integrity, Finished authentication,
and guessing losses when embedding a session. Only then replace the challenge
outputs under the schedule reductions. No PFS or injectivity follows.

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
| [`ActivePrefix.security`](Atlas.KeySchedule.ActivePrefix.fst) | For any adaptive signing program, `Pr[valid CV on an unqueried transcript] <= Pr[fresh-message forgery] + Pr[extracted digest collision]`. The reduction simulates an independently defined prefix game, and uses at most the program's signing query budget. Queries, including failed attempts, are counted before returning a signature. EUF, not strong EUF: a different signature on an already signed message is not a forgery. |
| [`ActiveFinishedOnline.security`](Atlas.KeySchedule.ActiveFinishedOnline.fst) | For **one independent uniform Finished MAC key**, with at most `q` adaptive produce/verify calls, `Pr[ever accept a fresh tag] <= q * (Adv_HMAC-PRF(q+1) + 2^-256)`. Permits repeated failed guesses, discloses requested tags, and answers valid replays without counting them as forgeries. The [terminal game](Atlas.KeySchedule.ActiveFinished.fst) uses a consistent lazy random function. This bound cannot be applied directly to a derived TLS key. |
| [`ActiveDH.combine`](Atlas.KeySchedule.ActiveDH.fst) | In the **real** local adapter, a rejected arbitrary share creates no combine command. For an accepted peer and an intact local exponent entry, the backend receives the native shared secret; the honesty bit depends on the peer's store entry. This does not give a public rejection test to an SODH reduction. |

[Regression lemmas](Atlas.KeySchedule.ActiveScenarios.fst) cover failed native
checks, injected/partially consumed bytes, concurrent monitoring, withholding,
later production and tag replay. The byte fixture is a transport test, not a
simulation of TLS. Local suffix theorems do not assert that every accepting
driver execution has already been factored into those receipts.

**Remaining dependency order.** Construct the byte-driven native kernel and
its complete chronological production ledger, including failed signing
queries. Establish local receipt extraction uniformly for that kernel. Embed
the authenticated keys into chosen-share DH/schedule hybrids without revealing
generated exponents; account for overwritten exponents, equivalent encodings,
cross-session/direction key aliases and permitted record-key uses. Only in
the independent-key hybrid apply the online Finished bound. Then prove
deferred/repeated CAT and SAT output consistency and the terminal key bound in
that same interaction. The old paired cost does not pay for these steps.
