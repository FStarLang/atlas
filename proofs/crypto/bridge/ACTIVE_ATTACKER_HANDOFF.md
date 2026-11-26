# Handoff: from native handshake correspondence to active-attacker security

Date: 2026-11-19.

**Current handoff:** [Active TLS 1.3 theorems: implementation handoff
(2026-11-25)](ACTIVE_THEOREMS_HANDOFF.md). Start there to resume the active
proof; this document preserves the earlier baseline.

Follow-up: [Active handshake experiment and proof status](ACTIVE_HANDSHAKE.md)
records the subsequent design choices, checked authentication results and
remaining reductions. The publication state and recommendations below describe
the earlier paired-handshake baseline.

This is a guide for the next agent, not a statement that the proposed security
model or reductions have already been implemented. Paths are relative to the
Atlas repository unless stated otherwise.

## 1. Read this first: the user's priority has changed

The user considers the current endpoint theorem too weak because it assumes
honest peer communication. The next priority is to settle the right attacker
model, not to extend the existing honest-transport theorem to application data.

The latest exchange established this direction:

1. Define the active-network experiment and the intended security statement.
2. Connect native endpoint execution to that experiment and prove active
   handshake authentication/key-schedule security.
3. Then extend to application-record confidentiality and integrity.

The previous suggestion to do application-key installation and a record theorem
first was explicitly challenged. Do not silently resume that older plan.
Application-data correspondence remains useful later, but it does not address
the main weakness by itself.

The agent proposed a bounded, concurrent-session, active-network model with
server authentication and initially uncompromised protected credentials and
ephemerals. The user then requested this handoff. Treat the priority as clear,
but the detailed experiment below as a proposal to refine and review, not as an
already approved formal definition.

The immediate task completed by this document is documentation only. No
active-attacker theorem has been added.

## 2. Repository and publication state

State at the start of this handoff:

| Repository | Branch / revision | Publication state |
| --- | --- | --- |
| Atlas | `keyschedule_crypto_proof`, `02072e7d6330343140d3ceb42324c316532514f2` | Pushed to `origin/keyschedule_crypto_proof`; worktree was clean |
| ssprove-fstar | `main`, `0348a14` | One commit ahead of local `origin/main`; worktree was clean; this commit was not pushed |

Local paths:

```text
/data/nswamy/ssprove/atlas
/data/nswamy/ssprove/ssprove-fstar
```

Atlas remote: `git@github.com:FStarLang/atlas.git`.
Published proof branch:
<https://github.com/FStarLang/atlas/tree/keyschedule_crypto_proof>.

The last four implementation increments were:

| Commit | Result |
| --- | --- |
| `53f39ceb` | Chronological paired-handshake program security |
| `53131870` | Stopped paired observations connected to native endpoint journals |
| `d99542dd` | Protected and all-branch native paired replay |
| `02072e7d` | Conditional native paired-handshake theorem and uniform interpretation |

The ssprove-fstar commit `0348a14`, "Move ownership of the TLS proof development
to Atlas", is an earlier relocation commit, not a new library change needed by
the final theorem. Atlas deliberately pins SSProve at
`050a84f73fbe73e9730bdb8254029f37327ac0bc` and consumes its `src/` library.
Do not accidentally build the dependency's historical TLS examples alongside
Atlas's owned `TLS.*` development.

The user requested regular, coherent commits in both repositories as needed.
Only change SSProve for genuinely reusable library work. Do not push unrelated
commits or treat the previous Atlas push request as authorization to publish
ssprove-fstar changes.

## 3. What is actually proved

Start with
[`Atlas.KeySchedule.PairedHandshakeSecurity.fsti`](Atlas.KeySchedule.PairedHandshakeSecurity.fsti)
and the opening of the [bridge README](README.md).

### 3.1 Top-level result

`PairedHandshakeSecurity.security` constructs a chronological observation
program and combines:

- exact execution on native recorded entropy;
- exact native observations;
- uniform native interpretation for fixed public settings and callbacks;
- sequentiality of the entropy program;
- total real-program probability mass one;
- probability zero for the explicit invalid observation marker `None`;
- a real/ideal distinguishing bound inherited from SSProve.

The observation is:

```text
server_sent
client_sent
client_received
client_status
```

The byte fields describe physical I/O, including partial output, not merely
protocol messages that an endpoint intended to send.

The probability statement is schematically:

```text
| Pr[Program.run constructed_code rng initial_history satisfies test]
  - Pr[paired ideal output-simulator experiment wins] |
    <= PublicHandshakeMixture.cost
         limit preprocess entry sodh xtr xpd hash
         endpoint_hash early output_cost
```

The exact statement and refinements are in the interface. Primitive-game
advantages are hypotheses; the theorem does not prove concrete hardness of
X25519, HKDF/HMAC, or SHA-256.

The real distribution is that of the constructed observation program. Its
native interpretation is proved, but the result is not a separately defined
distribution over arbitrary machine-execution records.

### 3.2 Implementation connection

The implementation-to-model chain is:

```text
Pulse endpoint implementation / state-machine contracts
    -> native execution and entropy journals
    -> exact chronological observation-program execution
    -> paired SSProve real experiment
    -> cryptographic reductions
    -> ideal output functionality with restricted simulator
```

`replay` proves equality on the recorded random-call events.
`interpret` proves correspondence for all eligible native journals with:

- the same public client/server configurations;
- the same fuel and connection flags;
- the same initial RNG history;
- fixed callbacks outside the universal quantifier.

It does not fix the private samples, final states, journals, bytes or workflow
statuses. It does not choose a new observer after seeing each execution's
private randomness.

The native bridge derives sampled-key provenance, hello transcripts, installed
handshake material and honest-flight stream prefixes from endpoint receipts.
It does not assume whole-execution observation equality, probability
equivalence, or an arbitrary supplied endpoint entropy program.

### 3.3 Exact scope and caveats

The endpoint theorem concerns honest matched peers with:

- no selected PSK;
- SHA-256/X25519 and no client hybrid offer;
- the P-256 CertificateVerify/leaf profile;
- uncompromised selected ephemerals;
- no internal-parent exposure;
- realizing primitive, serialization, signing and client callbacks;
- a per-call RNG law;
- native driver contracts and explicit transport/read/write policies.

Issuer validation can still use RSA/P-384; do not describe the entire
certificate-validation path as P-256-only.

The client status is the handshake workflow status:

```text
match r.client_last with
| None -> r.client_status
| Some inner -> inner
```

Outer connection success additionally checks read-ahead and installed client
application keys. Workflow success is not automatically outer success.
The theorem does not observe or secure the server's final status.

Failures, RNG rejection, exhaustion and partial physical writes remain in the
experiment; there is no success conditioning.

Not proved: application-data confidentiality/integrity, arbitrary
active-network authentication, concurrent-session endpoint security, adaptive
corruption, forward secrecy under later compromise, or side-channel security.

## 4. Why the current attacker model is insufficient

Do not conflate the two levels:

| Level | Existing adversary |
| --- | --- |
| Structured TLS key-schedule theorem | Adaptive bounded-query program over the permitted key-schedule oracle interface |
| Native Atlas theorem | Test of paired observations with fixed callbacks obeying local policies and honest causal transport |

In `PeerPublicClientHello.causal`, both directions satisfy an exact-prefix
condition: received bytes are prefixes of the other endpoint's sent bytes.
An additional initial-ClientHello condition aligns the relevant first send and
receive. See
[`Atlas.KeySchedule.PeerPublicClientHello.fst`](Atlas.KeySchedule.PeerPublicClientHello.fst).

The transport model is not just a single successful trace. Read/write callbacks
can depend on supplied byte histories; writes may be partial, and reads may
fragment or exhaust. But it excludes arbitrary replacement, injection, replay
and attacker-selected key-share substitution.

Correct implementation of certificate/signature/Finished verification does not
by itself prove computational authentication. At present, honest peer delivery
is a premise rather than something obtained from cryptographic authentication.

Simply deleting `Public.causal` cannot work: many downstream lemmas derive
transcripts, key agreement and honest stream prefixes from it.

## 5. Proposed active attacker model

The next design should be explicit enough to inspect before building a large
proof stack. Keep the current cryptographic profile initially; broaden the
network attacker rather than adding PSK, hybrid KEX or new signature profiles.

### 5.1 Sessions and endpoint state

Define distinct local session identifiers, roles, intended peer identity,
configuration, credential ownership, execution state, RNG history and public
observations. Allow multiple server sessions to share a long-term credential.
An attacker should be able to start sessions and act as a malicious client or
server at the network boundary.

Session matching must not be encoded by supplying a preselected honest pair.
Define matching from protocol-relevant evidence: roles, identity, negotiated
parameters, transcripts and the necessary key/share provenance. Decide and
justify whether a theorem needs uniqueness/injective matching and how random
collisions enter the bound.

Client and server acceptance events need separate definitions. A client can
accept while the attacker withholds its Finished from the server. Therefore
client authentication should imply a matching server execution at the required
protocol stage, not necessarily a server that has already accepted.

This profile provides server authentication, not client identity authentication
without client certificates. A server may legitimately complete with an
attacker acting as an anonymous client.

### 5.2 Network and scheduling

The attacker controls session scheduling and network bytes:

- observe emitted bytes and specified public outcomes;
- deliver arbitrary byte strings to a chosen endpoint;
- modify, inject, replay, splice, fragment, suppress and delay delivery;
- trigger allowed short-write, close and failure behavior;
- choose later actions based on observations from earlier actions.

Define exactly which low-level outcomes the attacker controls and which are
environmental. Model byte delivery consistently with the actual stream API,
including pending buffers, partial records and terminal failure.

One strategy is fixed before the experiment; its actions are adaptive. A fixed
strategy is not a predetermined trace. Account for attacker randomization
explicitly rather than allowing choices to depend on hidden endpoint state.

Use explicit bounds for sessions, actions, bytes/records and primitive queries.
Keep failures and exhaustion visible. Do not obtain a simpler theorem by
discarding failed runs or renormalizing successful ones.

### 5.3 Leakage, corruption and freshness

Initially exclude compromise of protected long-term credentials and ephemerals.
This is a proposed starting restriction, not a forward-secrecy claim.
Specify attacker-owned identities/credentials and the honest trust configuration
separately; malicious peers need not require a corruption oracle.

Choose the exact public leakage: wire bytes, lengths, session identifiers,
closure and selected status events. The current workflow-status observation is
not automatically the correct externally visible API for the new model.
Do not expose private parser state or internal error detail accidentally.

If adding Reveal/Test/Corrupt queries, define eligibility across matching
sessions, directions, stages and epochs. Revealing the matching peer's key
must not leave the same key eligible for a secrecy challenge. Do not call a
session fresh simply because an assumed predicate asserts the desired result.

Authentication failure must be counted on adversarial executions, not excluded
by declaring all unmatched accepting clients ineligible for every theorem.

## 6. Security statements to design before implementation

The following are goals, not existing lemmas or final signatures.

### 6.1 Authentication and agreement

Define a bad event such as an honest client accepting for a protected server
identity without an appropriate matching server execution. Bound its probability
under stated primitive assumptions.

Agreement should cover the relevant negotiated parameters, transcript and
directional key material. Identify the exact server stage needed for matching.
Do not assert mutual entity authentication or simultaneous acceptance.

A certificate verifier's functional correspondence is not a substitute for a
trust/credential model. Decide whether trusted certificate bindings are setup
inputs or whether certification/issuer attacks are in scope. Prevent an
arbitrary "always true" verification callback from satisfying the intended
authentication premise by construction.

### 6.2 Active-execution key security

State the real/ideal replacement property in the complete attacker interaction,
with matching-session consistency and the correct treatment of attacker-owned
or unmatched sessions. Explain which outputs are idealized and which remain
real. Do not independently randomize values that must agree across peers.

Avoid a naive Test oracle for a handshake key already used in observed
ciphertexts: the attacker could test a candidate against those ciphertexts.
Use a composition-aware real/ideal formulation accounting for key use, or a
precisely justified alternative experiment.

If separately exposing an application-secret challenge before application
traffic, define that phase and joint leakage carefully. That is not itself an
application-channel theorem and should not sidestep active authentication.

### 6.3 Implementation interpretation

Construct a generative endpoint/network experiment and prove that its steps
correspond to native driver contracts and entropy consumption under the same
attacker strategy. State clearly whether the result is trace interpretation,
distributional refinement, or both.

Retain uniformity across executions. Do not reintroduce a premise that the
whole endpoint execution tree already has the desired distribution.
Do not assume the two endpoints agree on their transcript or secret; derive
agreement where authentication supports it.

### 6.4 Primitive assumptions and reduction shape

Expect to need signature unforgeability, Finished/MAC reasoning, protected-record
integrity, transcript collision bounds, and the existing key-schedule/DH
assumptions. Exact games and bounds must come from the chosen experiment.

Audit whether the existing DH abstraction and SODH reduction support the
attacker-chosen shares actually accepted by Atlas. Honest-honest X25519 agreement
does not settle this. Examine validation, all-zero rejection, encodings and
collision/provenance handling. Do not invent a stronger DH assumption merely to
hide a missing reduction.

Avoid circular reasoning: do not assume authentication to justify secrecy and
then assume that same secrecy to justify authentication. Define hybrids and bad
events with explicit dependencies.

There is no established quantitative bound for this new model yet. Do not
reuse the old cost unchanged; concurrency and additional games may introduce
session/query factors and new terms.

## 7. Recommended milestones and acceptance criteria

### A. Model and statement review

Produce a concise security-definition document plus focused F* interfaces for
the proposed actions, state, observations, acceptance and matching.
Do not add assumed desired theorems to make downstream interfaces compile.

Acceptance criteria:

- honest-prefix transport is absent from the attacker's permitted executions;
- session concurrency and shared server credentials are represented;
- honest and malicious-peer runs are expressible;
- acceptance, matching, leakage, bounds and uncompromised-session restrictions
  have precise definitions;
- the statement does not filter out authentication attacks by definition;
- no private key or whole-execution equivalence leaks through a callback;
- the intended theorem and explicit non-goals are reviewed before extensive
  application-data proof work.

### B. Executable attacker experiments and regression scenarios

Build small scenarios for honest completion, wrong hostname/credential,
CertificateVerify modification, Finished modification, key-share substitution,
cross-session splicing, duplicate/replayed flights and concurrent sessions with
the same server credential. Include fragmented and truncated records and a
client that accepts before its Finished reaches the server.

These are checks of the model and its events, not substitutes for a
cryptographic proof. Expected behavior must be justified by the protocol; do not
assume every replay results in the same rejection path.

### C. Native adversarial execution bridge

Reuse local journal/primitive/serialization lemmas where their premises remain
valid. Replace honest-flight reconstruction with attacker-supplied input and
actual parser/state transitions. Keep separate the proof of executing native
code and the proof that an accepting execution has a matching peer.

A bounded single-session runner may be an engineering intermediate, but it
must not silently become the final concurrent-session attacker model.

### D. Authentication and active key-schedule reductions

Derive matching and key agreement with explicit bad-event bounds, then compose
the implementation interpretation and real/ideal cryptographic theorem.
Retain the old theorem as a useful honest-transport specialization/regression;
do not weaken its guarantees while changing the architecture.

### E. Application channel, after the above

Extend through native application-key installation and record send/receive.
Prove confidentiality with explicit length/traffic leakage, and integrity,
ordering and replay protection under the same active attacker.
Account for key/IV derivation, nonce uniqueness, counters, epochs, buffering and
partial writes. KeyUpdate, resumption, broader profiles and compromise models
are separate scope decisions.

## 8. Source map

### First reading pass

Read these in order, following the interface before a large implementation:

1. [Bridge README](README.md), opening theorem and limitations.
2. [PairedHandshakeSecurity interface](Atlas.KeySchedule.PairedHandshakeSecurity.fsti).
3. [PeerPublicClientHello](Atlas.KeySchedule.PeerPublicClientHello.fst), especially
   `execution`, `valid` and `causal`.
4. [PairedHandshakeFrontend interface](Atlas.KeySchedule.PairedHandshakeFrontend.fsti),
   especially observations and key use.
5. [PublicHandshakeAdversary interface](Atlas.KeySchedule.PublicHandshakeAdversary.fsti),
   showing the concrete key-schedule program and its query bound.
6. [TLS README](../tls/README.md), [TLS.Security](../tls/TLS.Security.fst) and
   [TLS.Core](../tls/TLS.Core.fst).

### Native/program bridge

All names in this table have prefix `Atlas.KeySchedule.` and live here.

| Module | Role |
| --- | --- |
| `PairedHandshakeSecurity` | Public theorem, `endpoint`, `client_law`, `same_public`, uniform interpretation |
| `PairedHandshakeNative` | Native startup provenance; stopped/protected/all-branch replay; exact entropy |
| `PairedHandshakeProgram` | Constructed chronological entropy program, distribution connection and bound |
| `EntropyProgram`, `EntropyObservation`, `RandomTrace` | Execution semantics, observation mapping, per-call RNG law |
| `PairedHandshakePlans`, `PairedHandshakeFrontend`, `PairedHandshakeMixture` | Public-plan construction, paired observation/key use and mixture security |
| `PublicHandshakeAdversary`, `PublicHandshakeMixture` | Key-schedule oracle adapter, reduction premises and cost |
| `PeerHandshakeProgram`, `PeerHandshakeObservation` | Native receipts, chronology, accepted hello/flight provenance |
| `PeerServerHello`, `PeerPublicHandshake`, `PeerServerHelloTransport` | Honest paired hello/flight/stream alignment; important honest-delivery dependencies |
| `ClientStartupHandshake`, `ClientStartupReceiving`, `ClientServerHelloStopReplay` | Sample uniqueness, installed material, client full/stopped replay |
| `ClientHelloTransport`, `ReadReplay`, `WriteReplay` | Local callback types, exact read/write policies and partial I/O |
| `Primitives`, `Transcript`, `Derivations`, `X25519`, `DH` | Concrete crypto/transcript correspondence and key-exchange abstraction |

Native sources to inspect:

- `src/spec/core/TLS13.Spec.StateMachine.fst`
- `src/spec/core/TLS13.Record.Spec.fst`
- `src/spec/assumptions/TLS13.Crypto.Spec.fsti`
- `src/spec/assumptions/TLS13.Crypto.Kex.Spec.fsti`
- `src/spec/assumptions/TLS13.Crypto.X25519.Nonzero.fsti`
- `src/impl/TLS13.Impl.Client.HandshakeTrace.*`
- `src/impl/TLS13.Impl.Server.HandshakeTrace.*`
- `src/impl/TLS13.Impl.Client.Driver.Connect.*`
- `src/impl/TLS13.Impl.Server.Driver.BufferedAccept.*`
- client/server `Driver.Interrupted`, current-owned journals, and buffered
  network/workflow modules.

The current-owned journals are important: do not use an old physical-history
snapshot as proof of the current output after subsequent operations.

### Cryptographic model

`proofs/crypto/tls/` owns the TLS development:

| Module / document | Role |
| --- | --- |
| `TLS.Security`, `TLS.RealEndpoint` | Final structured key-schedule theorem and reduction composition |
| `TLS.Core`, `TLS.Check` | Oracle requests, derivations, registrations and checks |
| `TLS.PrimitiveGames` | Explicit primitive experiments underlying assumptions |
| `TLS.OutputFunctionality`, `TLS.OutputSimulator`, `TLS.OutputEquivalence` | Independent output functionality, restricted simulator and equivalence |
| `TLS.RealHybrid`, `TLS.DPatternReduction`, `TLS.EndpointReduction` | Hybrid assumptions and costs |
| `TLS.Exposure` | Retained exposed-parent counterexample |
| `ORIGIN.md` | Bertie correspondence, limitations and exact security statements |

`TLS.Core.request` has `Register`, `Generate`, `Combine`, `Extract`, `Expand`
and `GetOutput`. That API is not already a network session manager. Its
`GetOutput` uses output handles, not unrestricted internal-secret access.
The simulator cannot read non-binder output keys. Preserve both boundaries.

The original Bertie/Rocq development was a starting point, not an already complete
proof whose missing games could be imported as axioms. The structured F*
development proves its reductions explicitly. Do not revive the source model's
old gaps as assumptions in the active-network extension.

## 9. Verification environment and commands

Use the existing pinned toolchain; do not upgrade casually:

| Component | Pin |
| --- | --- |
| F* nightly | `nightly-2026-11-11` |
| F* commit | `2e55dbb27490de187f639daccd757014fef42e67` |
| EverParse | `72608ae1af92ab6ae9a84fb45c82a4b6397d5562` |
| hacl-pulse | `da2614194222fa1643973ba59df4db969ce525cd` |
| Atlas SSProve dependency | `050a84f73fbe73e9730bdb8254029f37327ac0bc` |

The F* executable is `tools/everparse/opt/FStar/bin/fstar.exe`.
It displayed `2026.11.08~dev`; the pinned commit is authoritative.
See `scripts/build-everparse.sh`, `scripts/build-hacl-pulse.sh` and
`scripts/setup-ssprove.sh`.

Run from the Atlas root:

```sh
# Smallest relevant target; interface dependencies are handled by make.
make -s -C proofs/crypto/bridge -j1 \
  _cache/Atlas.KeySchedule.PairedHandshakeSecurity.fst.checked \
  OTHERFLAGS='--z3refresh --ext optimize_let_vc --query_stats'

# Integration after a coherent proof change.
make -s -C proofs/crypto/bridge verify -j1 \
  OTHERFLAGS='--z3refresh --ext optimize_let_vc --query_stats'

# TLS security suite, including expected-negative exposure tests.
make -s -C proofs/crypto/tls test -j1 \
  OTHERFLAGS='--z3refresh --ext optimize_let_vc --query_stats'

git diff --check
```

The bridge Makefile discovers `.fst`/`.fsti` modules and includes native
implementation verification roots. New files here therefore affect integration.
If reorganizing into a separate directory, wire its verification explicitly.

Use serial builds (`-j1`): this is a shared machine, not a dedicated sandbox.
Do not change global resource limits, interfere with unrelated processes, or
edit sources while an active verification command is consuming them.
Do not delete broad caches merely to force progress.

No admissions, new project-local axioms, lax checking or increased resource
limits were used for the final theorem. Maintain `z3rlimit <= 10`.
Explicit primitive security premises are different from assuming a desired
game hop or native correspondence.

### Last successful evidence

Before the publication of `02072e7d`, full bridge integration and the TLS suite
passed (session shell 2809). The expected-negative regressions were:

- `TLS.Negative.ExposedParent.fst`
- `TLS.Negative.InternalGet.fst`
- `TLS.Negative.SimulatorRead.fst`

Local historical logs, if still available:

```text
/home/nswamy/.copilot/session-state/4bbbb198-0adc-4d49-a643-9dbe2b9a1b1f/files/
  atlas-paired-handshake-security.log
  atlas-paired-security-integration.log
  atlas-paired-security-exposure.log
  atlas-paired-handshake-native.log
  atlas-native-paired-integration.log
```

These are historical evidence, not proof that future modifications pass.
The handoff is documentation-only; no fresh full verification run is needed
solely for adding it.

## 10. F* proof engineering lessons worth retaining

- Large native proofs became easier at fuel 1 / ifuel 0, not with more fuel or
  a larger SMT limit. Opaque policy predicates keep local contracts from
  exploding the context; reveal them only where needed.
- A unit-valued `match` may fail to export the branch facts SMT needs.
  Factor a local lemma with an explicit postcondition, then invoke it.
- Equality of higher-order observation tests did not automatically transfer
  probabilities. An explicit `D.expect_ext` over the two indicator functions
  solved the final transfer obligation.
- Event-list length was a better termination measure than oracle-code
  structure for deterministic execution through `O.Call` continuations.
- Implementation declaration order must respect the `.fsti` order:
  `replay` precedes `interpret`, which calls it.
- At ifuel 0, invoke slice/split lemmas explicitly rather than unfolding
  recursive list operations in a large context.
- Isolate simple encoding facts such as empty-byte encoding in small lemmas.
- Qualify record fields when dependent elaboration becomes ambiguous
  (`.HT.action`, `.Refresh.decision`).
- Preserve separate protocol-produced and physically transmitted histories,
  actual returned write counts, and workflow versus outer status.

Do not interpret these engineering techniques as permission to hide essential
security conditions behind opaque predicates. The public theorem interface must
make the model and its assumptions inspectable.

## 11. Git and operational handoff

Inspect both worktrees before editing; preserve unrelated user changes.
The active development branch is `keyschedule_crypto_proof`, not Atlas `main`.
The proof branch was pushed successfully and its remote SHA matched local HEAD.

SSH push failed in this environment because no accepted SSH key was available.
The authenticated GitHub CLI account succeeded through an invocation-local HTTPS
rewrite, without changing the configured remote:

```sh
# Use only when a push is authorized.
git -c 'url.https://github.com/.insteadOf=git@github.com:' \
  -c credential.helper= \
  -c 'credential.helper=!gh auth git-credential' \
  push -u origin keyschedule_crypto_proof
```

Do not print tokens or edit global authentication configuration. A future agent
should recheck credentials rather than assume this environment is unchanged.

Commit coherent verified increments with the required session attribution.
This handoff is a separate documentation increment after the published theorem;
the revision table above deliberately describes the implementation baseline.

## 12. First actions for the next agent

1. Read sections 1, 3-6 and the short first reading pass in section 8.
2. Inspect branch/worktree status and any instructions added since this handoff.
3. Write down the proposed active-network actions, session/acceptance/matching
   definitions, leakage and trust assumptions before implementing reductions.
4. Identify every honest-prefix dependency that the new runner must replace,
   distinguishing reusable local correspondence from honest-peer conclusions.
5. Present the precise target theorem and unresolved security-definition choices
   for review; do not present a compiled interface as a proved security result.
6. Proceed in verified, coherent increments only after the definition is clear.

The success criterion is not "more Atlas code covered under the existing
premises." It is a theorem whose attacker can actually interfere with the
handshake, whose authentication conclusion derives the necessary peer
relationship, and whose computational experiment remains connected to native
execution without assuming the desired equivalence.
