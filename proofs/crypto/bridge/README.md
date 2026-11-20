# Atlas key-schedule correspondence

This bridge connects Atlas's concrete SHA-256/HMAC/HKDF specifications and
Pulse key-schedule contracts to the real computations of the
[structured TLS security model](../tls/README.md). It covers **no selected PSK,
SHA-256, and a 32-byte accepted shared secret**, including the X25519 profile.
The conditional paired-handshake result is
[`PairedHandshakeSecurity.security`](Atlas.KeySchedule.PairedHandshakeSecurity.fsti).
It does not claim a probabilistic refinement of arbitrary Atlas executions.

For the distinct active-network experiment, see [Active handshake](ACTIVE_HANDSHAKE.md).
`ActiveClient.handshake` proves a local authentication alternative, and
`ActivePrefix.security` and `ActiveFinishedOnline.security` prove primitive
game bounds. These are not yet a probability bound for native concurrent Atlas.

## Conditional native handshake theorem

`PairedHandshakeSecurity.program` is a constructed chronological observation
program, not a supplied endpoint execution tree. `replay` identifies its result
on the actual recorded entropy with the native server's sent bytes, the client's
sent and received bytes, and the client's workflow status. `interpret` proves
this identification uniformly for all native journals with the same public
configuration, connection flags, fuel and initial RNG history, using fixed
callbacks. The proof derives the startup sample, hello transcripts, traffic
keys and honest-flight input prefix from the native endpoint receipts.

`security` combines that native interpretation with:

```text
| Pr[real observation satisfies test] - Pr[ideal experiment wins] |
  <= PublicHandshakeMixture.cost
       limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost
```

Here `real` is the constructed program's distribution and `ideal` is the paired
SSProve output-simulator experiment. The program is sequential, has total mass
one, and produces its explicit invalid-outcome marker with probability zero.
Failures, RNG rejection, fuel exhaustion and partial physical writes remain
in the observation distribution; there is no success conditioning.

The hypotheses are explicit: the existing context-specific cryptographic
reduction assumptions, realizing primitive/serialization/signing/client
callbacks, the per-call RNG law, native driver contracts and honest causal
transport, and per-operation read/write policies (`endpoint` and `client_law`).
Neither whole-execution observation equality nor probability equivalence is
assumed. The theorem takes no arbitrary endpoint entropy program or whole-tree
admissibility premise.

The scope is honest matched **no-PSK SHA-256/X25519** peers with the P-256
CertificateVerify/leaf profile, uncompromised selected ephemerals and no
internal-parent exposure. Issuer validation can still use RSA/P-384.
The observed client status is the handshake **workflow** status: outer
connection success additionally checks read-ahead and installed application
keys. Application traffic, the server's final status, other KEX profiles and
an arbitrary active-network TLS security theorem are not claimed.

The [active-attacker handoff](ACTIVE_ATTACKER_HANDOFF.md) records the next
priority: define and prove an active-network handshake theorem before extending
application-data security. Its proposed model is not an existing verified result.

The module notes below describe the intermediate results and their individual
boundaries; the theorem above supplies their scoped endpoint composition.

## Transport and implementation correspondence

**Bounded transport contracts:** `common/Common.TCP.fsti` now gives
bounded counts and exact physical prefixes for both `read_full` and `write`,
matching short transfers from `c_stubs/common_tcp_custard.c`.
`Common.BufferedTCP.write` also exposes the bounded count.
The affected sample readers reject
incomplete frames rather than parsing unwritten buffer bytes; framed TFTP
and YMODEM readers present an empty logical input on an incomplete frame,
retain the actual physical receive history, and return `ConnectionFailed`.
`make test-tcp-io` exercises the real C boundary, including EOF after every
prefix of a four-byte input and failed writes. The affected TLS writers now
verify with bounded counts, including the server's legacy raw local writers.
Complete bridge verification, the three exposure regressions, the root
implementation build, extracted key-schedule bindings, and Atlas loopback
regressions pass with these contracts. This repairs the transport prerequisite;
it is a prerequisite of the conditional endpoint theorem above.

`make test-atlas-loopback` retains the successful application/KeyUpdate
exchange and adds twelve short-write cases: application sends, KeyUpdates,
and close-notify, on each endpoint, with zero-byte and one-byte prefixes.
A linker wrapper sends the prefix through the real C transport and injects
the short count at the extracted driver's external boundary. The tests
require failure, exactly one close, rejection of subsequent sends, and no
further reads or writes; the peer must not accept a truncated record.
Eight additional cases interrupt the Hello or first protected-handshake
record on either endpoint, again at zero-byte and one-byte prefixes. These
require a failed public handshake with no returned driver, exactly one close,
no subsequent I/O or connection retry, and rejection by the peer. Faults arm
at the selected record's actual write, so preceding handshake reads remain
allowed. In particular, the server protected-record case exercises the
automatic local-action dispatcher's terminal transport-failure branch.
These complement the actual EOF/error tests in `make test-tcp-io`.

The generic sample driver now accepts bounded write counts from its endpoint
hooks, stops with `DriverRunTransportFailed` on a short write, and retains the
actual sent prefix separately from the protocol-produced history. The Calc,
TFTP, and YMODEM adapters preserve those distinct histories through cleanup.
The extracted Calc regression exercises this failure path against the actual
C transport. These callers verify against the corrected write contract.
The HTTP sample likewise reports incomplete sends, stops before subsequent
segments or response reads after a short write, and propagates send failure
through request/response exchanges. Its extracted short-I/O tests exercise
actual socket failures and nonzero partial writes.

The client and server `Driver.Interrupted` modules provide separate ownership
for a physically sent strict prefix of the protocol-produced wire log. They
retain the actual post-processing connection state, canonical progress,
receive accounting, and server credentials. Their close operations preserve
an exact physical-history snapshot while following the existing endpoint
cleanup discipline. Their `finish_write` lemmas construct live or interrupted
ownership for an arbitrary bounded returned count, using the exact physical
prefix and an already-updated history reference; they do not assume that a
write completed. The prefix lemma is shared with the generic protocol driver.
Normal live-driver ownership remains unchanged. Both `Driver.BufferedNetwork`
modules now use this ownership for local writes and retain their existing
entropy/protocol-response correspondence. Their traced and untraced local
write interfaces additionally retain a duplicable snapshot taken at the
actual post-write point. Its sent history is the entry sent history followed
by exactly the returned-count prefix of the produced output, including
incomplete writes. This is stronger than merely retaining an unspecified
strict prefix or proving history growth. The server's bounded local-action
drain now composes these snapshots into its transmitted-output journal;
whole-handshake public observations remain separate.
The server's traced buffered local writer additionally retains
`Interrupted.after_write_sent`, indexing both physical ownership and the
current history reference by that exact returned-count prefix.
`Server.HandshakeTrace.Current` provides joint execution/ownership journals,
with verified empty, single-step, complete-prefix resume, concatenation, and
widening operations. They retain credential ownership and the same entropy
suffix. Conversion to the snapshot API takes a fresh snapshot from current
indexed ownership; it never treats an older snapshot as current equality.
`BufferedLocal.current_execution` now retains one step list jointly with the
actual RNG log and current physical sent history through local dispatch and
recursive draining. Complete prefixes resume live ownership; a partial write
is terminal and retains its original recorded count. The actual outer
workflow now composes these current-owned journals directly. Legacy local
APIs still use the fresh-snapshot observation adapter.
Separate `Driver.NetworkOutput`
lemmas prove that receive-side processing emits no bytes, including rejection
and the client's coalesced-handshake case, so those writes cannot be partial.
The conditional endpoint security transfer is provided by
`PairedHandshakeSecurity`.

The server's legacy raw `Driver.Local` writers return the actual protocol
response and physical write count. Their correctness predicate relates the
state transition to the complete generated output and the physical history
to precisely the written prefix. On an incomplete write they close the
socket once, preserve the resulting state and exact history snapshot, and
return closed ownership. The local-action dispatcher reports
`ServerDriverLocalTransportFailed`, and draining stops without another
operation or close. Exact-output slice restoration is shared by the complete
and interrupted paths. The interface and complete implementation verify.

The client `Driver.Core` local-action drain and handshake workflows now retain
conditional live/interrupted ownership and stop on incomplete writes. Their
existing protocol responses and exact entropy/start provenance are preserved;
an interrupted handshake returns `DriverWorkflowStepFailed` with the actual
written count. Non-sending certificate validation and signature verification
recover normal ownership using `Driver.LocalOutput`. `Driver.Connect` closes
interrupted transports and returns failure rather than attempting further
handshake I/O. Both complete modules verify against the bounded contract.
`Driver.Close` now preserves conditional ownership through close-notify too.
An incomplete write returns `DriverWorkflowStepFailed` and closes the
interrupted transport without entering the peer-wait loop. Its status
correctness predicate includes the bounded write count, so successful protocol
processing alone no longer implies successful close-notify transmission.
The complete close implementation is an explicit bridge verification root.
Client `Driver.Send` now returns a completion-indexed result for application
data and both KeyUpdate forms. Incomplete sends retain the actual local
protocol-step witness and strict physical prefix instead of pretending that
protocol processing failed. Connected/interrupted ownership and monotonic
history-recall helpers carry this distinction into the public driver.
The public send and KeyUpdate wrappers close interrupted transports and
return the existing workflow-failure status. A failed automatic KeyUpdate
flush closes once and prevents the following send or receive. The channel's
application log counts confirmed sends, not a partially transmitted record
that the protocol state has already produced. Send and the complete public
driver module verify. `Driver.Receive` also carries completion-indexed ownership
through recursive local processing. It stops on an incomplete write before
reading a normal-driver control snapshot, retains the actual network response,
and returns a zero-length workflow failure. Its public wrapper closes exactly
once without further I/O. The complete receive, Core, and public driver modules
verify together.

The server `Driver.BufferedHandshake` now handles bounded classical and hybrid
ServerHello writes, returning the actual response/count and retaining
live/interrupted ownership. Its combined selection/derivation/send operations
return `ServerFlightTransportFailed` on an incomplete write, without changing
the protocol-produced state or credential provenance. `Driver.LocalOutput`
proves that non-sending local operations, including shared-secret derivation,
have zero-length writes.
Both ServerHello write sites additionally retain the actual output buffer,
bounded count, end-to-end response relation, and exact post-write TCP snapshot.
The combined classical and hybrid flights preserve a `flight_observation`:
the requested prefix accounts for the entire logical sent-history change,
while the actual-count prefix accounts for the physical snapshot.
`ServerFlightTransportFailed` is equivalent to an incomplete write; derivation
and readiness failures record zero output. Selection and derivation explicitly
preserve sent history. Both combined flights now return `current_flight`,
sharing the actual output-buffer/write-count witness with current physical
ownership. Derivation and readiness failures retain a zero-output witness.
The outer workflow composes this current-owned flight directly into its
mixed journal. These operational facts do not extend the cryptographic
reduction's selected-X25519 scope.

`BufferedLocal` and `BufferedWorkflow` also stop after incomplete writes, with
explicit `LocalTransportFailed` and `HandshakeTransportFailed` outcomes.
Their conditional ownership retains the exact physical prefix; their local
execution journals, bounded entropy draws, selection provenance, and signing
provenance remain intact. A transport failure does not fabricate a protocol
error or discard a successfully executed local step. These complete modules
verify together with `BufferedHandshake`. `BufferedTopHandshake` now carries
the interrupted ownership and complete entropy/signing trace to its caller.
`BufferedAccept` closes that transport exactly once and reports
`BufferedAcceptTransportFailed`; normal branches retain their existing
behavior. Both wrappers and the interrupted-ownership implementation verify,
and the bridge build explicitly includes the accept implementation.
`BufferedClose` also stops immediately on an incomplete close-notify write,
closes the interrupted transport, and reports `BufferedCloseFailed` rather
than entering the peer-wait loop. Its complete implementation verifies.
`BufferedSend` now distinguishes `BufferedSendTransportFailed` from protocol
failure for application-data and KeyUpdate records. Its interrupted ownership
retains the physical prefix, and a monotonic-history recall proof relates it
to the entry channel snapshot. The public server maps this to its existing
workflow-failure status and closes exactly once; failed automatic KeyUpdate
replies stop the following send or receive. The send, receive, and public
server driver implementations verify together. Legacy raw-driver writers
remain pending; their verified raw-close helper already retains a physical
history snapshot and strict-prefix ownership through cleanup.

From the Atlas root, after `./setup.sh`:

```sh
make verify-key-schedule-bridge -j4
```

This builds the structured proofs, generated wire dependencies, bridge, and
imported Atlas implementations. It uses the same pinned F* commit as SSProve.
The source build reports a development version, rather than the nightly's
release name; the wrapper checks the exact commit.

## What is proved

| Module | Result |
| --- | --- |
| `Atlas.KeySchedule.Encoding` | Byte-sequence/list and byte/bit conversions, lengths, and two-sided round trips for byte-aligned bitstrings. |
| `Atlas.KeySchedule.Finite` | A bounded ghost specification has an agreeing total mathematical function, constructed with finite tables. |
| `Atlas.KeySchedule.Primitives` | Such a total SHA-256/HMAC/HKDF primitive record exists and agrees with `TLS13.Crypto.Spec` on the supported inputs. |
| `Atlas.KeySchedule.Constants` | Exact zero-secret encoding and equality of the model's labels with Atlas's labels. |
| `Atlas.KeySchedule.Derivations` | All nine no-PSK schedule values equal encoded `TLS13.Keys` results: early secret, derived early salt, handshake secret, derived handshake salt, master secret, and both handshake/application traffic secrets. X25519 rejection remains `None`. |
| `Atlas.KeySchedule.CoreLink` | `concrete_completed` relates actual structured-Core log rows to those Atlas values, using the existing Core provenance and store invariants. This is not a disconnected replacement evaluator. |
| `Atlas.KeySchedule.Buffers` | Non-extracted Pulse harnesses call the actual key-schedule, hashing, Finished serializer and transcript-copy operations. The adaptive harness derives application secrets from the transcript containing the Finished computed with its own server handshake key. |
| `Atlas.KeySchedule.Reachable` | Reachability implies exact stored base-secret and present traffic-material correspondence at the actual `TH_SH`/`TH_SF` checkpoints, without key updates. Traffic material includes the secret, algorithm, key and IV. |
| `Atlas.KeySchedule.Entropy` | Ideal uniform byte sampling, normalization, exact point probabilities, and factorization of independent-call expectations. These laws do not follow from the OS RNG's length-only contract. |
| `Atlas.KeySchedule.EntropyPartition` | A uniform buffer partitions into independent uniform slices. Covers the server's actual 128-byte material layout, preserves RNG failure in the expectation equation, and gives exact probability `2^-256` for any particular 32-byte server random, including the HRR sentinel. |
| `Atlas.KeySchedule.RandomTrace` | An explicit conditional per-call entropy contract and its composition over bounded adaptive call traces. Proves expectation equivalence and normalization, including failure and stopping. Does not assert that the OS RNG satisfies the contract or that endpoint execution already matches the trace interpreter. |
| `Atlas.KeySchedule.X25519` | A total mathematical realization of Atlas's actual X25519 public/shared-secret specifications, including clamping and `None` rejection; normalized sampling, agreement, and zero rejection probability for two honestly generated shares. |
| `Atlas.KeySchedule.DH` | Instantiates the structured Core's total DH interface with encoded X25519 seeds and shares. The completion agrees exactly on honest generated peers; equal public shares preserve the shared secret even when raw private seeds differ. |
| `Atlas.KeySchedule.DHExecution` | The actual two-`Generate`/`Combine` Core program has exactly the independent raw-seed distribution, including its final state. It installs the honest shared key and its direct log row, even if the second public share overwrites the first exponent. |
| `Atlas.KeySchedule.DerivationExecution` | Actual real-Core extract/expand operations install computed keys and direct log rows when their inputs are present and their handles are fresh. Includes exact returned-state equations and framing of the other stores. |
| `Atlas.KeySchedule.Plan` | Compiles public derivation operations into bounded Core oracle programs; proves their execution through both the raw and checked Core interfaces, keeping secret-value witnesses out of the compiled commands. |
| `Atlas.KeySchedule.NoPSKExecution` | Constructs the nine-query no-PSK schedule, derives readiness from the honest DH execution, proves all nine key/log rows and their parent/transcript layout, and establishes acceptance by the mode/share checks for compatible transcripts. |
| `Atlas.KeySchedule.SelectedX25519` | Reachability ties the selected X25519 wire shares and recorded private seeds to the accepted shared secret. Matched endpoints with the same ClientHello/ServerHello give exactly the internal exchange evaluator's public shares and shared secrets. |
| `Atlas.KeySchedule.ClientEntropy` | The actual TCP connection harness retains complete successful startup draw-group provenance. Reachable X25519 checkpoints identify the advertised share and shared secret computed from the recorded client seed. The configured initial state has no prior start. |
| `Atlas.KeySchedule.ServerEntropy` | Whole-server-run provenance identifies the actual successful 128-byte event supplying the selected random and seed; reachable X25519 checkpoints identify their public share and shared secret. The server initial state has no prior selection. |
| `Atlas.KeySchedule.Signing` | A total realization of checked P-256 signing on 130-byte CertificateVerify inputs, an actual Pulse signing harness, and one-call observation equivalence and normalization under the conditional RNG law. Retains capacity and signing failures; not a whole-endpoint refinement. |
| `Atlas.KeySchedule.Transcript` | Bounded total realization of Atlas's actual handshake parser for the hello prefix, selected mode and X25519 handles; Atlas's canonical ServerHello constructor selects no PSK. Explicit PSK-selection extensions, HRR and unsupported suites are not treated as this no-PSK profile. |
| `Atlas.KeySchedule.Checkpoints` | Accepted ClientHello parsing and supported ServerHello mode/share give serialization parseback; both actual `TH_SH`/`TH_SF` checkpoints preserve that hello prefix. The bounded parser then satisfies the checked schedule's mode/share compatibility conditions. |
| `Atlas.KeySchedule.ServerHello` | Atlas's actual send-path witness and resulting stored ServerHello have the no-PSK/SHA-256/X25519 profile and parse back correctly, under the existing sentinel/size/suite guards. |
| `Atlas.KeySchedule.ClientHello` | Reconstructs the actual canonical ClientHello from public auxiliary fields and a supplied X25519 share, without retaining selected private material. Proves producer equality, the selected share, the wire-size bound, and unconditional parseback of the constructed message. |
| `Atlas.KeySchedule.Hellos` | Constructs a total adaptive-game hello callback from explicit public inputs and the two DH handles. Proves exact serialization, a uniform size bound, and checked mode/share compatibility through arbitrary bounded suffixes. |
| `Atlas.KeySchedule.AdaptiveFrontend` | Combines the concrete hello callback, a bounded public flight callback, and the exact Finished builder. Proves checked compatibility for every replacement handshake output, discharging the independent-seed model's callback-compatibility premise. |
| `Atlas.KeySchedule.AdaptiveFlight` | Branches on the optional signed flight: failure observes only handshake outputs and requests no application keys; success constructs Finished and continues. Both branches satisfy the 16-query bound and the existing conditional oracle-program security theorem. |
| `Atlas.KeySchedule.AdaptiveFlightExecution` | Proves exact checked schedule execution for both branches, retaining only the handshake store prefix on failure. The concrete hello/Finished realizations establish its frontend compatibility without assuming signing success. |
| `Atlas.KeySchedule.ServerFlight` | Builds the actual empty EncryptedExtensions, single-entry Certificate, and P-256 CertificateVerify flight from the public hello prefix and a signing sample. Retains failure as `None`; connects successful suffixes to actual producer state equations and recorded signing nonces. |
| `Atlas.KeySchedule.WriteReplay` | A bounded public write controller checks readiness before each action and distinguishes completion, exhausted fuel, non-readiness, partial writes, and protocol failure. Local receipts imply exact server-journal bytes, action count, and terminal status. |
| `Atlas.KeySchedule.ServerFlightReplay` | Constructs the server's protected EE/Certificate/sign/CV/Finished command sequence from public hellos, a separate signing sample, and the current traffic output. Every replacement key gets its own Finished and record encryption; replay attempts at most five local actions. |
| `Atlas.KeySchedule.ServerFlightSampling` | Delays the signing RNG call until the two unsigned sends complete with fuel remaining. Proves exact flight output and entropy-journal correspondence, and normalized conditional sampling under the explicit per-call law. |
| `Atlas.KeySchedule.ServerLocalPrefix` | Extracts the protected flight from an actual mixed server journal, with exact physical output and entropy. The outer return receipt establishes its caller-supplied budget; supported-profile readiness excludes intervening network/refresh actions and negative readiness exits. |
| `Atlas.KeySchedule.ServerKeyInstallation` | Recovers legal installation updates and their exact record keys. Ready installations succeed without I/O or entropy; two priority-selected handshake installations establish protected-flight entry with write sequence zero. |
| `Atlas.KeySchedule.ServerInstallationPrefix` | Extracts the exact zero-, one-, or two-installation prefix from the actual mixed journal and remaining outer fuel. Proves silent exhaustion at fuel zero/one, or protected-flight entry at fuel two or more. |
| `Atlas.KeySchedule.ServerPostHello` | Public controller for the two silent installations followed by the bounded protected flight. Proves exact actual-prefix bytes, action count, entropy, recovered signing source and local replay status; preserves all mass under the explicit conditional RNG law. |
| `Atlas.KeySchedule.ServerPostHelloReceive` | Composes the eight-action local prefix with the complete bounded CCS/Finished receive loop. Proves exact actual outer status, physical sent/received histories, read observations and entropy; reuses the same delayed signing sample and rebuilds the receive transcript under the supplied server traffic key. |
| `Atlas.KeySchedule.ServerAwaitFinished` | Extracts the next actual empty local probe and network operation after application installation, retaining causal input receipts and exact outer fuel/failure accounting. |
| `Atlas.KeySchedule.ReadReplay` | Public bounded read controller with a verified TLS-header classifier. Replays authorized actual chunks under a per-read public transport policy, including empty reads and exhaustion before processing newly received input. |
| `Atlas.KeySchedule.ClientRead` | Reuses the public bounded reader for actual client buffered operations. Derives the pending-input receipt from logical/physical history coherence and preserves exact chunks, accumulated input, remaining fuel and exhaustion precedence. |
| `Atlas.KeySchedule.Adaptive` | A 16-query oracle driver generates/composes DH, derives and reads handshake outputs, constructs Finished from the returned server key, then derives and reads application outputs. Instantiates `TLS.Security.bound` for this adaptive program under its explicit reduction assumptions. |
| `Atlas.KeySchedule.AdaptiveExecution` | Exact checked real-Core semantics for both derivation phases, all four output reads, and the intervening key-dependent Finished callback, including the final state and arbitrary observations. Its material agrees with the adaptive Pulse harness when their Finished callbacks agree. |
| `Atlas.KeySchedule.AdaptiveDHExecution` | The complete checked 16-query program equals the independent-seed evaluator in full-state expectation and public-observation probability. Transfers structured security to that seed model, including adaptive Finished use. |
| `Atlas.KeySchedule.Finished` | Bounded total realization of Atlas's actual Finished calculation and wire serialization. Appending Finished adds exactly 36 bytes and preserves parsed hellos for every 256-bit handshake output, including ideal outputs. |
| `Atlas.KeySchedule.FinishedTransition` | Legal Finished send/receive transitions from reachable states produce the adaptive callback's transcript. The client's actual atomic receive transition installs the matching server application traffic material. |
| `Atlas.KeySchedule.Records` | Exact protected-handshake wire bytes from the actual serializer, plus bounded physical-prefix and write-completion observations. The total encoder takes traffic outputs, not internal parents, and agrees for every 256-bit replacement output. |

`Records.concrete` fixes only a plaintext bound, AEAD algorithm, and sequence
number; its arguments are the plaintext handshake bytes and traffic output.
It derives the algorithm-specific key and IV, forms the record nonce and
header, seals the TLSInnerPlaintext, and serializes the outer record.
`handshake_write_state` connects either endpoint's installed record state to
the corresponding checked handshake output using the existing key-schedule
and record-key invariants. The `serialize` harness calls the actual protected
handshake serializer and proves equality of its written prefix to this encoder.
As in the underlying serializer, it leaves the record state unchanged:
sequence advancement belongs to the surrounding send transition. This is a
record-output correspondence, not yet a complete network-observation theorem
or an AEAD security claim.
`sealed_serialized` recovers the canonical header and exact serialization
from existing sent-seal and record-parseback contracts, without assuming a new
wire equation. `server_response` then identifies a successful protected
handshake response's actual output prefix with the same traffic-output encoder.
`observe_write` takes only these public packet bytes and a bounded returned
count. `write_correspondence` proves exact agreement with the transport's
physical prefix and completion flag, including zero and partial transfers.
`server_write` and `client_write` compose this with each endpoint's actual
protected-handshake response:
the observation is precisely the written prefix, not the entire generated
packet. This remains a per-operation correspondence; whole-endpoint control
flow and observation refinement are not yet established.

`X25519.run` models an internal exchange, not its public observation: its
results include shared secrets. It neither conditions on success nor replaces
rejection with a zero key. Its separate `run_succeeds` and
`zero_rejection_probability` proofs establish that honest exchanges always
succeed, without conditioning the seed distribution. Arbitrary peer inputs
can still reject. The finite realization is proof-only, like the primitive
realization.

`SelectedX25519.honest_call` also connects honest-peer acceptance to the
actual runtime KEX receipt: its returned flag is true and its output is the
same shared secret as the exchange evaluator. The new Crypto/KEX result
lemmas expose both outcomes of the existing binding contract, rather than
requiring a successful flag up front. This holds for every pair of 32-byte
private seeds, including all-zero raw seeds; it adds no seed-rejection bad
event or conditioning. It does not eliminate RNG, readiness, transport, or
public ServerHello-sentinel failures in the surrounding endpoint.

`EntropyPartition.server_material` factors a uniform 128-byte draw into the
server random `[0,32)`, selected private seed `[32,64)`, and remaining material
`[64,128)`, preserving arbitrary joint observations of all three. Its
`server_attempt` theorem also retains the distinct RNG-failure observation.
Neither theorem establishes the OS RNG's ideal sampling law or the driver's
complete call trace. The HRR-sentinel collision has nonzero probability and
must remain a rejection branch in that trace, not be dismissed as impossible.
`TLS13.Crypto.RandomTrace.random_bytes` calls the actual RNG and appends
exactly one event to a linearly owned ghost log. Successful events retain
the actual bytes; failed events retain the failure marker while the contract
still returns ownership of the actual output buffer. The logger itself
depends on no SSProve probability model. Logging alone does not prove
independence.

`LocalHandshake.try_start_handshake_traced` instruments the actual client
startup body: three 32-byte draws and, when enabled, the 96-byte hybrid draw.
The successful postcondition ties the log to the installed start record and
requires every recorded draw to have succeeded. The actual readiness query
now proves an equivalence: client role, new control state, and no prior start.
Failure preserves the original connection state and records no calls exactly
when that readiness condition is false; otherwise it records the complete
attempt with at least one failed draw. The legacy entrypoint
uses this same body with an allocated/freed ghost log, preserving its API.
`Handle.Local.handle_local_event_traced` and
`Client.process_local_event_traced` carry that log through the actual client
dispatcher. A successful start ties the final state to the recorded start
material; an unsuccessful start records the actual attempt and the exact
unexpected-message failed state. Every other local action leaves the log
unchanged, including its failure paths. `local_event_trace` relates the
actual final log snapshot to the entry history, rather than requiring Pulse
to infer a suffix from list append. The legacy APIs use the same bodies and
allocate/free only erased logs.
`Client.Driver.BufferedNetwork.process_local_event_traced` preserves this
same trace across actual channel writing and canonical-progress updates.
Its response and wire-log guarantees are unchanged.
`Client.Driver.Core.process_ready_internal_local_action_once_traced`
connects the actual internal-action scheduler: processed actions retain their
startup/unchanged-log classification, while no-op and external-payload choices
leave the log untouched. `driver_handshake_step_traced` and
`top_driver_process_one_local_action_traced` retain this relation through
certificate validation and CertificateVerify processing, including failed
authentication attempts. `driver_handshake_traced` carries the same log
through the actual recursive handshake, including network progress, pending
handshake draining, and every return. `Client.RandomTrace` proves the
composition bound: at most four calls per unit of outer fuel, each of width
32 or 96. Any failed RNG event entails `DriverWorkflowStepFailed`; unlike
the server, a failed client draw need not be the last event because startup
attempts all its draws. The legacy handshake wraps this same implementation
with an erased log. `Client.Driver.Connect.run_traced` retains this bound
through the actual TCP connection entrypoint, buffer conversions, successful
channel ownership, and failed-connect cleanup. TCP connection failure adds no
RNG events; additional post-handshake checks may still reject a run whose
entropy calls all succeeded. Its legacy API uses the same traced body.
The internal scheduler, handshake-step wrapper, and authentication dispatcher
also return `Core.ready_action_observation`: a physical-history snapshot
indexed by the actual output buffer and returned write count. No-op choices
snapshot the unchanged live history; dispatched actions retain the snapshot
from the actual buffered write. Count bounds hold even for protocol failure.
Certificate validation and signature verification preserve these observations
through their zero-output dispatches.
The traced buffered local dispatcher additionally returns
`Interrupted.after_write_sent`: live or interrupted channel ownership indexed
by the actual returned-count prefix, not merely a historical snapshot. Its
physical buffer and current TCP-history reference share that exact sent-byte
index on both complete and partial writes. The three Core traced dispatchers
distinguish snapshot observations from
`Core.ready_action_ownership`. The traced scheduler, handshake-step wrapper,
and authentication dispatcher retain current ownership; complete no-op and
authentication paths reconstruct it from live ownership and the functional
sent-history equation. Only legacy entrypoints forget the per-action index.
`Client.HandshakeTrace.Current` supplies the corresponding joint journal
predicate: the same step list indexes both the functional/entropy execution
and live physical ownership. Its verified empty, single-step, resume, and
concatenation operations preserve that index, including terminal partial
writes. Conversion to the older snapshot API takes a fresh snapshot from the
owned current history; it does not infer current equality from an old snapshot
or change recorded write counts. The actual recursive client loop now uses
these combinators: its returned journal and live/interrupted channel share the
same sent-byte projection, including terminal partial writes. The legacy
handshake wrapper converts this to a fresh snapshot with
`Core.forget_handshake_outputs`.
`Connect.run_traced` instead retains a joint `current_result`: one journal
indexes both its execution and the connected or closed result's current sent
history. Indexed cleanup preserves the exact history reference after freeing
transport resources, including partial writes and failed post-handshake checks.
The original connection API explicitly forgets the extra index.
The server workflow, connected traced wrapper, and traced acceptance now
retain the corresponding joint index through successful connection and every
failure cleanup path.
`Client.ActionTrace` now supplies the shared action/entropy relations and a
functional transition witness, retained by all three traced dispatchers.
The authentication cases expose their actual payload witness rather than
only a response classification. Complete writes are proved to reach the
resulting logical sent history. `Client.HandshakeTrace` composes these actions
with internal draining and completed network processing, chaining both state
and exact initial/final RNG histories. Its network lemma derives unchanged
sent history through coalesced processing and draining. The companion Pulse
output module packages and joins physical-history snapshots, preserves
terminal partial writes, and bounds journal length. The actual recursive
client handshake retains this journal, with at most two entries per unit of
outer fuel, through local actions, internal draining, network processing,
and empty exits. It shares the exact initial/final RNG histories with the
existing entropy and stored-start provenance.
`Connect.run_traced` exports the journal through TCP connection failure,
handshake failure cleanup, and post-handshake checks. An incomplete journal
write implies `StepFailed`; the
converse is deliberately not required because other failures also use that
status. `ClientEntropy.connect` preserves this same observation predicate.
These are execution-journal and current-ownership results, not yet an interpretation
of the full endpoint as a total public probabilistic controller.
The recursive handshake also retains whole-run stored-start provenance.
`Client.StartPreservation` proves that non-start local actions, received
records, coalesced handshake steps, and internal draining preserve the exact
stored start record, including failure responses. `Client.StartTrace` proves
the accompanying source algebra: a start is unchanged or comes from a
complete, ordered, successful startup draw group in the execution suffix.
The relation composes under later state-preserving steps and trace append.
`Core.ready_action_trace` now retains non-start preservation as well as
entropy classification. The recursive handshake composes `StartTrace.traced`
through authentication, network steps, draining, and all exits, so its final
stored start is unchanged or originates in an actual complete successful draw
group in this invocation's suffix.
`Connect.run_traced` preserves this same source relation through the TCP
entrypoint and cleanup, with the same final-state witness as its ownership
contract. `ClientEntropy.connect` calls that actual entrypoint and proves that,
when there was no entry start, every final stored start comes from a complete
successful draw group in this run. `ClientEntropy.initial` discharges the
no-entry-start premise for the configured state returned by the existing
client constructor. `ClientEntropy.checkpoint` then ties the recorded seed to
the reachable X25519 ClientHello share and stored shared secret. The bridge's
ordinary dependency graph now includes the actual client Core and Connect
implementations, not only their interfaces.

`BufferedLifecycle.new_server_with_credentials_traced` similarly reuses the
actual server initializer. It records exactly one 128-byte call and returns
a driver exactly when that event succeeds, retaining the original credential
and initial-state guarantees. Its legacy wrapper allocates/frees only a ghost
log. This initial draw must remain in the trace even when the driver later
discards its material and refreshes it. The initializer and traced server loop
accept a shared log; legacy convenience entrypoints use their private erased
logs.

`ServerCredentials.sign_certificate_verify_traced` records the actual
RSA-PSS salt or P-256 nonce call. Its trace is empty or contains one 32-byte
event; a returned signature requires a successful event. A successful draw
can still be followed by signing or certificate-verification failure, and
those branches retain the draw rather than relabeling it as an RNG failure.
The signature-validity contract and legacy API are preserved. The modified
RSA/P-256 signing proofs verify with rlimit 10.
`Crypto.sign_ecdsa_secp256r1_sha256` additionally exposes the exact optional
raw signature from hacl-pulse's P-256 specification, including invalid
scalar/nonce and length failures. A successful result is exactly `r || s`,
not merely some signature accepted by the verifier.
`Crypto.ECDSAEncoding` defines its canonical DER wire encoding. The actual
`ServerCredentials` encoder now proves exact equality to that encoding:
the zero scan finds the first required scalar byte, each INTEGER copy
preserves its surrounding buffer, and the final SEQUENCE contains exactly
the two encoded scalars. This covers zero scalars, leading zero bytes, and
the extra zero padding required for a high first bit, with total length
between 8 and 72 bytes. The runtime encoder is unchanged; the new proofs
use rlimit 10.
For this connection, `X509.Key.certificate_raw_public_key` also proves
P-256 extraction completeness when the output buffer has at least 64 bytes.
The proof follows the actual EC-point copy, algorithm selection, and
whole-certificate validator, including validation failure and trailing input.
`Client.CertificateVerify.verify_peer_signature` consequently exposes exact
Boolean verification for a P-256 credential and the P-256/SHA-256 scheme,
not only soundness of successful verification. The other algorithms retain
their previous contracts; neither parser nor verifier runtime behavior changes.
`ServerCredentials.private_material` is an immutable, erased snapshot of the
loaded private scalar or exponent, preserved by credential cloning and related
to the actual secret buffer by its ownership invariant. The strengthened
`sign_certificate_verify_traced` contract connects that snapshot, the actual
message, and the recorded nonce to the exact optional P-256 wire signature.
`Crypto.P256Signing` models capacity rejection without an RNG call, RNG
failure, raw-signing failure, verifier rejection, and successful canonical DER
output separately. It does not assume that the private key matches the
certificate. The exact functional clause is conditional on the P-256 scheme;
RSA retains signature validity and draw classification, not an exact signing
distribution. The legacy signing API preserves its existing contract by
explicitly forgetting the stronger trace predicate. The paired endpoint theorem
propagates the P-256 clause through public observations.
`Signing.concrete` constructs an agreeing total callback on 130-byte
CertificateVerify inputs and 32-byte nonces using proof-only finite tables.
Its `sign` harness calls the actual public traced signer and identifies its
optional output with this callback on the recorded event. `run_refines` and
`run_normalized` give the corresponding no-call/one-call interpretation its
conditional ideal-RNG observation law and total probability mass. Rejection
remains `None`; successful signing is not obtained by conditioning away failed
nonces or verifier failures. These are per-operation results, not a
probabilistic interpretation of the complete authentication dispatcher or TCP
endpoint.
`Signing.stored_refines` connects the whole server's signature-source contract
to the same finite signing realization. If CertificateVerify was absent at
entry and is present later under a P-256 credential, the final stored signature
is exactly the callback's successful output for the stored 130-byte input and
an actual successful 32-byte nonce event. Explicit prefix/suffix witnesses
locate that event in the run's entropy suffix. This also applies when the run
fails after signing. It does not infer uniformity of a retrospectively selected
successful nonce, or remove failed attempts from the execution distribution.
`Server.Auth.process_sign_certificate_verify_traced` carries that same log
through the actual transcript hashing, signature-input construction, signing,
and state update. Its functional trace names the exact CertificateVerify input
computed from the entry transcript, rather than an unrelated signed message.
`signing_state` connects successful output to the exact stored CertificateVerify
and updated state; rejection gives the exact unexpected-message failed state.
The response is `StepOk` exactly for a returned signature and
`IllegalTransition` otherwise. Both cases return zero output lengths and
leave the network/application buffers unchanged. The outer server credential
dispatcher retains these facts in `traced_local_transition`: for P-256, its actual
entropy suffix determines the signature and exact signing-state transition, including
rejection, while non-signing actions record no draws. Its signing branch also
preserves both output buffers exactly. Legacy authentication and dispatcher
wrappers explicitly forget the stronger trace. The buffered network wrapper
retains it through the actual channel write and canonical-progress update,
including both unchanged output buffers for signing.
The same log now crosses `Server.process_local_event_with_credentials_traced`
and `Server.Driver.BufferedNetwork.process_local_event_traced`, including the
actual channel write and canonical-progress update. Their shared trace
predicate records no draws for non-signing actions and retains the signer's
draw/result relationship for CertificateVerify. Legacy entry points allocate
and release an erased log around these same bodies. Automatic local-action
processing and fuel-bounded draining now share that log too: each action draws
at most once, every draw has width 32, and any failed RNG event is the final
event and entails `LocalStepFailed`. Exhaustion is retained separately from
success. These operations preserve the exact stored server selection.
Automatic local-action processing and draining also retain an ordered
`Server.LocalTrace` journal. Each entry relates its before/after states, response,
actual dispatch output buffers, and entropy suffix through the existing legal
local-step contract and the stronger signing relation. Entries also retain
the actual bounded write count. Concatenating the
entries' entropy gives exactly the suffix of the shared RNG log. The entry
count is fuel-bounded, and a failed protocol step or partial write can only be the
last entry; no-call exits preserve the state and contribute no entry or draw.
`LocalTransportFailed` holds exactly when the journal contains a partial write.
The journal retains a snapshot of the actual TCP history: its sent bytes are
the entry history followed by each recorded output's actual-count prefix,
in order. Complete processed journals reach the final logical sent history;
this equation composes the final snapshot through the recursive drain.
Classification uses protocol status and actual completion from the outset,
without treating a partial write as a temporarily successful journal.
The outer workflow still summarizes away this transmitted-output journal.
This retains exact P-256 signing provenance across the real recursive drain,
not just draw counts. `Server.SignaturePreservation` proves that legal server
steps other than signing preserve both the stored CertificateVerify and its
signing-input snapshot. The legality and server-role premises matter: sending
CertificateVerify must use the stored value, and client-only receive/verify
events are excluded. Failed signing also preserves these fields.
The network-byte correctness and consumed-prefix contracts imply the same
preservation property, including decode errors, received fatal alerts, and
stuttering outcomes. The actual `BufferedNetwork.drive` exposes it through
buffered reads and every return, including fuel exhaustion.
Both actual select/derive/ServerHello flights (classical and hybrid) also expose
this frame on success and failure. The exact server-start state preserves the
same fields.
`LocalTrace.signature_source_follows` consequently shows that a final
signature/input pair is either unchanged from entry or comes from a successful
signing entry in the actual journal; a failed attempt cannot serve as its
producer. `Server.SignatureTrace` embeds that producer's entropy in the exact
whole-run trace using explicit prefix/suffix witnesses. Its source relation
composes across concatenation and signature-preserving state changes.
The outer handshake workflow summarizes the journal without losing this
signature/input provenance. These are operational provenance results, not a
total probabilistic controller interpretation.
`Server.HandshakeTrace` provides the composition algebra for the next outer
journal: startup, local-action journals, ServerHello flights, completed network
processing, and stopped refresh draws. Valid entries use the existing
per-operation contracts. Its network lemma derives unchanged sent history
from consumed-input correctness and zero network output. Concatenation
preserves state chaining, entropy order, and terminal partial writes; complete
writes reach the final logical sent history even when the protocol rejects.
`Server.HandshakeTrace.Output` packages the same journal with an exact physical
snapshot and entropy suffix. Its Pulse composition helper retains the final
snapshot, proves the processed prefix reaches the intermediate logical history,
and joins both journals without assuming a whole-execution correspondence.
The actual bounded server workflow now retains this mixed journal, with at most
twice its outer fuel in entries. Startup, network processing, and stopped
refreshes are recorded at their real call sites. Local journals and both
ServerHello flight observations are retained rather than discarded. The
connected traced entrypoint exports the same journal using the driver's stable
TCP-history reference. Its entropy projection is exactly the suffix in the
existing RNG log, and transport failure is equivalent to an incomplete write.
`BufferedWorkflow.current_handshake` now strengthens the actual recursive
workflow result: the same journal also indexes live/interrupted current
physical ownership. It composes local actions, both flights, completed reads,
startup, and stopped refreshes without first forgetting their sent indices.
The entropy bounds, selection and signature provenance share that same
execution. Complete prefixes resume live ownership before further I/O;
incomplete writes remain terminal. `BufferedTopHandshake.run_connected_traced`
retains the same steps and entropy suffix in `current_result`, jointly with
the actual top-level channel's exact sent history. Partial-write packaging
preserves the strict prefix; completed writes establish the journal's final
sent equality before restoring connected ownership. The legacy connected API
explicitly forgets this extra index, while the legacy workflow API converts
its result using a fresh snapshot. Snapshots
alone do not assert equality with an arbitrary later channel history. Relating the
complete endpoint's returned observations to a total public controller remains
necessary before applying the probabilistic security theorem.
The generic `Common.BufferedStream.drive_until_conclusive_traced` now records
one exact byte chunk per actual read callback, including zero-byte reads and
reads preceding fuel exhaustion. Its journal jointly indexes the returned
live/terminal ownership's received history; the journal length plus unused
read fuel equals the supplied fuel. Processing rejection now preserves the
input received history, just like the live processing cases. The original
scheduler delegates to this implementation and explicitly forgets the read
journal. Both concrete `Client.Driver.BufferedNetwork.drive_traced` and
`Server.Driver.BufferedNetwork.drive_traced` now retain this journal alongside
their actual `completed_drive` result and `received_indexed` ownership, including
rejection and exhaustion. Their compatibility wrappers share the actual
implementation and explicitly discard only the extra ghost indices and logs.
The client also reuses the scheduler's public `forget_read_journal` adapter for
its older opaque intermediate result. Both completed-drive records carry erased
actual starting receive histories and chunk lists. The traced contracts tie
these fields to the same journal and current receive owner; compatibility calls
retain the receipts and their exact read-fuel accounting. Existing mixed
handshake journals store these completed-drive records unchanged. The server
now chains these receipts through its actual handshake and acceptance, as
described below. Higher-level client handshake calls still forget that ownership
index.
Both concrete `BufferedNetwork.process_local_event_indexed` implementations now
preserve the caller's exact received history, physical pending buffer, and
committed input while retaining the exact sent prefix, including short writes
and protocol failures. Their existing traced APIs delegate to these indexed
implementations before explicitly forgetting the extra indices. The client's
`drain_pending_internal_indexed` likewise preserves all physical I/O indices
while processing already-buffered handshake messages. These local preservation
contracts support receipt chaining through both whole-handshake schedulers.
The actual server local-action scheduler and bounded recursive local drain now
use those indexed dispatchers. `BufferedLocal.current_execution_indexed` joins
the same local journal and entropy suffix with exact received history,
committed input, physical pending buffer, and the journal's sent projection.
Certificate-length and signature-snapshot queries preserve these indices too.
Successful prefixes retain them across recursion; rejection, unsupported or
not-ready actions, fuel exhaustion, and short writes retain them on return.
Legacy traced local APIs explicitly forget only the added input indices.
The enclosing server handshake now uses the indexed APIs.
`BufferedHandshake.start_server_once_indexed` also preserves every physical
I/O index through actual server startup; the existing startup API delegates
and forgets them. Startup wire-log preservation is factored into a small lemma,
and the indexed startup verifies with the proof limit reduced from 100 to 10.
The classical
`select_derive_send_server_hello_from_payload_once_indexed` flight now retains
the same physical input indices through selection, DH derivation, the actual
readiness query, and ServerHello transmission. `current_flight_indexed` joins
them with the exact requested/written output witness, including derivation
failure, send-not-ready, and partial-write returns. Its primitive
selection/derive/send helpers now require indexed ownership. The existing
complete-flight API delegates and explicitly forgets the added input indices.
The hybrid counterpart now retains the same indices through eligibility,
stored-share and readiness queries, encapsulation, selection, derivation, and
the actual write, including encapsulation failure. Its existing complete-flight
API likewise delegates and forgets only the added input indices. This is an
I/O-preservation result for the hybrid runtime branch, not an extension of the
X25519-only cryptographic bound. Both branches participate in the indexed
mixed handshake.
`Server.HandshakeTrace` now defines receive-history projection and receipt-start
continuity, with singleton and concatenation proofs. Its `Current.io_outputs`
predicate uses one journal witness for execution, chained read receipts, and
joint current receive/send ownership, including interrupted writes.
`io_resume` returns that exact prefix witness erased alongside its live receive
endpoint; `io_join` requires the suffix to start at that prefix's receive
projection, rather than choosing an unrelated existential prefix.
`BufferedWorkflow.run_indexed` now uses these helpers in the actual mixed
scheduler: startup, both ServerHello flights, local dispatch, and every network
drive share the same receive-chain witness. Runtime control and selection
queries preserve the physical input indices; network entries contain the
actual `drive_traced` receipts. The exact erased prefix survives each recursive
join. All existing statuses, entropy and signing source facts, journal bounds,
and terminal short-write behavior remain.
`BufferedTopHandshake.run_connected_indexed` retains both projections when
repackaging live or interrupted top-level ownership.
`BufferedAccept.run_indexed` starts the chain at the fresh transport's empty
receive history and preserves it through success, listen/accept failure,
exhaustion, protocol failure, and indexed normal/interrupted cleanup.
Their `current_result_indexed` predicates use the same journal for receipt
continuity, physical input/output history, functional execution, and entropy.
The existing traced entrypoints delegate and explicitly forget only the
additional receive relation. This is a whole-server I/O correspondence result,
not yet the total public-controller or endpoint cryptographic theorem.
The client now has the analogous `HandshakeTrace` receive projection and
receipt-start concatenation proofs, plus `Current.io_outputs` composition
helpers. Its erased `io_resume` witness also fixes the suffix's initial receive
history in `io_join`, jointly with the exact sent projection and entropy
endpoints. These client helpers verify, but the actual client Core scheduler
and connection cleanup do not yet use them.
Core's control snapshots, pending-handshake query, certificate/verification
readers, trust-store/configuration queries, and full certificate-validation
implementation now also have indexed entrypoints. They retain the exact
physical pending buffer, received and committed input, and sent history;
the original APIs delegate before forgetting those indices. The shared
connection-frame helpers preserve the same indices, and the strengthened
certificate-validation implementation verifies with its proof limit reduced
from 100 to 10.
`Core.process_ready_internal_local_action_once_indexed`,
`driver_handshake_step_indexed`, and
`top_driver_process_one_local_action_indexed` now retain these indices through
the actual local-action scheduler, including certificate validation and
CertificateVerify authentication. `ready_action_ownership_indexed` joins the
same response/output witness to exact current input and sent ownership.
No-op/external-payload choices preserve the indices; actual dispatch retains
them on success, protocol failure, and partial writes. Authentication queries
and zero-output authentication transitions no longer forget the input owner.
Legacy traced entrypoints delegate and explicitly forget only the added indices.
`Client.Driver.Interrupted.package_top_indexed` preserves the supplied receive
history when packaging a partially written connection. The actual failed-connect
cleanup body is now `Cleanup.close_failed_connect_from_indexed`: it retains
the caller's exact received history through channel detachment and buffer
release. The prior cleanup and sent-only packaging APIs delegate, explicitly
hiding the receive index only in their compatibility contracts.
The actual mixed client scheduler now uses these producers:
`Core.driver_handshake_indexed` returns `Current.io_outputs`, joining local
actions, internal draining, actual socket reads, and recursive calls using
the exact erased prefixes returned by `io_resume`. Its network wrapper retains
the read-start receipt and per-drive read-fuel accounting; the actual network
call still uses the current outer `fuel`. `Connect.run_indexed` starts the
receive chain at the newly attached channel's empty history. Its
`current_result_indexed` uses the same journal for functional/entropy execution,
read-start continuity, and current received/sent ownership through success and
every cleanup path, including partial writes, retained-input refusal, and
missing application keys. The existing success guards and legacy entrypoints
are preserved. These are endpoint I/O correspondence results, not yet a
probabilistic interpretation or cryptographic theorem for the complete endpoints.
`Common.BufferedStream` additionally ties every processing result to the exact
physical pending bytes supplied to that call. Its traced loop preserves that
input as the initial pending bytes followed by the same recorded read chunks,
including rejection and buffer-full outcomes; exhaustion asserts no fictitious
processing result. Both actual endpoint adapters expose `completed_drive_input`.
Their strengthened `completed_drive_correct` also ties this input to the
receipt's initial received history and the entry state's consumed wire log
when that entry state is not failed. Thus the mixed journals retain a
received-input correspondence, not merely functional behavior on an unrelated
result-carried byte string. This does not yet construct the total public
controller or its probability law.
The receipts also retain the actual supplied read fuel and prove that the
number of read calls plus remaining fuel equals it. `reads_authorized` records
that every read followed processing of an incomplete pending TLS record,
including empty reads and runs that exhaust their budget. This property uses
only the pending wire bytes in the TLS adapters and is included in the same
received-input witness carried by both mixed journals. No endpoint fuel
argument or process-before-read behavior is changed.
`ClientEntropy.connect_indexed` carries these same current I/O witnesses
alongside the actual startup entropy-source theorem into the cryptographic
bridge. The original `connect` harness delegates and explicitly forgets the
receive relation; neither harness assumes a whole-run probability law.
`BufferedAccept.run_traced` carries the server's output/entropy journal through
actual acceptance and cleanup. Its `current_result` owns the connected channel
on success, or
`BufferedTransport.closed_indexed` on failure, with the same exact sent
projection and actual entropy suffix. Its execution relation retains the
handshake status, entropy bound, selection source, and signing source; failures
before a handshake instead have an empty journal and no added entropy. Indexed
normal and interrupted close operations retain the current history reference,
credentials, channel box, buffers, and detached storage. Legacy acceptance
explicitly forgets the extra indices and packages the original channel API.
`Server.Driver.BufferedWorkflow.run_traced` carries one log through the actual
handshake loop, including its refreshed 128-byte material, signing, and network
processing. Its draw count is bounded by outer fuel. Every failed draw is
terminal: a failed 128-byte refresh corresponds exactly to
`HandshakeRandomFailed`, while a failed 32-byte signing draw entails
`HandshakeStepFailed`. Exhaustion, selection rejection, and HRR-sentinel
collision retain their distinct outcomes and successful entropy events.
The initializer and loop accept the same log. The loop also proves
`selection_source`: its final selection is unchanged or its random/private
material comes from an actual successful 128-byte event in this execution's
trace suffix. This invariant composes across refresh, local actions, network
processing, and every recursive return, including failures. Starting with no
selection rules out the unchanged case whenever a selection is present later.
`BufferedTopHandshake.run_connected_traced` carries the same bounded trace
and before/after selection and credential-indexed signature provenance through
the connected-driver wrapper and its vector/buffer ownership conversions.
The bridge verification target includes this wrapper implementation explicitly.
`ServerEntropy.source` extracts the selected classical private seed and
server random as the `[32,64)` and `[0,32)` slices of such an event.
`ServerEntropy.checkpoint` combines this producer fact with reachable
X25519 checkpoint correctness: the advertised share and stored shared secret
are computed from that recorded seed. This is not a claim that an adaptively
selected event remains uniformly distributed after conditioning on success.
`ServerEntropy.initial` discharges the no-entry-selection premise for the
state returned by the server initializer. These endpoint provenance results
do not establish a probabilistic observation refinement; that remains
unfinished.
Both server-flight implementations now prove that the stored selection is
unchanged or contains material sliced from the supplied 128-byte payload:
random `[0,32)`, classical private seeds `[32,64)`, or hybrid private material
`[64,128)`. The statement includes derivation and send-readiness failures.
Buffered local-event processing also preserves the exact stored server
selection, including its random and private-share material, not only the
supported-profile predicate. This exposes the existing preservation argument
needed to carry entropy provenance through subsequent local actions.
Buffered network driving now preserves that exact selection as well, through
the verified stream endpoint's result relation, including decoding failures,
received alerts, and exhaustion.

`RandomTrace.per_call` states the external conditional law for one RNG call
given its complete prior entropy history. Successful bytes are uniform and
fresh; the failure policy sees only prior call widths and success flags.
`run_refines` derives full trace expectation equivalence for any bounded
adaptive call controller from this per-call law, rather than assuming
whole-execution equivalence. The controller can inspect bytes, stop early,
or continue after failure; `run_normalized` retains all probability mass.
Fuel exhaustion returns the current trace, not a successful TLS outcome.
Connecting actual endpoint control flow and observations to this interpreter,
and identifying its source with the OS primitive under that external law,
remain separate obligations.

The acceptance proof is exposed by
`TLS13.Crypto.Spec.lemma_x25519_shared_accepts`. The underlying
`TLS13.Crypto.X25519.Order` checks a Pocklington certificate for the subgroup
order; `TLS13.Crypto.X25519.Nonzero` proves that clamped scalars are nonzero
modulo that order and their product cannot produce a zero Montgomery
coordinate. It uses the existing Edwards group/order and ladder
correspondence proofs, rather than assuming non-rejection.

`DH.completion` samples raw 32-byte seeds, not uniform field elements.
The Core DH interface is total, so its shared-secret function needs a
zero fallback for rejected inputs. `DH.honest_shared` proves this branch
unreachable for honest generated peers; this is **not** an arbitrary-peer,
rejection-preserving implementation. Clamping is not injective:
`public_collision_consistent` handles equal public shares without assuming
equal raw seeds, which matters when Core overwrites its exponent store.
`DHExecution` proves these facts about `TLS.Core.generate` and
`TLS.Core.combine`, interpreted by the existing stopped oracle semantics and
component handler. Its expectation equality includes the resulting Core state,
not just the public-share marginal. It is a Core-side execution building block,
not a probabilistic interpretation of the Pulse client or server.
`combine_initialized` constructs the DH store entry and log row from the
initialized Core state rather than assuming either is present;
`exchange_realized` composes generation and combination without lost mass.
`DerivationExecution` supplies the corresponding deterministic execution rules
for subsequent schedule operations, reusing the existing Core evaluator.
`NoPSKExecution` establishes these `expected` and freshness premises for all
nine schedule operations. Its initializer derives the required dummy-root,
honest-DH, and empty-derived-store facts from the completed DH exchange.
The public command sequence depends only on the two share handles and supplied
hello/server-Finished transcripts, not on the shared secret or computed keys.
The checked execution requires both transcripts to parse as SHA-256 without a
selected PSK and to identify the generated DH pair; it does not bypass the
structured model's frontend checks.
`Checkpoints` derives these compatibility conditions from stored hello
messages, checkpoint definitions, accepted hello parses, and the selected
mode/shares. It uses prefix stability of the actual wire parser, including
trailing encrypted-handshake messages. The state-machine receive predicate
provides parseback directly for ClientHello. For ServerHello,
`supported_server` derives parseback from the supported no-PSK/SHA-256 mode
and selected X25519 share, using the generated codec's round trip and the
actual parser's representability check. `compatible` therefore needs no
separate ServerHello parse-success premise. This does not strengthen the
weaker raw-message predicate; the no-PSK mode premise still comes from the
canonical ServerHello producer.
`ServerHello.constructed` connects that producer to the actual
`Server.Send.mk_server_hello_witness`, not merely a structurally similar
constructor. `sent_state` consumes the exact stored-state equation exposed
by the actual sender's postcondition. Propagating this producer provenance
through the whole endpoint execution is still separate.
`ClientHello.actual` similarly reconstructs `Model.client_hello_of_start`
from explicit public inputs and a supplied X25519 share. It preserves the
P-256 share and optional hybrid offer rather than replacing Atlas's actual
multi-share ClientHello with a single-share abstraction. The synthetic model
record contains no selected private key; a fixed public placeholder retains
only the hybrid-presence flag. `parseback` proves the actual parser accepts
every such constructed message, using its representability scan and generated
codec, without assuming that a peer has already accepted it. The client random
is also the actual legacy session ID. In the actual startup implementation,
the client random, selected X25519 seed, and P-256 seed come from three distinct
32-byte RNG calls; the optional hybrid seed comes from a subsequent call.
These source facts do not themselves establish independence: that still
depends on the explicit per-call law and its composition.
`Hellos.concrete` turns these two actual constructors into a total mathematical
callback using the existing finite realization machinery. Its only selected
exchange inputs are the two public share handles; it echoes the client's
actual session ID. `ServerHello.length` proves the exact `90 + |session_id|`
serialized size, giving a uniform 16762-byte bound for the complete hello
prefix. `Hellos.compatible` discharges the checked frontend's mode/share
conditions through any suffix within the parser's bound. These are callback
and serialization theorems, not yet a whole-endpoint controller or probability
correspondence.
`AdaptiveFrontend.driver` composes the hello callback with a bounded flight
callback and the total Finished realization. `compatible_output` proves the
checked transcript conditions for every 256-bit server-handshake output,
including ideal replacements, with a parser bound of `16798 + flight_limit`.
`compatible` then establishes `AdaptiveDHExecution.compatible` rather than
leaving that condition as an assumption for this frontend. The flight callback
and final observer are supplied at this interface. `PairedHandshakeSecurity`
composes their later construction and native correspondence, including signing,
networking, failures and dependent record observations. The supported public-input guards
also do not condition away exceptional RNG outcomes in a whole-run theorem.
`ServerFlight.concrete` supplies a bounded, failure-aware flight-content
builder: it hashes the supplied hello prefix and actual unsigned messages,
constructs the actual 130-byte signing input, invokes the specified signer,
and serializes the resulting CertificateVerify. It does not copy a signature
or transcript from a completed real execution. The builder keeps RNG/signing
failure and insufficient signature capacity as `None`; the successful suffix
has exact length `27 + |chain| + |signature|` and respects the actual
16610-byte certificate-chain capacity. `unsigned_state`, `signed_state`, and
`recorded` connect these bytes to the actual constructor equations and a nonce
in the actual signing journal. Composing this optional result with failure
observations and the network controller, and proving the joint sampling law,
is still required.
`ServerFlight.concrete_samples` also constructs a total family indexed by the
optional signing sample. Its `run` takes the actual single 32-byte sampling
branch (or returns failure without sampling when capacity is insufficient).
`run_refines` transports the external conditional per-call law through the
complete flight-content calculation, and `run_normalized` preserves total
mass, including failed outcomes. This is a one-call probability theorem, not
the joint law of the two endpoint executions.
`AdaptiveFlight` now consumes the optional flight directly. A failed signing
attempt returns its failure observer after the handshake outputs; it does not
invent a Finished message or request application outputs. The observer still
receives both handshake outputs, so dependent partial-flight observations can
be modeled. On success it constructs Finished with the current game's
server-handshake output and continues with the application phase.
`AdaptiveFlightExecution.schedule` proves the exact branch-specific result and
store, and `constructed` proves frontend compatibility in both cases.
The program has at most 16 queries and inherits the existing conditional
cryptographic bound. This is still an oracle-program theorem: the supplied
observers have not yet been connected to all actual network/failure paths.
`AdaptiveFlightExecution.run` now includes the two actual model DH-generation
steps and collision-safe combination. Its independent-seed distribution
retains both signing outcomes, and `security` transfers the bound to that
distribution. `pair_constructed` discharges compatibility for the concrete
hello/Finished frontend for every generated pair. This extends the earlier
independent-seed theorem to failed signing; it does not identify that
distribution with the actual endpoints' joint entropy and I/O law.
`WriteReplay.run` supplies the public write-control loop: the transport policy
sees only an action index, previously transmitted bytes, and the next packet.
It retains the returned-count prefix and stops immediately on a short write,
before considering later commands. Complete writes preserve protocol failure
separately. `server_journal` proves exact physical output, action count, and
transport/success classification from local command and transport-policy
obligations; it does not assume equality of complete runs. `protected_command`
and `packet_matches` discharge the packet obligation using actual legal send
responses and the installed traffic state. `empty_matches` handles the
zero-output signing/local operations.
`run_bounded` limits the command prefix by an explicit public fuel budget.
It distinguishes exhausted fuel from a completed command list and preserves
protocol/short-write failures even on the last allowed action. `fuel_bound`
proves the action bound and equality with unbounded replay when fuel suffices.
`couple_prefix` accepts a shorter actual journal when it exhausts the budget,
finishes the commands, or terminates on protocol/transport failure.
`server_bounded_journal` proves the exact physical output, action count, and
all four outcome classifications from those local obligations.
`ServerFlightReplay.concrete` builds the corresponding bounded command list:
EncryptedExtensions, Certificate, the zero-output signing result, and, only
on signing success, CertificateVerify and Finished. Record sequence numbers
advance across the four sends, not across signing. Finished and every protected
packet are recomputed from the supplied 256-bit traffic output, including
ideal replacements. The optional signing result is shared with `ServerFlight`
rather than silently replaced by success. Replay may stop before signing or
any later send and attempts at most five local actions. This is the public
server write phase, not the complete endpoint controller: deriving its command
obligations throughout the actual dispatcher, composing client processing and
causal reads, and proving the joint sampling law remain necessary.
`ServerFlightReplay.signing_step` now discharges the signing-command obligation
from an actual valid local journal entry and its recorded optional nonce.
It uses the endpoint's real 4096-byte signature buffer and proves the exact
success/failure flag, including RNG failure and a rejected nonce; both outcomes
produce zero network bytes. The successful P-256 signature-length theorem
discharges the public builder's length guard rather than assuming it passes.
It also identifies the CertificateVerify value actually installed on success.
The real dispatcher now retains canonical producer equations for empty
EncryptedExtensions and the configured single-entry Certificate in
`local_transition_draws`, so these equations survive in the existing local
journals. The generic unexpected-message wrapper preserves the failure status
already returned by its Auth implementation. `extensions_step` and
`certificate_step` use those producer equations and the actual event log to
identify their protected packets; `verify_step` uses the stored
CertificateVerify, and `finished_step` uses the actual legal Finished check
and installed handshake secret. Thus all five command kinds have adapters
from actual local receipts, not assumptions about their serialized outputs.
The remaining composition must connect these local receipts and the causal
transport policy across the complete endpoints.
The step adapters now preserve the configuration and handshake-key slots,
advance the write sequence only for record sends, and establish the exact
transcript append. Signing preserves the sequence and transcript on either
outcome. `signing_prefix` composes the two unsigned sends with the actual
signing receipt from a single entry state; `flight_packets` additionally
composes the three-action signing-failure case or the five-action signed
flight. Actual local journal validity now also retains the credential-aware
input-readiness gate from the empty-local dispatcher. `next_kind` uses that
gate to derive the unique action at each flight phase; `advance_phase` proves
progression after successful protocol actions, including the final
`HsServerFinishedSent` control state. The composed packet proof derives all
five action kinds from entry-phase metadata rather than assuming them.
It still takes the three-/five-entry trace shape as a premise; phase
uniqueness for a recorded action does not establish that
an action occurs, or account for every earlier fuel/readiness exit.
`flight_prefix_packets` removes the fixed trace-shape requirement for prefixes
of up to five recorded actions, including an empty prefix, early short writes,
and either signing outcome. It uses the actual linked journal and derives
each reached phase; its `prefix_inputs` premise identifies the nonce only if
signing is reached.
`prefix_journal` composes this with the public callback realization and
per-operation transport policy to prove exact fuel-bounded flight replay.
Its stopping premise requires budget exhaustion, completion of the command
list, or an actual failure. Arbitrary zero-step readiness/unsupported exits,
client processing, and the complete joint sampling law remain outside this
theorem.
The actual dispatchers now prove `flight_send_result`: each ready flight send
with its exact output capacity returns protocol success. This follows from
the checked send implementations, not an assumed response. Buffered network
calls retain the result; the automatic local helpers retain their actual
exact-sized allocation in `LocalTrace.sized`. Consequently `flight_sent`
derives send success from an actual valid journal entry, and the packet and
prefix proofs no longer assume successful send responses. This says nothing
about transport success: a short write still terminates the journal with its
actual physical prefix. Signing RNG and signer failure remain separate.
The five runtime readiness queries now expose exact gates for both returned
booleans, using complete server-role and record-sequence queries. Certificate
readiness retains its conservative maximum-chain transcript reservation;
CertificateVerify retains the actual sequence-number-equals-two check.
`Server.Schedule.flight_decision` preserves those gates through the actual
scheduler and the public Server wrapper. `ServerFlightReplay.scheduled`
identifies the selected phase action and proves readiness equivalent to that
phase's exact gate. `public_gate` reduces it to `public_ready`, a total function
of the phase, record sequence, transcript length, and signature length.
The phase invariant retains leaf-DER absence before Certificate and signing-input
absence before signing. No private seed or hidden key-schedule parent appears
in the public readiness function.
Actual local journals additionally retain the selected `flight_gate`, so
`recorded_gate` proves the exact positive gate for each reached flight action.
The local execution relation records exact fuel consumption on `LocalProcessed`;
on `LocalNotReady` it records a successful journal and either consumed fuel or
a negative final flight gate. The one-action API distinguishes actual
non-readiness from successful dispatch, and the recursive drain composes this
evidence. `prefix_phase` retains the final phase of a successful incomplete
flight, while `stopped` converts the whole-drain negative gate to the public
numeric readiness function.
`WriteReplay.run_checked` checks fuel and the public readiness gate before
attempting each remaining command. It preserves the priority of short-write
and protocol failures, including on the last allowed action. Its local
`server_checked_commands` receipts imply exact transmitted bytes, action count,
and terminal status through `server_checked_journal`; `couple_checked` constructs
those receipts from separate packet, transport-policy, positive-gate, and
stopping facts.
`ServerFlightReplay.concrete_readiness` tabulates the five public decisions
from bounded hello bytes, the configured chain, initial sequence, and separate
signing sample. It contains no private DH seed or hidden KDF parent.
`flight_prefix_readiness` derives every reached positive decision and the final
gate of a successful incomplete flight using exact transcript/counter continuity.
`checked_prefix_journal` then proves readiness-aware replay from the actual
local execution relation without a stopping-status premise. It no longer assumes
the public positive gates or negative readiness decision. The per-operation
transport-policy relation and the reached signing nonce remain explicit premises.
The local execution relation now retains the actual guard exits too:
`LocalStepFailed` means a failed recorded action or an empty configured
certificate chain; `LocalUnsupported` retains the exact unsupported scheduler
decision. The certificate-length wrapper preserves the existing copy API's
failure bound, ruling out copy failure for the scheduler's bounded chain.
Successful-prefix guard failures and unsupported actions are then ruled out
from the nonempty configured-chain and reached flight-phase invariants, rather
than excluded by a theorem premise.
`Finished` marks the modeled five-action flight boundary, not the return of the
complete drain or endpoint; the drain may continue to application-key
installation. Exact correspondence of the returned `drain_exhausted` flag and
complete endpoint/probability correspondence remain to be connected.
`ServerFlightSampling` now stages the public flight before sampling the signing
nonce. `prepare` runs only the two unsigned sends and checks remaining fuel and
readiness; a short write, earlier non-readiness, or exhausted budget returns
without an RNG call. `finish` resumes from the accumulated physical output and
action index, without replaying the unsigned writes. The total sample-indexed
callback family is constructed by finite tabulation. `prepared` proves that
staging preserves checked replay for every sample, including `None`.
`journal` relates both the staged physical output and the exact zero-or-one
entropy-event suffix to the actual local execution journal. The suffix records
the failed draw as an event too; it is empty only if signing was not reached.
`run_refines` transports the explicit conditional per-call sampling law through
this delayed call, and `run_normalized` retains probability mass one across all
fuel, readiness, signing, and transport outcomes. These are local conditional
sampling results, not an assertion that the OS RNG obeys that law or that the
whole endpoint observation distribution has been coupled.
`ServerFlightReplay.recorded_sample` constructs the optional nonce witness from
the actual ordered flight journal. A reached P-256 signing action has exactly
one 32-byte event at the actual 4096-byte capacity; later flight phases cannot
sign again. `ServerFlightSampling.recorded_journal` uses that witness to
construct a staged observation with the actual bytes, count, and entropy suffix,
without a supplied nonce or `prefix_inputs` premise. This is a pathwise receipt,
not a proof that the recovered sample has an independent distribution.
The actual `BufferedWorkflow` uses one local action per outer iteration.
Its mixed journal now retains the negative input readiness decision before
network processing and the ClientHello-received control state before refresh.
`ServerLocalPrefix.cut_correct` extracts a contiguous local prefix with exact
physical sent-history and entropy equality, unchanged received history, and a
linked remaining journal. `ServerFlightReplay.prefix_available` derives positive
readiness from the supported chain/hello bounds and initial record sequence zero.
Consequently, `ServerLocalPrefix.maximal` excludes a non-local next entry when a
successful incomplete flight stops before its slice budget.
`ServerLocalPrefix.execution` additionally uses the actual outer return receipt
to establish the local execution at any supplied slice budget at most five
and at most the remaining outer fuel. A successful shorter prefix cannot end
the outer execution in an unfinished flight state with fuel remaining.
An accumulated-prefix induction excludes a negative readiness exit before
the fifth action. Thus `observed_prefix` composes the extracted journal with
delayed signing replay at the supplied budget, without replacing it by the
observed prefix length or supplying a signing nonce.
`BufferedWorkflow.replay_status` reconstructs the actual returned handshake
status from the mixed journal, supplied outer fuel, and final control state.
It preserves fuel-zero priority, charges a LocalNotReady/network pair as one
iteration, and distinguishes a network driver's own exhaustion from exhausted
outer fuel. Refresh receipts distinguish random failure, selection refusal,
and sentinel collision. The actual loop proves this equation using
`HandshakeTrace.Current.journal`, whose step witness is shared with current
physical input/output ownership rather than hidden in a separate existential.
The indexed and traced top-handshake adapters and public accept/cleanup receipt
retain the equation. This is exact control-flow accounting, not yet a public
cryptographic controller or a probability law for its complete execution.
The scheduler's availability receipt also covers pending handshake and
application key installations. Actual negative local decisions and the outer
network gate retain their absence, preventing network processing while an
installation is available. The recorded action gate retains installation
priority too: server handshake write keys precede client handshake read keys,
which precede flight sends. `ServerKeyInstallation.recorded` recovers the
actual legal installation and its exact state update from a successful local
step, rather than accepting an externally supplied update equation. `frame`
proves that this operation changes neither transcript nor wire histories and
draws no randomness. The actual ready dispatcher now retains installation
success as well: its derive/install primitives return the installed, nonfailed
state, so the local response cannot be an unexpected-message failure.
`handshake_pair` derives both action kinds and the protected-flight entry state
from two recorded steps with pending handshake keys, including their success,
exact server write material and initial sequence zero. The read-side install
preserves that write state. `from_server_hello` derives the pending installation
state from the actual classical selection/derivation/canonical-send producer
chain. `uninstalled_at_client_hello` proves that the initial protected-flight
metadata and both handshake/application traffic slots are empty by induction over legal state
reachability; the actual sender retains this reachability from its owned driver
state. The mixed journal retains that chain for completed and partial
ServerHello writes. Hybrid sends instead retain their selected hybrid group,
so an X25519 receipt cannot use the hybrid alternative. Early derivation and
send-readiness failures remain in the journal without a successful-send claim.
The single-action receipt also retains unsupported-action rejection at its
entry state, not just at an unspecified final state. `ServerInstallationPrefix.next`
uses these receipts to recover the actual processed installation entry under
the supported nonempty-certificate profile. `extract` locates both installations
using the caller's outer fuel and exact return receipt: zero or one remaining
iteration produces exhaustion with no new wire bytes or draws; with at least
two iterations the extracted prefix establishes protected-flight entry and
preserves the exact suffix return equation at fuel minus two. This does not
condition the run on successful installations or silently discard fuel stops.
`ServerPostHello` composes this prefix with delayed protected-flight sampling.
Its public evaluator charges the two installation iterations before any flight
action, advances the public action index accordingly, and returns exhaustion
without sampling when at most two iterations remain. The actual mixed journal
gives exactly its transmitted prefix, local action count and entropy trace,
including failed signing and partial writes. The recovered signing witness now
also retains the local replay's terminal-status equation. Every stopped public
outcome matches the actual outer handshake return: transport failure, protocol
failure, or fuel exhaustion, with no remaining mixed entries. A public
`NotReady` outcome is impossible under the supported profile; a `Finished`
outcome completes only this prefix and leaves the later handshake to continue.
Completion takes exactly seven local actions and retains the actual
`HsServerFinishedSent` state, unchanged handshake keys/configuration and stored
ServerHello (hence the negotiated AEAD), write
sequence four, and the transcript containing Finished computed with this
execution's handshake traffic key. The successful signing witness comes from
the same actual journal, not a caller-supplied flight. This receipt identifies
the application-key derivation transcript without assuming that the later
application installation or client Finished processing has occurred.
It also preserves the derived master secret and proves that application
installation is pending. The completed prefix retains the actual remaining
mixed journal and its outer return equation at fuel minus seven.
`ServerInstallationPrefix.application` consumes that continuation: with no
fuel it returns the actual exhaustion; otherwise it recovers the priority-selected,
successful server application-write installation. This silent step preserves
the transcript, physical histories, and handshake read state, installs exactly
the scheduled application material with write sequence zero, and leaves no
local action available before receiving client Finished. Its remaining-journal
equation accounts for the additional iteration. The application material is
related to the current state-machine key schedule, not an independently
assumed installation result.
`run_application` and `actual_application` compose all eight iterations into
one public controller and actual-journal correspondence. Seven available
iterations finish the protected flight but exhaust before application
installation; eight complete this extended prefix. The installed key is
derived from the preserved actual master secret and this execution's Finished
transcript, not supplied as another correspondence premise. The extra
installation changes only the public action count, not wire bytes or entropy.
The extended controller preserves the exact stopped outer returns and
remaining fuel, and its conditional sampling law remains normalized and
refines the ideal source without conditioning on success.
The client-handshake read key and sequence-zero read record are now derived
from the actual handshake secret and ServerHello transcript, then preserved
through every protected send, signing, and application-write installation.
`ServerAwaitFinished.extract` uses this receive-boundary state to recover
the next actual empty `LocalNotReady` probe and network operation, rather than
assuming that a receive occurred. Zero outer fuel exhausts without either
entry. Otherwise the pair consumes one outer iteration and retains the actual
read-start history, authorized chunks, processed input, and remaining read
receipt. Yield continues with fuel minus one; rejection and read exhaustion
retain their terminal outer statuses and empty suffixes. `application_reads`
preserves the physical read index across the preceding entirely local prefix.
`ReadReplay.run` models the bounded inner read loop. Its concrete header
classifier agrees with `record_prefix_incomplete`, and the actual buffered
decoder now proves both directions: it requests more input exactly when that
public predicate holds. The server processing adapters preserve this fact,
including malformed-header and decryption failures. The generic traced reader
also retains positive remaining read fuel for every conclusive result.
`ServerAwaitFinished.replay` uses these actual receipts to establish exact
public replay of received bytes, pending input, individual chunks and remaining
fuel under a per-read transport policy. Empty reads remain in the journal;
exhaustion can occur with a newly completed record still unprocessed. Public
`InputReady` means ready to classify/process, not authenticated or accepted:
protocol rejection remains a separate terminal outer result. This deterministic
per-operation correspondence does not supply a joint causal transport law.
`ServerAwaitFinished.accepted` recovers the decoded message, its exact consumed
wire prefix, legal state transition and protected-record decoding evidence from
a successful actual receive. When that message is client Finished,
`FinishedTransition.received_client` proves its Finished check and atomic
transition to application mode: client application read keys are derived from
the transcript through server Finished, installed at sequence zero, and only
then is client Finished appended. Server application write keys are preserved.
No separate client-application installation or Finished-verification iteration
is charged for this existing atomic receive transition.
The actual outer workflow's replay receipt also retains its terminal entry
guard. `ServerAwaitFinished.terminal` therefore rules out any journal suffix
after application mode or failure: remaining fuel zero reports exhaustion;
positive remaining fuel reports success or protocol failure respectively.
The successful receive witness directly carries the atomic Finished result.
`ServerAwaitFinished.accepted_read` classifies every successful actual receive
at this boundary: client Finished, compatibility ChangeCipherSpec (unchanged
TLS model), or an alert (failed model). Other messages are ruled out by the
actual legal transition. Finished and alert cases have no remaining workflow
actions, with the exact fuel-dependent outer return; ChangeCipherSpec preserves
the waiting state. The consumed-prefix and protected-decoding evidence is kept.
`ServerAwaitFinished.completed` extends this through any bounded sequence of
compatibility CCS records. `ServerPostHello.completed` composes it with the
actual eight-action prefix: a successful outer return yields a checked client
Finished and both exact sequence-zero application record states, derived from
the preserved master and the execution's transcript through server Finished.
The entire continuation's entropy is exactly the prefix's signing entropy.
Success requires at least ten outer iterations (eight local actions, one
Finished receive, and positive remaining fuel to observe application mode).
This is a conditional functional theorem, not a completed cryptographic bound.
`RecordRead` supplies a total, bounded public protected-record decoder parameterized
only by wire bytes and a 256-bit traffic key, with proved realization of record
opening and the implementation's supported inner-plaintext filter. The actual
inner decoder and protected-record peek retain both successful and rejected
results against that model. In particular, the filter rejects the `Invalid`
content type rather than treating a zero final byte as an accepted plaintext.
`RecordRead.rejected_prefix` lifts a rejected protected-record prefix to the
whole buffered input, including any trailing bytes. The actual buffered parser,
server dispatcher, and completed read retain this sufficient rejection condition.
`ServerAwaitFinished.rejected` proves that a non-exhausted read with such input
returns `DecodeError`, consumes no logical input, emits no bytes, and makes the
exact local-failure transition. The receipt still retains the physical read
chunks; read exhaustion takes precedence over processing newly complete input.
This covers failed opening and unsupported inner plaintext, not every malformed
message or dispatcher failure.
The buffered decoder now also retains its exact `buffered_message` result:
either the first record's consumed length and parsed message, or `None`.
This model includes malformed headers, failed opening, unsupported inner content
types, message-parse failure, protected/cleartext consistency, and the restriction
of legacy-0301 records to ClientHello. An incomplete input also has result `None`;
the separate exact readiness classifier distinguishes it from conclusive failure.
`RecordRead.message_concrete` realizes this model as a total bounded function of
buffered bytes and the supplied traffic key. The actual Pulse parser proves the
same result without changing its runtime branches.
The actual server dispatcher now carries an exact `decoded_input_result`
receipt through the public server and completed buffered read.
At `HsServerFinishedSent`, its status and consumed length equal
`awaiting_finished_result`: accepted Finished and CCS consume the record,
rejected Finished and unsupported messages consume zero, non-close alerts
consume the record and fail the connection, and close-notify is rejected.
The receipt also retains raw-delta legality for every decoded message, even
when dispatch rejects it, and the exact received-message transition on
`StepOk` or `ConnectionFailed`. `ServerAwaitFinished.conclusive` transports this
receipt to the accumulated pending input and physical read chunks.
The predicate is opaque to SMT outside explicit consumers, so key-dependent
decoding does not overwhelm unrelated transport and fuel arithmetic.
`ServerInput.dispatch` is the corresponding total public dispatcher. It
recomputes decoding and Finished verification from the supplied traffic key,
wire input and transcript; its other inputs are sequence and three structural
presence flags, not internal parent-secret values. `correspondence` proves its
exact status and consumed length from the actual decoder receipt. In particular,
the implementation supplies raw-delta legality; it is not an extra assumed
property of the public Finished checker.
`ServerInput.run` combines this dispatcher with the causal bounded read
controller. `actual` proves equality to one actual buffered read, including
physical received history, accumulated pending input, individual chunks,
remaining read fuel, and the optional response. Read exhaustion suppresses
dispatch even if the last chunk completed a record. The actual read receipt
retains the receive-storage bound (65535 bytes) in its processed-input witness.
Consequently `buffered` and `actual` only require a decoder covering that fixed
capacity, not an unexplained bound on each execution's accumulated input; an
exhausted read never needs a decoder invocation. The theorem still explicitly
requires the installed handshake-reader relation, a bounded transcript, and the
per-read public transport policy.
`ServerReceive.run` composes those operations through the entire bounded
awaiting-Finished loop, including arbitrarily many compatibility CCS records
within the outer fuel budget. `actual` proves the exact outer status, physical
received history, and per-operation chunks, response/consumption and remaining
read fuel, with two journal actions per receive and no entropy draws.
Invalid messages and failed Finished checks remain failures; an accepted
Finished on the last outer iteration still reports exhaustion, exactly as the
actual entry guard does. The causal policy is stated only for actual individual
reads and receives no parent secrets. This theorem starts at the installed
awaiting-Finished boundary; composing it with the preceding public flight and
deriving a joint endpoint probability law are distinct obligations.
The preceding flight and installation receipts now preserve the logical
received history and the client-Finished flag. `actual_application` also retains
the same signing sample, successful signature, and exact completed-flight
transcript witness. These facts are derived from actual local transitions:
sent-message raw-delta legality proves input preservation separately from the
model-only handshake continuity lemma. They allow the composition to
recover receive metadata and pending-input coherence from the original entry
state rather than assuming facts about a hidden intermediate state.
`ServerPostHelloReceive.actual` now performs that composition, starting before
the two handshake installations and ending at the actual outer return. It
proves exact physical sent and received histories, all grouped read
observations, the outer success/failure/exhaustion status, and the entire
entropy suffix. The receive loop emits no additional output. Its initial
metadata comes from the original client-Finished flag and the proved key
installations; its transcript comes from the same signing sample as the
protected flight and Finished recomputed under the supplied server key. A
fixed 33507-byte transcript bound suffices, rather than a bound on a hidden
intermediate state. The public controller receives traffic keys, not internal
schedule parents. It preserves early transport/signing/fuel stops and the
actual last-iteration Finished exhaustion.
Its `run` samples only after the unsigned sends and signing readiness succeed.
`unsampled` proves that earlier stops are independent of any hypothetical
signing sample. Under the explicit conditional per-call RNG law, `run_refines`
and `run_normalized` prove refinement and total probability mass, including
failure outcomes. This remains a post-ServerHello controller theorem, not a
joint law for actual DH selection, auxiliary entropy and transport, nor a
complete client/server security transfer.
The client direct and coalesced network handlers now also retain
`NeedMoreInput` iff the wire prefix is incomplete. The actual buffered adapter
preserves this equivalence and positive remaining fuel on conclusive returns.
`ClientRead.actual` uses those receipts to prove exact replay by the same
public bounded reader, including empty chunks and exhaustion before processing
newly complete input. Its `pending` result is the accumulated input before
processing, not the driver's buffer after consumption. The theorem requires
the explicit per-operation read budget and causal read policy; it does not
assume an exact decoded message or a successful handshake. The client outer
loop passes its remaining outer fuel to each buffered read (unlike the
server's fixed local-read budget). `Client.HandshakeTrace.Workflow.replay_status`
now records that decreasing budget and the exact outer return. The actual
indexed Pulse loop produces this receipt over its current-owned, named
journal. Each successful local action is followed by the actual internal
`Drained` action; an empty local probe followed by a network operation also
costs one outer iteration. Zero outer fuel takes precedence over application
readiness, and application readiness requires an empty protected-handshake
buffer, with the actual buffer query proved in both directions. Failed and
partial writes, conclusive read failures and inner exhaustion remain distinct
from successful continuation. Named journal recording, resumption and joining
retain the same exact list throughout composition.
This is a scheduler receipt, not yet public replay of client local or
coalesced protected-handshake processing. The indexed and traced Connect
wrappers retain it through cleanup as `Connect.completion`: a failed TCP
connection has an empty journal and unchanged state/entropy; otherwise the
receipt gives the exact inner scheduler result. Non-successful inner results
are preserved. An inner success becomes public success iff all physical
input has been consumed and both application record directions match the
stored traffic material; otherwise Connect closes and reports failure.
The pending-length equation is derived from actual buffered ownership, not
assumed. The actual application-key query now characterizes both its positive
and negative results. Its underlying record comparison also accounts for
canonical 32-byte storage: matching only the logical AES-128 key prefix does
not suffice when the padding differs. These are execution receipts, not a
probability law for TCP connection establishment or a public client controller.
Unindexed Core compatibility wrappers may deliberately forget the receipt.
The pending-handshake primitive also retains `Client.pending_input_result`.
It reports `None` exactly when no unprocessed plaintext remains. Otherwise,
`NeedMoreInput` is equivalent to rejection by `Client.pending_prefix`, which
models both semantic handshake parsing and the actual 16640-byte suffix cap.
This is not an incompleteness theorem: malformed or unsupported handshake
prefixes can also take that existing return path. Successful prefix parsing
leaves only `StepOk` or `IllegalTransition`. `StepOk` is now equivalent to
`Client.pending_dispatch_ready`: the actual internal dispatcher accepts only
Certificate, CertificateVerify and Finished, subject to its exact role, stage,
storage-presence, transcript-room and read-sequence gates. Finished reception
also checks the MAC; rejection is retained, not inferred from a one-sided
success contract. Successful dispatch retains the exact `Client.pending_step`,
including the parsed message, consumed length, original plaintext buffer and
offset, and its actual state transition. Other parsed handshake kinds remain
rejected.
`Client.DrainReplay` proves that every accepted internal message moves control
outside the three dispatch entry stages: Certificate and CertificateVerify
require local validation, while Finished atomically reaches
`HsServerFinishedVerified`. Hence the actual drain makes one terminating probe,
or one successful step followed by a terminating probe. Its existing 16384-call
budget cannot be exhausted; this follows from the verified stage transitions,
not an assumed message-size bound. The completion receipt retains the exact
terminal `None`, `NeedMoreInput` or `IllegalTransition` result and distinguishes
empty pending input from parser/cap or dispatch rejection. The indexed buffered
adapter and actual `HandshakeTrace.Drained` journal entries retain this receipt.
The in-record network-drain wrapper also retains `DrainReplay.network` for
conclusive reads, tying the exact drain to the same intermediate coalesced-head
transition. An incomplete outer record still returns without draining, and
read-fuel exhaustion still suppresses processing altogether.
The private protected-head dispatcher now retains its exact parsed message,
readiness and successful transition. Its supported heads are EncryptedExtensions,
Certificate and CertificateVerify, with an empty pending buffer; Finished is
not a supported head. The private buffering fallback likewise retains exact
acceptance or rejection and the precise buffering step. It checks role, stage,
read-sequence room, nonempty plaintext and combined-buffer capacity. With no
pending suffix it additionally requires rejection by the generated handshake
validator, not merely failure of the semantic message parser. A decoded complete
message takes the direct-record path before these helpers; a rejected head can
also fall through buffering rejection to direct processing.
`Parser.DecoderWF.buffered_plaintext` distinguishes successful fragment decoding
from whole-message parsing: valid coalesced plaintext remains available even
when it is not one complete semantic message. The actual buffer decoder returns
success exactly when this model returns a fragment, retaining its exact consumed
prefix, protected flag, content type and bytes. Outer framing, header restrictions,
record opening and disallowed cleartext-message classification still reject.
`Client.coalesced_execution` retains the public routing order: complete messages
go directly to record processing; an unparsed protected handshake fragment first
tries its parsed head, then buffering, then the direct fallback. Selected heads
and buffering retain their precise steps, state transitions and consumed counts.
`DrainReplay.network` carries this receipt for the same intermediate state as the
subsequent drain, through the buffered adapter and actual Network journal entries.
The direct branch additionally retains `Client.direct_execution`: incomplete
outer input stutters, rejected decoding fails exactly, and successful fragment
decoding reaches the actual parsed-message dispatcher. Semantic parse rejection
is a decode failure. EncryptedExtensions, Certificate, CertificateVerify and
server Finished retain exact readiness, success/failure status and state.
`Handle.Handshake.protected_receive_ready` is shared with the head and drain
selectors, without erasing their different supported-message restrictions.
Finished reception includes its MAC check and atomic application-read-key
installation. Direct decode and transition errors report zero consumed bytes,
even when outer framing succeeded; other results retain the decoded prefix
length. Exact pre-ServerHello handling, other message kinds and composition of
the full client receive controller remain separate work.
`ClientFinished.received_step` extracts complete server Finished reception from
an actual conclusive Network journal entry. Acceptance is equivalent to the
real readiness/MAC gate; rejection retains the failed state. The following
internal drain stutters in both cases. Successful reception leaves write keys
unchanged, installs application read keys at sequence zero, and establishes the
application-material preparation entry condition when client application
material was absent. This theorem concerns a processed complete record, not
read-fuel exhaustion or fragmented Finished delivery.
`ClientFinished.pending_finished` covers a Finished reconstructed in the
pending plaintext buffer. Acceptance takes one successful dispatch and one
terminating probe, retaining the exact protected-handshake state and atomic
application read-key installation. Rejection instead takes one
IllegalTransition probe and preserves the state. Unlike direct-record
rejection, it does not mark the connection failed; the receive controller must
preserve that distinction. The theorem does not assume trailing pending bytes
have disappeared.
`ClientFinished.application_workflow` composes application-material preparation
with the final client Finished send. Its `completion_entry` requires no prior
client Finished, client handshake material and installed write key/IV, write
sequence room, an empty protected buffer, and transcript room for the final
36 bytes. `prepared_entry` derives the actual send guard after application
material preparation. Local output buffers must hold the 58-byte record.
Fuel zero performs nothing; fuel one only prepares
material. A complete write with fuel two still reports Exhausted, while fuel
three or more reports Ok. A partial write reports StepFailed after activating
write keys, with no trailing drain. The suffix uses no entropy. Deriving these
state-entry conditions from the start of the full public handshake remains
separate work. `received_step_entry` derives them after accepted direct Finished
reception from the preserved write-side fields, an initially empty pending
buffer, and 72 bytes of transcript room for both Finished messages.
`pending_completion_entry` covers accepted reassembled Finished when its
consumption reaches the pending buffer's end; it does not discard trailing
bytes or assume that rejected reception enables completion.
`installed_frame` derives the write-side completion fields from the completed
handshake-key installation prefix, provided no client Finished was already
stored. `direct_network_frame` preserves them through complete protected
EE/Certificate/CV/Finished dispatch and the following pending drain, including
rejection. `authentication_frame` retains these fields, all key material,
transcript, pending buffers and entropy across actual certificate-validation
and signature-verification Local entries. It also covers rejected or
unprocessed actions; it does not assert that the authentication callbacks
succeed. `network_frame` additionally covers incomplete or rejected decoding,
protected-prefix dispatch, reassembly buffering and direct fallback, followed
by the actual pending drain. Its explicit `protected_input` profile restricts
successfully decoded inputs to protected handshake plaintext that is either
unparsed or one of EE/Certificate/CV/Finished; it does not claim coverage of
arbitrary accepted message classes. Combining these facts across the full
client receive controller and deriving transcript bounds remains separate.
`receiving_frame` now lifts the preservation facts inductively over actual
`HandshakeTrace.follows` journals. Its explicit `receiving` profile permits
authentication Local entries, unprocessed local actions, pending drains and
the scoped Network entries, including rejection and read-fuel exhaustion.
It preserves the completion fields, client-application material slot and
entropy history without requiring success. Establishing this profile for the
entire receive phase remains a separate scheduling obligation.
`ActionTrace.functional` now also retains the actual producer's converse
selection fact: a processed Local action was selected ready. Together with
the exact selector, `receiving_local` classifies Local entries at the six
post-ServerHello receive stages as authentication or unprocessed actions,
provided the handshake secret and both handshake traffic materials are present.
It does not replace the authentication adapter's possible rejection with
success.
The receive-frame lemmas also retain exact configuration, handshake/master
secrets, both handshake traffic materials and write-record state, rather than
only their presence. `receiving_schedule_frame` uses these equalities to
derive the Local-action part of the receive profile throughout a journal from
initial installed materials. Its remaining schedule premise is the explicit
receive-control family and protected Network-input scope, not assumed Local
success or a whole-execution equivalence.
`receiving_prefix` removes the per-entry control-family premise: starting in
the receive region, the actual scoped steps can only remain there, reach
server-Finished-verified, or fail. It extracts the maximal receive prefix of
the same journal and retains both ordered segments, exact key/write-state
preservation and unchanged entropy through the prefix. A nonempty remainder
starts at Finished-verified or failure; an exhausted journal need not have
reached either. The protected Network-input scope is still explicit, and
`receiving_finished_fuel` retains exact workflow fuel when that same boundary
is Finished-verified: the prefix has two entries per consumed outer round,
consumes no more than the supplied fuel, and the remaining journal replays
with the remaining fuel and original terminal status. It does not reinterpret
an exhausted or rejected pre-Finished prefix as a completed reception.
`receiving_application_workflow` composes that exact split with
`application_workflow` on the same remaining journal and fuel. Its
`application_receipt` retains material-preparation exhaustion, activation,
partial writes and successful completion without new entropy.
`finished_material` is preserved by the actual receive prefix, deriving the
master-secret and server-application-material presence at a Finished boundary.
`prefix_completion_entry` combines this with the initial client role,
application-slot absence and preserved write-side fields. The composed
theorem now needs only pending-buffer emptiness and room for the final
36 transcript bytes at that boundary, rather than assuming its key/material
entry conditions. Those two conditions and the protected input scope remain
explicit obligations; this is not yet a theorem for every public handshake
execution.
`ClientFlight.whole_input` narrows this scope to complete semantic handshake
messages whenever decoding succeeds; decoder failure or incompleteness remains
allowed. It does not require each TCP read to contain a complete record.
`empty_drain`, `network_empty` and `prefix_empty` prove that these actual
receive/authentication entries preserve an initially empty pending buffer,
including rejection and exhaustion. `ClientFlight.application_workflow`
therefore derives the Finished-boundary buffer condition instead of assuming
it, and retains the same exact fuel and completion receipt. The narrower
input profile still needs to be connected to the honest server's separate
protected records and actual causal reads.
`ClientFlight.server_flight` further fixes the bounded hello transcript, empty
EE extensions, bounded certificate chain, P-256 CertificateVerify signature
and server Finished value. Its `transcript` invariant records the exact
serialized transcript at each receive/authentication stage. The actual
authentication receipt now also retains the precise successful control
transition and failed-state alternative; it does not assume either callback
accepts. `prefix_transcript` lifts the invariant through the same actual
receive prefix. At server-Finished-verified, `finished_room` derives the
33507-byte transcript bound and room for the final client Finished.
`receive_workflow` derives the prefix receipt itself and composes completion
conditionally on reaching that boundary, without assuming boundary buffer
emptiness, transcript room or successful reception. Rejection and exhaustion
before Finished remain outcomes. Its initial receive-state facts and
`flight_networks` input profile still require connection to actual peer
production and causal transport; this is not yet a complete endpoint crypto
theorem.
`ClientFlightWire` proves the next wire-level step: the bounded flight
messages serialize and parse back exactly, and matched-key protected packets
decode to those plaintexts. `decoded_prefix` covers every byte prefix of a
packet followed by arbitrary trailing records: a short prefix is incomplete,
while a complete first record decodes independently of the trailing bytes.
`flight_input` derives the semantic client input profile from this
record-aligned byte-prefix condition. It therefore permits split and coalesced
TCP reads. Matching read-key/sequence state and alignment with the peer's
actual emitted record stream still need to be established across the causal
read/write journals, rather than assumed as whole-execution equivalence.
`ClientFlightTransport.network_from_stream` now derives the input profile of
an actual Network entry from its recorded cumulative TCP reads and a
record-aligned stream prefix. It cancels the already-consumed wire history,
using the shared `ReadReplay.received_append` lemma, rather than assuming
the buffered decoder input equals a supplied packet.
`WriteReplay.written_prefix` proves that every checked write outcome produces
a prefix of its command byte stream, including partial writes, protocol
failure, unavailable actions and fuel exhaustion.
`network_from_server` composes this with the actual server write journal and
the causal received-prefix relation. Its remaining alignment premises are the
client's read-key/sequence state and the next record's position in the full
command stream; these still need an inductive connection across the paired
endpoint workflows.
`ClientFlightStream.installed_read` establishes the initial client read-key
and sequence alignment from the completed actual handshake installation.
`step_read` and `prefix_read` preserve the stage-indexed alignment through
complete-record reception, actual authentication and empty-buffer drains:
the handshake read sequence is 0, 1, 2 or 3 at the corresponding receive
stage. The invariant deliberately stops constraining handshake read keys
after Finished switches to application keys, or after failure. Authentication
receipts retain the exact read-record state and consumed-wire history.
Consumed-record position still needs to be connected inductively to the
causal peer stream, before removing the per-entry stream alignment premise.
That connection is now available in `ClientFlightStream.stream_prefix`:
`wire_alignment` tracks the exact consumed prefix of the four protected
records, and `network_aligned` derives both the next decoded message and the
updated record position from cumulative TCP reads. `step_state` preserves
this together with read-key/sequence alignment, exact transcript and empty
pending buffer through actual reception, authentication and drains.
`ClientFlightStream.receive_workflow` consequently requires only the initial
installed-state facts and cumulative reads that are prefixes of the fixed
flight stream, not per-entry semantic messages or record/key alignment.
It derives the same prefix and bounded completion receipt, retaining
rejection and exhaustion. Connecting the fixed flight stream to the paired
server's actual production and the joint probabilistic transport law remains.
The Finished fuel/completion lemmas now use the receive profile already
retained in the prefix receipt; they no longer require a redundant input
profile over the remaining journal.
`ClientFlightPeer.receive_from_server` now connects this fixed stream to
the actual checked server flight write journal. `commands_prefix` covers
both signing outcomes: failed signing emits only the EE/Certificate prefix;
successful signing fixes the signature and Finished bytes of the full
flight. No signing-success premise is imposed.
Recorded client read starts and cumulative chunks lift a received-prefix
relation with the peer's actual sent bytes to all receive entries. This
derives the complete client receive/completion receipt without a separate
semantic input or stream-alignment premise. Initial installed-state facts,
the actual server command receipt and the physical peer-prefix law remain
the boundary; their connection to public pre-ServerHello execution and a
joint probabilistic law is supplied by the later paired-handshake composition.
`ClientPostHello.actual` composes actual handshake-key installation with this
peer-driven receive/completion theorem on the same mixed journal and entropy
history. Its installation prefix is proved to contain no Network entries, so
the recorded cumulative read history transfers unchanged to the receive suffix.
The receipt retains zero/one-fuel exhaustion and partial installation; with at
least two iterations, it derives the receive entry state and subtracts exactly
two iterations. The actual output-capacity receipt supplies the Finished buffer
bound. It does not assume successful signing, reception, authentication or
transport. This removes the separate installed-client-state premise, while
retaining the post-ServerHello entry, actual peer command receipt and physical
read-prefix boundary.
`PeerPostHello.actual` now removes the separate server command receipt: it
composes the actual server installation, protected flight and application-key
preparation controller with `ClientPostHello.from_stream`. The server's
recorded signing sample determines the signature and Finished bytes; failed
signing constrains only the emitted EE/Certificate prefix, not an invented
successful tail. The physical peer-prefix premise refers to the **whole**
server handshake journal. `ServerAwaitFinished.silent` proves that its remaining
receive loop emits no bytes and consumes no entropy, including CCS stutters,
rejection and exhaustion, not just successful Finished reception. Thus the
paired receipt retains the exact full server sent bytes and entropy journal
and the exact client installation/receive/completion split. Shared entry
transcript and handshake traffic, reachable post-ServerHello entry states,
transport policy and physical read causality are still premises; deriving them
from the pre-ServerHello execution and a joint probabilistic law remains.
`ClientDerivationPrefix` moves the client entry one action earlier. The actual
local handler now retains its precise shared-secret derivation response:
success records the derived state and legal event; failure records the
unexpected-message failed state; both emit no bytes and preserve entropy.
`extract` identifies this selected action and its state-preserving drain in the
same bounded workflow, including zero-fuel exhaustion and derivation failure.
`installations` composes successful derivation with the actual two-installation
prefix using the remaining fuel. The resulting entry has the exact no-PSK
early, handshake and master secrets and preserves the transcript, pending
buffer, record layer and wire history. For an X25519 ServerHello, `x25519`
identifies any successful result with the selected private-key/peer-share
primitive call. The actual lower-level derivation helper additionally proves
success whenever the client is structurally ready for X25519 and the selected
primitive returns a shared secret. This uses the stored-start presence
equivalence and the existing exact X25519 call contract, not an assumed
successful local response. `ClientDerivationPrefix.honest` combines it with
honest-peer X25519 acceptance to rule out derivation failure and identify the
exact shared secret on the actual journal. No runtime branch is changed;
unsupported, missing-input and rejecting-input behavior outside this profile
remains in the general receipt. This is a scoped completeness result, not a
joint probabilistic execution law.
`ClientDerivationPrefix.from_stream` composes that successful actual derivation
with installation, reception and client Finished completion on the remaining
same journal. The source stream uses the traffic secret computed from the
primitive's shared value and the hello transcript; no independently matched
client traffic key is assumed. The derivation/drain prefix preserves cumulative
reads and entropy, consumes exactly one iteration, and retains zero-fuel and
partial-installation exhaustion.
`PeerPostHello.matched_entries` derives shared, handshake and master-secret
agreement, the common AEAD algorithm and matching server-write/client-read
traffic from reachable selected-X25519 snapshots with common hellos and
transcript. `PeerPostHello.matched` uses these derived keys in the full paired
controller theorem rather than requiring a separate matched-key premise.
These snapshots and the common entry transcript still need to be obtained from
the public pre-ServerHello controllers; the joint probability transfer is not
established by these deterministic compositions.
The actual `can_receive_server_hello` gate now characterizes both acceptance
and rejection. Its existing implementation requires the offered cipher list
to begin with ChaCha20-Poly1305 followed by AES-128-GCM, and reserves room for
the maximum ServerHello size, not merely the received fragment. These
restrictions are exposed rather than replaced by the more permissive abstract
legal-event predicate. The handshake dispatcher retains the exact accepted
ServerHello state or unexpected-message failure, with zero output in either
case; the existing protected-message receipts are preserved.
`ClientServerHello` carries this contract through actual buffered Network
entries and their internal drain. It retains decoder failure, incomplete input
and read exhaustion, and proves that a successfully received ServerHello
preserves the key slots and record layer while appending the exact handshake
transcript. Empty protected buffers remain empty, so the drain cannot obscure
the accepted state. The accepted state supplies the control and absent-material
conditions for `ClientDerivationPrefix`.
`ClientServerHelloWire` derives the decoded-input profile from every prefix
of a bounded, parseable cleartext ServerHello record followed by arbitrary
bytes. Short prefixes remain incomplete; complete records decode independently
of any coalesced tail. `network_from_peer` uses the actual cumulative read
journal and a physical received-prefix relation, cancelling already-consumed
wire history rather than assuming the decoder's input. This reuses the same
read-prefix argument as protected-flight reception. The peer's full emitted
stream still needs to be derived from the public pre-ServerHello controller;
these lemmas do not yet identify that whole workflow or a joint probability
law.
`ClientServerHelloPrefix.extract` identifies the actual first workflow round
after ClientHello: the local selector is unavailable and state-preserving,
then the buffered Network action either exhausts its read budget, accepts the
exact ServerHello record, or rejects its readiness gate. A complete valid
record cannot produce a decoder failure in this causal stream profile.
Reception consumes one outer iteration, preserves entropy, and exposes the
same-journal suffix with fuel reduced by one. Zero outer fuel and read
exhaustion leave the TLS state unchanged; gate rejection retains the precise
unexpected-message failed state. `installations` composes accepted reception
with shared-secret derivation and the two handshake-key installations, without
assuming derivation or transport success.
`ClientServerHelloPrefix.from_stream` further composes honest-X25519 derivation
through reception of the protected flight and client Finished completion.
The single causal stream begins with the cleartext ServerHello and continues
with records computed from the selected DH shared value. Consuming ServerHello
advances the wire-history prefix, while the same cumulative reads and remaining
journal feed the post-hello proof. It derives the hello transcript and
negotiated algorithm at that boundary rather than assuming a separately
initialized receive state. Rejected ServerHello, exhausted reads, failed
authentication and partial Finished writes remain possible outcomes.
`ServerHelloProduction` connects the actual server Flight action to the
cleartext record used by these client proofs. The production contract retains
the 128-byte material payload, its non-HRR random value, and the requirement
that a hybrid result came from a hybrid offer. Thus a non-hybrid X25519 entry
determines the classical selection/derivation/send path without assuming the
group of the final selection. For a produced ServerHello, the proof derives
its selected public key, random, echoed session ID, supported cipher, exact
transcript extension and pending handshake-key installation state.
It also derives the selected-X25519 server snapshot, including the private-key
slice of the actual 128-byte draw and the stored 32-byte shared secret.
The output buffer's requested prefix is exactly that record; its physically
written prefix may be shorter. Derivation or send-readiness failure emits no
bytes.
`ServerHelloPrefix.extract` derives the first refresh/production action from
the actual bounded server workflow. The journal now retains its existing
ClientHello-received branch priority, excluding ordinary Local processing at
that boundary. The prefix retains random failure, selection-not-ready,
sentinel collision, derivation/send failure and partial transport failure as
distinct terminating cases. Successful production exposes the same-journal
post-hello suffix with one less iteration; zero fuel leaves the state
unchanged. The prefix performs no reads. A recorded sentinel collision now
retains equality of the actual draw's first 32 bytes with the HRR sentinel;
produced flights retain the opposite result.
The server's negotiation query also characterizes its zero/refusal result:
the exact role, stage, absent-selection/shared-secret and offered cipher and
credential-signature gates are necessary and sufficient. This includes
negative array scans, not just witnesses for accepted offers. The actual
refresh journal retains this result, including that selection refusal occurs
before the sentinel comparison. `selected_draw` identifies the same 128-byte
entropy event and proves an exhaustive, mutually exclusive classification
into random failure, selection refusal, sentinel collision or Flight.
`ServerHelloSampling.actual` identifies the recorded decision and draw with a
total refresh controller, using the exact selection gate. Its conditional
sampling refinement preserves all probability mass, including failed draws,
selection refusal and sentinel collision; it does not condition on reaching
Flight. `partitioned_expectation` splits a successful 128-byte draw into
independent 32-byte random, 32-byte private seed and 64-byte remainder under
the existing per-call randomness assumption. This is a law for one attempted
refresh, not yet the joint adaptive transport and endpoint-execution law.
`ServerHelloPostHello.actual` composes that actual refresh/Hello prefix with
the post-hello installations, signed flight, application-key activation and
silent receive-loop suffix. It derives the selected snapshot, transcript
bound and traffic-secret input at the produced Hello boundary. On a complete
Hello write, the same-journal suffix uses one less iteration and retains
exact whole-workflow output and entropy, including signing failure, partial
protected writes and exhaustion. Earlier refresh, derivation and partial
Hello-write outcomes remain terminating cases of the prefix receipt.
`wire_prefix` identifies the emitted bytes as a prefix of the actual
cleartext ServerHello followed by the sampled protected flight. The shared
`ServerPostHello.actual_observation` lemma also supplies the existing paired
post-hello proof, rather than duplicating its receive-loop argument.
This composition still starts after ClientHello reception, and does not
establish the joint endpoint sampling law.
`PeerServerHello.actual` connects a completely written actual ServerHello
and its protected suffix to client reception through completion. It derives
the server's concrete DH call and base keys from production, uses honest
X25519 agreement, and transfers the physical causal-read prefix to the
client proof. No common post-ServerHello snapshot or separately supplied
shared secret is assumed. The selected signing sample still identifies
the same whole server output and entropy journal. `partial` proves that a
partial ServerHello write leaves the bounded client exhausted, unchanged
and without new entropy. `no_hello` proves the same client outcome for
zero server fuel, failed refresh, or derivation/send-readiness failure.
These use exact cumulative input-history correspondence and the new
`ClientServerHelloPrefix.short_stream` and `empty_stream` lemmas.
The paired theorem still assumes matched ClientHello-prefix transcripts,
the client's selected private seed, its public share in the received
ClientHello, and the initial wire-history alignment; deriving those from
the public pre-Hello workflows remains work.
`ClientStartup` begins that public prefix: the actual selector at a fresh
client state chooses and processes startup, with zero output. The receipt
retains the complete entropy suffix and derives the selected X25519 private
seed and matching public key from successful startup. On RNG failure it
retains all three 32-byte attempts and the optional 96-byte hybrid attempt,
including failed draws, rather than truncating at the first failure.
`extract` accounts for the startup round and its state-preserving drain,
exposing the same-journal suffix with one less iteration; zero fuel and
startup failure remain separate cases. The actual Pulse startup receipt now
retains legality of the chosen start, exact zero output lengths, and the
equivalence between hybrid private-material presence and the build's hybrid
offering flag.
`ClientHelloProduction` connects the actual selected ClientHello send to its
canonical message, selected public share, transcript extension, requested
record bytes and physically written prefix. It consumes no entropy. The
actual Pulse handler succeeds exactly when the send-readiness and valid-start
metadata gates hold; otherwise it returns IllegalTransition with no output.
Startup success alone does not establish these metadata gates: empty names
or empty/oversized cipher-suite and signature-scheme lists can still reject.
`ClientHelloPrefix.extract` identifies this send in the bounded workflow,
including zero fuel, rejection and partial-write termination. A complete
write is followed by the state-preserving drain and leaves the same-journal
suffix at the ServerHello receive entry with one less iteration.
`ClientInitialPrefix` composes startup and ClientHello production on that
same journal. Its `public_initial` theorem starts at the actual fresh
`CS.initial` state and uses the public Connect completion receipt and its
20000-byte output capacity. It retains failure before entering the handshake,
all startup draws, metadata rejection, partial writes and exhaustion.
`selected_message` derives the sent public share from the selected private
seed, the hybrid offering flag, transcript extension and wire-history frame.
`ServerClientHello` now derives actual server reception from causal prefixes
of that cleartext record. It records exact acceptance gates, consumed bytes
and transcript extension; rejection returns IllegalTransition without changing
the server state, and exhausted reads likewise leave it unchanged. The shared
`CleartextWire` lemmas cover both Hello messages, including incomplete records
and read-ahead. `ServerClientHelloPrefix` extracts the bounded receive round
from the awaiting-ClientHello state, retaining its silent local probe and the
same-journal suffix after acceptance, including servers with an empty
certificate chain. The local certificate guard is scoped to the actual
certificate-send stage; it cannot spuriously terminate the earlier
awaiting-ClientHello probe. The genuine later empty-chain failure is retained.
`PeerClientHello.accepted` pairs an actual selected client startup/send with
an accepted causal server read from the fresh started-server state. It derives
the common ClientHello transcript, matching selected public share and both
wire-history alignments. Acceptance also forces the client's physical write
to have completed; a partial write cannot account for the consumed record.
`ServerInitialPrefix.public_initial` now extracts fresh server startup and
the bounded ClientHello receive round from public Accept. The actual
`BufferedWorkflow.run_indexed` retains `StartServer` on the same journal
witness as its transport and entropy receipt; this fact is propagated through
`BufferedTopHandshake` and `BufferedAccept`. Generic continuation entry points
are not required to start a new server. The prefix accounts for zero fuel,
listen/transport failure before entering the handshake, receive rejection and
exhaustion. Startup consumes one iteration, draws no entropy, and yields the
exact started-server state rather than assuming it.
`PeerInitialPrefix.public_accepted` assembles the accepted prefix directly
from the fresh public Connect and Accept journals. It extracts the actual
client startup draws, proves complete ClientHello transport and the exact
server receive entry, and retains both suffix journals, their physical read
indices, entropy accounting and two-iteration fuel consumption. It does not
assume a separately supplied selected-client or started-server snapshot.
For an accepted actual ClientHello pair, `ClientHelloProduction.classical`
and `PeerClientHello.accepted` derive the classical X25519 server profile
when the configured client does not offer hybrid KEX. They also derive the
client's untouched Finished/key slots and the transcript-size bound.
`PeerServerHello.from_client_hello` composes that pair with actual successful
ServerHello production and the client completion receipt. Common transcripts,
the selected public/private share, wire alignment and receive-entry conditions
are derived, not supplied. The suffix uses the same client entropy history and
the server's cumulative physical read history. This is still a branch theorem:
it does not condition away failures in the eventual probabilistic model, nor
does it establish the joint execution law or cryptographic security bound.
`PeerPublicHandshake.accepted_hellos` now composes these results from the
fresh public journals through the client completion receipt. Its server bytes
and entropy are equal to those of the explicit observed controller, including
the 128-byte selection draw and the reached signing outcome. It preserves
post-Hello exhaustion, signing/transport failure and incomplete client
processing rather than requiring final handshake success. It still selects
the branch where ClientHello was accepted and ServerHello was completely
written. `stopped_server_hello` covers the complementary ServerHello branches
after accepted ClientHello: exhausted outer fuel, failed refresh draws,
selection rejection, sentinel collision, pre-send failure and partial
ServerHello writes. It retains the exact server prefix receipt and entropy,
and proves that the client stays at its post-ClientHello state with no further
entropy and reports exhaustion. The total `public_execution` theorem below
also incorporates earlier client-start/send and server-receive failures.
`PeerClientHelloStop.public_stopped` covers canonical ClientHello reception
that stops without acceptance. From the public journals and physical stream
prefixes it derives an unchanged started-server state, no server entropy,
and the exact rejection/exhaustion receipt. A complete client write leaves
the client waiting until exhaustion; a partial write instead gives its real
send failure. In both cases the client retains exactly its startup draws and
its post-send state. This case does not require the non-hybrid restriction,
since neither endpoint reaches shared-secret derivation.
`public_no_hello` also pairs all public client branches without successful
ClientHello production: pre-handshake connect failure, zero/early outer fuel,
startup RNG failure and metadata rejection. It retains the full client prefix
receipt, including attempted draws, while deriving empty physical output from
both endpoints and zero server entropy. `ServerInitialPrefix.public_empty`
derives the exact server pre-accept failure or exhaustion state from an empty
causal stream; it does not invent a dummy ClientHello or assume a successful
read.
`public_early_server` now covers that pre-receive server termination:
listen/transport failure or zero/one outer iteration. Even when the client
has produced ClientHello, the server has no reads, writes or entropy; the
client either exhausts after a full write or reports its partial-write
failure. `ClientHelloPrefix.unanswered` supplies the common client-side
argument for this case and receive-stop cases.
`ClientInitialPrefix.public_hello_shape` now derives the successful startup,
drain and ClientHello-send prefix whenever the no-ClientHello case does not
apply, including the minimum fuel and entered-handshake facts.
`ServerInitialPrefix.public_receive_shape` derives the startup/probe/network
prefix whenever public Accept entered with at least two iterations.
`PeerInitialPrefix.public_accepted_drain` derives the client's post-send drain
from actual causal server acceptance; it is not an additional successful-write
premise.
`PeerPublicClientHello.classify` assembles an exhaustive result over arbitrary
fresh public journals: no ClientHello, early server termination, stopped
ClientHello reception, or accepted ClientHello. Each constructor carries its
proved receipt, not just a branch label. Accepted receipts retain both suffix
journals and their exact fuel, read, write and entropy frames.
`PeerPublicHandshake.public_execution` extends this partition through
ServerHello production and client completion. It covers all five cases,
without assuming a successful prefix or discarding stopped executions.
Complete ServerHello writes yield the explicit server-controller bytes and
entropy together with the client completion receipt; absent or partial writes
retain the actual server prefix receipt and unchanged, exhausted client.
This is a deterministic correspondence theorem, not yet the endpoint crypto
theorem. Its `Public.causal` premise explicitly separates whole-stream prefix
relations from the temporal restriction that the server's initial read is a
prefix of the actual ClientHello write. Its write-policy premise relates
observed server writes to the supplied controller. These premises must still
be derived from a joint causal transport model, together with the joint
conditional entropy law and cryptographic observation transfer. The theorem
retains the existing classical X25519 and P-256 adapter scope.
`PeerTransport` begins that transport layer with interleavings of the actual
client and server journal steps. An admissible turn can read only a prefix of
the peer's bytes already written, and its indexed read history must agree with
the preceding reads. `public_streams` derives both whole-stream prefix
relations and read-index coherence from this model. `server_read_cut` derives
the stronger temporal bound against client output before a particular server
read, rather than against future output. Empty reads and partial writes remain
allowed. `ClientServerHelloPrefix.empty_prefix` proves that any valid partial
client journal awaiting ServerHello, with no newly delivered input, leaves
state and entropy unchanged and sends nothing; it does not require that the
prefix be a completed workflow.
`ClientStartupSampling` supplies the startup distribution used in the eventual
joint execution. It samples the complete fixed-width draw batch sequentially
under the conditional RNG law, updating the entropy history after every call.
It does not stop sampling when an earlier call returns `None`. The result
retains all three 32-byte draws and, when configured, the 96-byte hybrid draw.
`actual` connects the recorded batch and aggregate success decision to the
real startup journal step; `run_refines` and `run_normalized` prove ideal-source
refinement and total mass. These are startup-component results, not a joint
endpoint execution law.
`HandshakeSampling` composes startup, reached server refresh, and reached
server-flight signing into one staged distribution. Each stage receives the
history extended by the preceding actual draws. Startup failure, stopped
ClientHello transport, refresh failure/selection rejection/sentinel collision,
and stops before signing are explicit outcomes rather than discarded mass.
Its refinement and normalization theorems lift the conditional RNG law through
these adaptive stage decisions. The supplied controller is an endpoint-stage
controller, not yet a public-view-only network adversary: linking it to the
actual interleaved journals and proving the required public-observation
restriction remain obligations. This model alone is not the final endpoint
probability law or security transfer.
`ClientHelloSampling` connects a successful classical startup batch to the
existing public ClientHello builder. It recovers the actual client random and
the public X25519/P-256 shares, and proves equality with the actual canonical
ClientHello. The unused hybrid public field is erased when hybrid KEX is
disabled. Its computable `receive_callback` passes only these public inputs
and the X25519 public share to the transport callback; startup or metadata
failure returns the stopped-stage decision without removing any sampled
draws. The cryptographic function parameters have explicit realization
premises, following the existing X25519 adapter pattern.
Selected-startup receipts now retain aggregate draw success, and sampled
startup outcomes enforce agreement between their success flag and draw batch.
`HelloSampling` extends that public projection to both Hello messages. The
selected cipher suite is computed from the public ClientHello, and the echoed
session ID is proved to be its random field rather than assumed. The first
64 bytes of the server refresh supply the server random and X25519 seed;
the remaining refresh bytes are not disclosed by this projection.
`PeerSampledHellos.accepted` connects these sampled inputs to actual paired
public journals after accepted ClientHello reception. It proves exact equality
with the server's stored Hello transcript and identifies its stored 32-byte
shared secret with X25519 on the sampled server seed and client public share.
Both complete and partial ServerHello writes are covered. This is a
branch-local deterministic correspondence: it neither conditions the sampling
distribution on success nor establishes seed independence or the final joint
endpoint probability law.
The computable `HelloSampling.project` and `flight_callback` expose only the
public Hello inputs and the two public shares to a continuation, never the
startup/refresh draw batches or their private seeds. Failed startup, invalid
metadata, and stopped refresh produce no accepted public view. Refresh outcomes
intrinsically retain a 128-byte draw and a decision consistent with that draw;
an accepted outcome therefore supplies non-sentinel material without a new
success assumption. The paired-journal theorem also identifies the resulting
public projection. This adapter does not yet supply the internal traffic-key
derivation or the full adaptive transport/controller correspondence.
`HandshakeController` now supplies the internal derivation for the staged
sampler. ClientHello reception and flight-plan selection receive only their
public views; X25519 and HKDF run inside the controller, not inside those
callbacks. The selected plan carries public fuel/write decisions and a signing
family, while the controller supplies its transcript and handshake traffic
secret. Under the explicit primitive/serializer realizations, `actual` proves
that these two inputs equal Atlas's post-ServerHello inputs. The paired Hello
receipt supplies the required DH and handshake-secret equations. Matching the
selected plan, including its signing family, installation/fuel boundary and
adaptive writes, to the actual endpoint suffix is still required; no such
whole-suffix equivalence is assumed or claimed here.
The staged flight now uses `ServerPostHello.run_application`, not the bare
protected-flight sampler. Its fuel counts the two handshake-key installations,
the protected flight, and application-write installation; its write index is
advanced across the silent installation steps exactly as in the actual replay.
`installation_exhausted` proves that budgets zero through two retain explicit
exhaustion without sampling signing entropy, even for an arbitrary RNG source.
`HandshakeController.observed` connects the staged observation to the existing
post-ServerHello observer once the public-selected plan matches. This retains
the post-flight application-installation exhaustion boundary as well.
`HelloSerializer.concrete` constructs the required total mathematical
serializer for a fixed client configuration from finite tables over its five
bounded public byte fields. `projected` proves every accepted sampled view is
in that serializer's canonical domain; the controller only needs realization
at the selected view. This discharges the serializer existence obligation
without an axiom. As with the existing finite primitive adapters, the tables
are proof-only constructions, not runtime serialization implementations.
`ServerSelection.ready` computes the refresh-readiness decision from the
public ClientHello and credential signature scheme, including unsupported
cipher/signature offers. `actual` and `received` prove equivalence to Atlas's
parameter-readiness predicate, including its negative result, for a fresh
accepted ClientHello. Its receive adapter distinguishes not reaching refresh
(`None`) from reaching a rejected selection (`Some false`): the latter still
samples the complete refresh before rejecting, as the implementation does.
The public transport decision that establishes whether refresh is reached
remains to be connected to the initial write/read replay.
`ServerClientHello.replay` now reconstructs the first buffered read from its
actual empty-history journal entry and per-read public policy, retaining every
chunk and the exact remaining read fuel. `accepted_replay` identifies actual
ClientHello acceptance iff that replay reaches a complete input and the
receive-length gate holds; rejection and exhaustion are not discarded.
`initial_ready` reduces the fresh server's receive gate to the public serialized
ClientHello length bound. These are initial-read component correspondences,
not yet the composed public-startup/write/read decision or its probability law.
`ClientHelloTransport` composes a public ClientHello write and buffered read.
The reader is selected from the actual written prefix, and the result retains
partial-write output, read chunks/fuel, and the receive-length decision.
`actual_write` and `actual_receive` connect this computation to the respective
per-operation transport receipts and causal input prefix; they do not assume
whole-execution equivalence. Its receive callback also gates refresh on public
entry/fuel decisions and uses `ServerSelection` for parameter readiness.
`HelloSerializer.client_concrete` supplies the required total public packet
builder from the three bounded client-side fields. Composing all startup and
early-stop cases with these per-operation laws remains required.
`PeerClientHelloTransport.received` now composes these laws with actual paired
public journals for both accepted and stopped ClientHello receptions. It
reconstructs the sampled startup, public message, physical write prefix, and
received bytes from the journal, assuming only per-operation write/read policy
agreement. The callback reaches refresh exactly in the accepted case with
remaining server fuel; its readiness agrees with the actual parameter selector.
Stopped receptions return `None`, including partial-write and read-exhaustion
cases, while accepted-but-unsupported selection remains `Some false`.
`HelloSerializer.client_for` constructs a serializer for any fixed configuration;
its realization obligation is guarded by metadata readiness, not by successful
transport. `PeerStartup` now reconstructs the complete startup batch whenever
public entry and fuel reach it, including failed draws. Its no-Hello theorem
distinguishes no startup from a sampled startup stopped by entropy failure,
invalid public metadata, or insufficient client fuel. It also identifies the
same batch in the early-server, stopped-receive, and accepted-receive receipts.
`PeerClientHelloTransport.actual` composes all four cases, proving the public
receive callback's exact reach/readiness decision without assuming an execution
equals the sampler. This is exhaustive initial-phase correspondence; matching
the subsequent ServerHello/flight decisions and constructing the joint
probability law remain obligations.
`PeerRefresh.actual` extends the exhaustive initial correspondence through the
next entropy boundary. Refresh is sampled iff the computed public callback
returns a readiness value; otherwise the actual server entropy trace is empty.
When reached, the exact 128-byte draw and refresh decision match the first
actual suffix entry, including RNG failure, rejected selection, and sentinel
collision. A stopped refresh has no later server entries or draws. This derives
the draw's placement and public decision, not its conditional probability law.
`ServerHelloTransport` constructs a total public ServerHello packet serializer
and replays its physical write, retaining partial output. Its continuation
selects the post-Hello family by the public negotiated suite and derives the
fuel, write index, and initial bytes from the public phase boundary.
`PeerServerHelloTransport.actual` connects that selection to actual complete or
partial ServerHello writes, then composes it with the internal DH/HKDF
controller. A complete write selects the exact actual transcript and traffic
secret; a partial write selects no protected flight. This removes a supplied
plan-matching premise on these branches. The status is not assumed successful:
`PeerSampledHellos.produced` derives that an accepted honest classical refresh
reaches the write, using the actual received client share and fresh-state
transcript bound. The joint execution composition is in `PairedHandshakeNative`
and `PairedHandshakeSecurity`.
The low-level server derivation now also proves success whenever the stored
X25519 share and supplied private seed have a successful shared-secret result.
This converse is preserved through `Server.Keys`, `Server`, the indexed
buffered local-event wrapper, and the payload derivation receipt. It mirrors
the existing client completeness guarantee and changes no executable branch.
The runtime ServerHello send-readiness Boolean now exactly characterizes its
state predicate. The composite-flight receipt carries the converse through
parameter selection and shared-secret derivation: with a derivable X25519
share, no hybrid offer, no prior ServerHello, and sufficient transcript
capacity, production returns either a complete or partial write, never a
spurious derivation/send-readiness failure. `ServerHelloProduction.honest`
applies this guarantee to honest peer shares. RNG failure, selection rejection,
sentinel collision, partial writes, and bounded-workflow exhaustion remain
separate observable outcomes; none is conditioned away.
`PeerHandshakePrepare.actual` composes the exhaustive initial and refresh
receipts with that public ServerHello selection. It has no successful-startup,
accepted-refresh, or successful-write premise. Whenever a refresh is reached,
its stopped outcomes select no protected flight; a completed refresh derives
the actual complete/partial write status and exact post-Hello input. Missing
startup and refresh retain their original receipts and empty entropy suffixes.
`PeerHandshakeObservation.actual` now constructs the staged handshake outcome
from those receipts and the actual post-Hello/signing continuation. It proves
the startup/refresh gates, retains the actual startup batch, and identifies the
entire server entropy suffix, including signing failure and installation
exhaustion. Its public `sent` projection equals the server's whole physical
output in every case: empty early output, partial ServerHello, and the complete
or partial protected flight. The controller receives only public configuration,
entry/fuel, serialization and per-operation transport choices; DH/HKDF remains
internal. This is the deterministic correspondence used by the probability-law
and conditional cryptographic-bound transfer below.
`ClientStartupSampling.classical_expectation` exposes the exact joint law of
the three classical startup draws as nested conditional RNG calls, each with
its actual extended history. All three attempts remain present even when an
earlier one fails. This supplies the startup part of the pending entropy
factorization without assuming independent seeds or conditioning on success.
`EntropyFactor` proves expectation exchange for finite subdistributions and
presampling of a failure-aware entropy attempt. `ClientStartupFactor` and
`ServerHelloFactor` use these laws to move each selected X25519 seed outside
its auxiliary randomness and failure decision. `HandshakeSeedFactor.equivalent`
composes them across the entire staged controller: its execution distribution
equals a mixture over two independent uniform 32-byte seeds, followed by the
remaining conditional randomness. The model has total mass one, including
unreached startup/refresh, failed entropy, sentinel collisions, and partial
transport. These are internal probability spaces, not public exposure of the
seeds or entropy journals. The subsequent computation-tree theorem and public
output adapter connect this model to the conditional security result below.
`EntropyProgram` reuses SSProve's oracle syntax for sequential entropy requests.
Its trace-to-expectation theorem derives equality of observed executions from
pointwise exact trace correctness under any common history-dependent RNG
source, without assuming probabilistic equivalence. Sequentiality excludes
unrecorded random choices and empty failure trees; a terminating trace witness
prevents vacuous trace premises. `HandshakeProgram` gives the canonical staged
entropy-call tree and proves that its receipts realize exact traces, including
all three startup attempts and the optional refresh/signing calls.
`HandshakeProgramLaw.equivalent` proves this tree has exactly the
`HandshakeSampling.run` distribution for any RNG source. It preserves the
actual accumulated history at every call and does not condition on success.
Instantiating trace transfer with actual endpoint computation trees and
transferring replacement-key public observations remain separate obligations.
`PeerHandshakeProgram` derives canonical trace acceptance from the actual
paired receipt, using the startup history extension and the whole server
entropy journal rather than an assumed canonical outcome.
`EntropyProgram.transfer_observations` permits different internal result types
with existentially related traces, so proof-only receipt witnesses need not
be exposed or made into executable observation functions.
`PeerHandshakeDistribution.equivalent` uses these results to prove the
physical server-output law for any sequential entropy tree whose leaves
satisfy the actual endpoint contracts, per-operation public transport policy,
fixed public configuration/entry/fuel, and exact journal provenance. Its output
distribution equals the independent-seed staged model and has total mass one.
This is a conditional computation-tree theorem: the tree and its per-leaf
admissibility must still be obtained from the Pulse endpoint execution.
It is not a construction of that execution tree, nor the final paired-endpoint
theorem. The following public adapter and mixture theorems establish the
conditional server-output security transfer; joint client observations remain.
`EntropyPublic`, `ClientStartupAuxiliary`, and `ServerHelloAuxiliary` separate
the public failure decisions and auxiliary samples from both selected X25519
seeds. `HandshakeAuxiliary.equivalent` moves the entire normalized auxiliary
distribution outside the independent seed pair. Its deterministic interpreter
then reconstructs exactly the staged outcome. The auxiliary distribution
contains neither selected seed, and its failure-policy histories use only
width/success information. Zero-byte representatives are used solely to
construct these public histories, never as replacements for executed DH
seeds. Unreached refresh/signing samples are latent variables: normalization
proves they do not condition away failures or add events to the actual trace.
This supplies seed-independent auxiliary inputs for the SSProve driver below.
`HandshakePublicInputs` reconstructs receive/selection gates and the exact
hello view from public X25519 shares and seed-independent auxiliaries.
`HandshakePublicOutput` uses that view to select either the exact stopped
output or a protected-flight plan. Its `output` takes an explicit current-game
traffic key and recomputes the protected records, Finished, and adaptive
partial-write results; it never reuses a real execution's ciphertext or
key-dependent transcript. `correspondence` proves its real-key interpretation
equals the staged physical-server observation across all branches.
`PublicHandshakeAdversary` generates the two public shares and either returns
the stopped public observation or invokes the handshake-only branch of the
checked key-schedule game. It proves a 16-query bound and exact independent-seed
semantics. The reused adaptive-flight callback now accepts both current-game
handshake keys, client first and server second; `protected_result` identifies
their real-key interpretation together. The existing server-output frontend
ignores the client key, preserving its previous observation and bound. This
supports a joint endpoint observer but does not yet construct its endpoint
execution distribution. Choosing the handshake-only branch is not an assertion
that the physical flight's signing operation failed. `PublicHandshakeFrontend` constructs this
adversary from the public adapter, proves parser compatibility, and identifies
its real-game bit with the physical-output test. Its closure contains public
shares and seed-independent auxiliaries, not the selected private seeds.
`PublicHandshakeMixture.security` averages the per-auxiliary SSProve bound using
the normalized auxiliary law. `HandshakeOutputDistribution.equivalent` derives
the exact staged-output/real-adversary-mixture equality rather than requiring it.
`PairedHandshakeFrontend` now constructs a joint public observation: server
wire output, client wire output and physical input, and the client's terminal
status. Its protected branch runs `ClientHandshakeReplay.receive_hello` with
both current-game keys. The client's reader is instantiated from the current
server wire output, so coalesced protected input is recomputed in each game.
It proves parser compatibility and the exact joint real-key interpretation
without exposing either selected private DH seed to the selector.
`PairedHandshakeMixture.observation_security` gives this public observation's
advantage bound and mass one, including stopped branches and auxiliary entropy
failures. Its proof reuses the generalized `PublicHandshakeMixture.family_security`;
the earlier server-only API and theorem are preserved. This establishes security
of the specified paired public computation. `PairedHandshakeProgram` and
`PairedHandshakeSecurity` compose it with chronological entropy and native
endpoint replay, including the stopped cases.
`PeerHandshakeSecurity.security` composes those results with the actual receipt
distribution theorem. For any admissible sequential endpoint entropy tree and
any bit test of its physical server output, the probability gap to the mixed
`TLS.OutputSimulator` game is bounded by the D-pattern cost, real-hybrid chain
cost, and endpoint hash/early/output costs. The theorem retains total mass one.
Its cryptographic premises are the existing per-adversary reduction assumptions,
uniformly over the independent auxiliary samples, plus the explicit per-call
RNG law and concrete crypto/parser/serializer/signing adapters.

**This older API is a conditional server-output theorem.** It requires a sequential entropy tree whose
leaves satisfy the actual endpoint contracts, causal transport/write policies,
fixed public configuration and exact entropy provenance. The newer
`PairedHandshakeSecurity` API instead constructs the chronological program and
proves its uniform native interpretation without this supplied-tree premise.
The observation covered here is the complete or partial server handshake wire
output, including failure and exhaustion; it does not yet include joint client
observations or claim application-data security.
`ClientEntropyPrefix` now proves that an actual fresh public client execution
has either no entropy calls or exactly its complete startup batch. Once the
start witness is installed, every later client journal entry preserves the
entropy history, including authentication, failure and exhaustion.
`ClientEntropy.connect_initial_indexed` exposes this exact whole-history fact
from the actual Pulse Connect implementation, retaining its indexed completion
receipt. `PeerHandshakeProgram.whole_history_recorded` consequently derives
the canonical entropy provenance from the complete client and server journals.
`PeerEntropyInterleaving.actual` proves their chronological composition: an
accepted server ClientHello receive must follow a client turn, the earlier
server startup/probe are entropy-silent, and all client turns after startup
are entropy-silent. Thus the entropy events in any admissible actual
interleaving are precisely the startup batch followed by the server journal,
with no permutation or independence assumption.
`PeerHandshakeDistribution.from_interleavings` uses this fact and the transport
causality theorem to derive its original admissibility predicate. It no longer
needs separate causal-prefix or canonical-entropy-provenance premises when
supplied the actual interleaved journals. A sequential computation tree whose
leaves carry these journals, the endpoint contracts, and the per-operation
public policies must still be constructed from the Pulse execution.
`PeerTransportInitial.causal` now derives the entire `Public.causal` premise
from an admissible interleaving and the actual fresh public executions. It
cuts the schedule at the server's first receive. The earlier server startup
and probe send nothing, so the client cannot progress beyond its ClientHello
write before that cut. Early client failure is handled by its empty-output
receipt instead. `PeerPublicHandshake.interleaved_execution` therefore
provides the exhaustive handshake correspondence without separately supplied
stream-prefix assumptions. Constructing the joint probabilistic execution
and its admissible schedule, relating adaptive writes to the controller, and
proving the joint entropy law and cryptographic observation transfer remain.
`rejected_network` classifies response-level rejection in this scope as exact
DecodeError or IllegalTransition failure; the following drain stutters.
It does not confuse that rejection with a rejected pending probe after
successful buffering. `finished_network_continues` therefore proves that an
actual Network entry reaching server-Finished-verified is continuing, not
rejected or read-exhausted. Authentication entries cannot produce that
Finished boundary themselves.
The actual indexed Core workflow now retains the network-output capacity on
the same journal witness as its replay and ownership receipt. Public Connect
fixes this capacity at 20000 bytes and preserves it in every completion case.
`ClientFinished.public_network_room` therefore derives the 58-byte buffer
requirement from the public completion receipt, rather than assuming it.
The generic Core API still permits other output capacities.
`Client.next_local_action_exact` additionally characterizes the actual local
selector, including its no-action result, payload tag and installation priority.
Its `local_action_enabled` predicate includes the exact role, stored-material,
transcript, sequence and output-capacity gates; sending client Finished also
requires an empty protected buffer and installed write-record key/IV.
The existing role-free shared-secret derivation test is preserved, as is the
fixed 36-byte readiness check for legacy Finished verification. These are
selection facts, not claims that certificate validation or a selected action
succeeds. The indexed Core path preserves them into actual local journal
entries. Since that path bounds the certificate-output capacity, the journal
normalizes that selector argument to zero without changing availability; it
retains the actual network-output capacity.
The indexed local path additionally records that every selected internal action
is actually processed; only certificate validation and signature verification
are deferred to the authentication adapter. `Handle.Local` records exact
execution of all four client-side traffic-key installation actions: success iff
the role, stage and parent-secret gates hold, the precise installed state on
success, and the unexpected-message failed state on rejection. Both outcomes
are silent and preserve the entropy history. `ClientKeyInstallation` combines
these execution receipts with exact selection in the actual mixed journal to
prove that selected installations succeed, write no bytes, and correspond to
the legal key-schedule installation event and state.
`ClientInstallationPrefix.extract` now identifies the handshake-key prefix of
the actual bounded client workflow after ServerHello and shared-secret
derivation. Each installation consumes one outer iteration and is followed by
the actual internal drain, which provably cannot change the state at this
stage. With fuel zero or one, the receipt preserves exact exhaustion and the
corresponding partial installation state; with at least two iterations, it
identifies client-write then server-read installation, their exact derived
traffic material and zero-sequence record states, and the remaining journal
with fuel reduced by two. The prefix preserves entropy, transcript, buffers,
configuration, handshake/master secrets, client application-material and Finished
fields, and wire log.
`application_extract` similarly identifies the one-iteration client
application-material preparation after verified server Finished, including its
actual drain and exact zero-fuel exhaustion. It preserves the already-installed
server application read keys and the entire current record layer: preparing
client application traffic material does **not** activate application write
keys, because client Finished must still use the handshake write keys. The
public pre-ServerHello controller remains separate work.
`ClientFinished` retains exact execution of selected client Finished, including
the output-capacity gate, the 58-byte record, the actual bounded physical write,
and activation of the prepared application write keys at sequence zero. These
are separate events: the TLS state advances even if the subsequent transport
write is partial, and the workflow then fails without claiming delivery. A
complete write is followed by a state-preserving drain and no further journal
entries. The actual fuel priority is retained: one remaining outer iteration
reports exhaustion even though the TLS state is application-ready; two or more
report successful completion.
The underlying prefix parsers now retain negative results as well as parsed
messages. `Wire.Spec.lemma_parse_handshake_validated_prefix` connects the
generated validator's exact consumed prefix to message parsing, including
non-handshake fallback messages, without assuming parsing succeeded.
The actual server outer workflow now also retains `BufferedWorkflow.read_budget`:
every network action uses the caller's `local_fuel` as its buffered-read
budget. The same receipt survives the indexed connected-handshake and public
accept wrappers, including failed and exhausted executions. Thus a composed
public receive loop need not choose its read budget from a hidden execution
journal. Unindexed compatibility wrappers may deliberately forget this receipt.
The actual `can_receive_client_finished` query now characterizes its result in
both directions: structural readiness (including transcript room and read
sequence capacity) and the legal Finished event are necessary and sufficient.
Its private MAC comparison also retains the negative result.
`Finished.check` is a total public comparison against the existing bounded
Finished builder; `check_wire` and `check_finished` prove exact wire matching
and equivalence to Atlas's Finished verification for any supplied 256-bit key.
These facts do not assume raw-input legality; the actual decoder supplies it
through its separate receipt when composing `ServerInput.correspondence`.
`ClientInput` reconstructs the four protected client receive guards from public
structural metadata, the read sequence, transcript, and an explicit current-game
server handshake key. Its Finished check is proved equivalent to the actual
handler's check, including rejection. `RecordRead.handshake_decoder` retains
both the consumed record length and the actual plaintext fragment length;
there is no fixed-padding assumption. `ClientInput.actual` composes exact
handler response correspondence with the actual buffered-read replay, preserving
pending input, chunks, remaining fuel, rejection, and read exhaustion. Its scope
is the existing whole-protected-message input predicate, with an explicit bounded
decoder; it does not yet model fragmented handshake reassembly. These are receive
steps, not yet a full client authentication/Finished-output controller or a joint
client/server cryptographic observation theorem.
`ClientReceive` additionally reconstructs the post-receive public state:
structural metadata, transcript and read sequence. Its bounded decoder retains
the serialization of the decoded message, so transcript extension is recomputed
from current-game input rather than copied from a real execution. The actual
buffered correspondence includes the following drain, exact failed states and
stuttering read exhaustion. Successful server Finished resets the read sequence
to zero, matching Atlas's atomic application-read-key installation; the public
projection does not expose or assert security of that application key.
`ClientFinishedOutput` supplies the complementary current-game client write.
Its bounded builder recomputes the Finished and protected record from the client
handshake key and the transcript through server Finished. Exact correspondence
identifies the actual 58-byte output and its complete or partial physical write.
`completed` includes the silent application-material preparation and following
drains: zero or one remaining outer iteration sends nothing; two can send the
Finished but still report exhaustion after a complete write; a partial write
reports failure without rolling back TLS state. The public writer is constrained
only by its per-operation policy receipt, not by an assumed whole-output equality.
Authentication and receive-loop composition are still needed to derive entry
to this completion controller from the entire public client execution.
`ClientSignature` provides a bounded total P256 signature verifier over public
certificate, verification-input and signature bytes. Its proof-only Pulse wrapper
calls the actual `verify_peer_signature` and retains both acceptance and rejection
under the P256 credential/scheme scope. The client and driver readiness wrappers
now preserve the underlying query's equivalence, including the already-verified
flag, rather than only its successful case. The actual outer workflow journal
now retains the exact P256 signature decision, and the local handler contract
identifies its successful state transition and zero outputs. `ClientSignature.selected`
therefore proves continuation exactly when the public verifier accepts, the exact
public control transition, and unchanged entropy and physical output. A rejected
signature leaves TLS state unchanged but stops the outer workflow; it is not
silently treated as a successful stuttering step. Authentication/receive-loop
composition remains a separate obligation.
`ClientAuthenticationInput` reconstructs the certificate, leaf, CertificateVerify
message, and signature-verification input alongside the public receive state.
The verification input is recomputed from the current transcript, before appending
CertificateVerify, using a bounded total builder rather than a real-execution
snapshot. Its direct and buffered correspondence lemmas preserve rejection and
read exhaustion. Its selected-signature theorem consumes this public projection
and proves both the control transition and exact authentication-state update,
including rejection, without separate key/input/signature snapshot premises.
It preserves the previously validated peer across receives. Its selected-certificate
theorem uses the current public certificate and leaf, configured hostname, anchors,
validation time, and actual authentication capacity to reconstruct the validation
decision and exact installed peer; it does not use a recorded real-game decision.
The X.509 implementation now retains both outcomes for trust-anchor membership,
leaf copying, parsed issuer-name comparison, signature-algorithm equality,
validity-time parsing/checking, extension lookup (including buffer-capacity
rejection), and extension-list validity. The Unix-time adapter retains its
explicit 64-bit epoch-addition overflow guard. These local contracts do not by
themselves establish the client authentication workflow.
Certificate version, KeyUsage, ExtKeyUsage, and issuer BasicConstraints checks
also retain both outcomes. The issuer decision includes extension-buffer bounds
and the implementation's signed-64-bit path-length restriction; it does not
incorrectly equate rejection of a larger ASN.1 integer with rejection by the
unbounded X.509 specification.
SubjectAltName/leaf checks now preserve exact DNS/IPv4 selection, unsupported
GeneralName rejection, parse failure, and both extension and name-scratch capacity
limits. `Values.san_checked` models this bounded decision while retaining
soundness against the existing name-matching specification. `Check.body_checked`
composes all seven actual body checks, and `Check.cert_checked` includes the
outer certificate parser, giving exact acceptance and rejection for the full
certificate-body operation.
Public-key extraction now retains exact RSA, P-256, and P-384 decisions, including
parse failure, unused bits, unsupported algorithms, and modulus/exponent buffer
bounds. `Key.key_code` does not restrict issuer keys to the selected server's
P-256 credential scope. `Check.signature_code` retains signature-algorithm,
TBSCertificate-copy, signature-copy, and capacity failures; `Check.signed_checked`
composes these decisions with the actual cryptographic verifier, retaining both
acceptance and rejection and the original successful-signature soundness.
`Validate.anchored_checked`, `chains_checked`, `validate_checked`, and
`validate_into_checked` now give exact bounded anchor scanning, chain traversal,
and final leaf-copy decisions. They retain malformed/oversized anchor handling,
the 65535-depth continuation bound, empty-chain rejection, machine-time conversion
failure, and all per-certificate rejection cases. The original successful
validation theorem against `X509.Spec.validate_chain` remains intact; these
operational predicates do not incorrectly claim completeness against its
unbounded policy. A narrow `Validate` interface exposes the implemented bounded
decision and the actual `validate_into` contract, hiding the internal X.509 proof
context from journal and replay proofs. The bounded decision is implemented and
verified in the module body, not introduced as an axiom.
The actual client's configuration-copy and validator wrappers now retain the
exact client-role and validation decisions. `ActionTrace.certificate_checked`
also characterizes top-level local dispatch using its actual authentication
payload capacity: undersized buffers and failed validation leave the selected
action unprocessed. `HandshakeTrace.certificate_checks` now carries that receipt
through the whole actual workflow journal. The workflow retains its caller's
authentication capacity separately from its network capacity; the endpoint's
`Connect.completion` specializes it to the actual allocated payload buffer.
Failures, exhaustion, drained prefixes, and network outcomes retain the same
receipt, without changing the journal shape or assuming a fixed capacity for
generic indexed APIs. The local handler now retains exact validation readiness,
peer installation, and handler rejection. `ClientCertificate.selected` combines
this with the actual journal receipt: continuation is exactly the public bounded
verifier's result, acceptance installs the reconstructed peer, and rejection
stutters TLS state but stops the workflow. Both outcomes preserve entropy and
physical output. The public verifier uses a private finite-list table over bounded
DER chains, retaining buffer, parsing, algorithm, and time-conversion failures.
`ClientCertificate.bounds` derives universal chain-count and DER-size bounds from
the generated wire types and their serializer-size lemmas. The public
certificate/leaf consistency invariant is preserved through accepted messages,
buffered receive replay, validation, and signature decisions. Together with an
actual selected validation action, it discharges the public verifier's chain
scope without a separate recorded certificate premise. These local results still
need composition into the whole receive/authentication controller.
`ClientAuthenticationLocal` now combines the public certificate and signature
decisions with an exhaustive local selector for the installed-handshake receive
phases. It proves exact agreement with the actual local probe, including the
no-action case that proceeds to network input, both authentication rejection
cases, public state updates, unchanged entropy, and physical silence. Its
signature branch retains the explicit bounded P-256 credential/scheme scope;
its certificate branch supports all issuer algorithms of the bounded validator.
The public certificate/leaf invariant is preserved by this combined dispatch.
Every such local probe also has a complete write, including rejection and
no-action probes: authentication emits zero bytes. `ClientReceive.concrete_family`
constructs total current-key decoders for all four protected receive positions,
so selecting a decoder during replay requires no ghost-dependent function.
`ClientReceiveTransport` reconstructs the pending input suffix from the public
receive result and proves conservation of physical input: the actual state's
committed receive log followed by that suffix is exactly the public physical-read
history. Successful receives, rejected records, and read exhaustion all retain
this equality. It uses the actual consumed length and does not discard buffered
bytes when authentication or decoding fails.
Its `input_matches` lemma identifies the public pending suffix with the actual
read journal's existential input, using cancellation of the already committed
prefix rather than assuming a second input correspondence.
`ClientReceiveController` composes the total local dispatcher, four-position
decoders, buffered reads, current-transcript signature input, and pending-suffix
reconstruction into a bounded public loop. Its invariants preserve certificate/leaf
consistency and the supported control phases, bound remaining outer fuel, and
identify the server-Finished boundary; unsupported-control exits are unreachable
from supported control states. This is a receiving-prefix public controller,
not the final paired-endpoint cryptographic result.
`ClientReceiveRound` now composes the checked local and network components with
that public controller. Its local theorem preserves rejected authentication,
complete silent writes, and the unchanged transport cursor. Its network theorem
derives the actual pending input, reconstructs both public state projections and
the transport cursor, and distinguishes successful input, rejection, and read
exhaustion. These round lemmas feed the whole-journal induction below, including
silent drains and outer-fuel accounting.
`ClientReceiveFrame` derives the receive invariant from actual handshake-key
installation, preserves it across native receiving steps and the complete
receiving prefix, and derives the public decoder position and record sequence
from the installed server traffic key. This avoids assuming per-step
key/sequence alignment. No-action local probes and empty-buffer drains are
proved to stutter the actual state and entropy; the public round relation is
preserved through those drains. Authentication scope, transcript/input bounds,
and transport policy remain explicit obligations.
`ClientReceiveWorkflow.head` extracts each actual receiving-loop iteration
directly from the checked workflow journal: accepted local authentication is
followed by a drain, rejected authentication stops, and an idle probe is followed
by buffered input using exactly the current outer fuel. Only successful rounds
recurse with one less outer iteration; rejection and read exhaustion keep their
distinct native outcomes. The public controller also proves that a `Proceed`
round cannot enter a failed control state. These are induction ingredients, not
an assumption of whole-execution replay equivalence.
`ClientReceiveJournal.actual` proves the whole receiving-prefix correspondence
by induction on the actual workflow journal. It preserves the receive and
authentication projections, physical input and pending suffix, exact read cursor,
remaining outer fuel, and distinct authentication/input rejection versus
exhaustion. It stops at server-Finished verification without spending the fuel
reserved for subsequent client Finished output. Native no-action probes and
silent drains are included, not omitted from the journal.
This theorem takes the existing native receiving-prefix receipt, exact
certificate journal, explicit per-step input/transcript/signature bounds, and
public read-policy relation. It derives replay from those local obligations;
it does not assume whole-execution replay equivalence.
`ClientReceiveCompletion` now composes this receipt with client Finished output
under the current client handshake key. The native receiving prefix is proved
physically silent, and its reconstructed remaining fuel is proved to be the
actual suffix's outer fuel. The composition retains zero/one-fuel exhaustion,
authentication and input failure, partial Finished writes, exact physical output,
and final workflow status. Application preparation and Finished output perform
no further reads, so the receiving prefix also determines the whole journal's
physical input. The native workflow's possible status range is derived rather
than assumed.
Per-step authentication/input scopes, completion transcript room, and public
read/write policies remain explicit at this interface. The later paired
composition derives the scopes and bounded-flight facts from native receipts,
retains the per-operation transport contracts, and constructs the joint
probabilistic observation.
`ClientHandshakeReplay.run` packages receiving and completion as one total
two-key public computation. Its `actual` theorem invokes the two correspondence
proofs, rather than assuming their conclusions, and identifies the full native
journal's status, physical sent/received bytes, read cursor, write-attempt count,
and unchanged entropy. Its entry point is after handshake-key installation.
Its `installed` constructor now reconstructs the receiving entry from pre-installation
public projections without taking either secret key. `installed_actual` proves
that it matches both actual handshake-key installations and derives the native
read/write key frames. `from_pending` now includes the two installation rounds:
zero/one-round fuel stops without installing fictitious public receive metadata,
and sufficient fuel continues the public replay with exactly two fewer rounds.
`pending_actual` extracts the native installation prefix and composes its
read/write silence with the remaining replay, preserving full physical input,
output, terminal status, and entropy.
`from_honest_hello` also accounts for the preceding DH-derivation round.
`honest_actual` proves that this round succeeds for matched honest X25519 shares,
rather than assuming local success, and composes its exact journal and fuel with
installation and replay. The public `derived` projection records master-secret
presence without exposing the secret. Zero-fuel exhaustion is preserved, and no
extra entropy or network traffic is introduced. This theorem starts after an
accepted honest ServerHello; it does not discard failures while receiving that
hello.
`ClientServerHelloReplay` now reconstructs that reception from public inputs and
the current reader. It checks the expected public ServerHello packet, derives the
exact structural readiness guard, and retains coalesced bytes as the pending
suffix rather than freezing protected ciphertext from a reference execution.
Its `actual` correspondence covers prefixes of the expected ServerHello followed
by arbitrary tail bytes, including incomplete reads and readiness rejection.
Its `head` theorem derives the idle local probe, exact inner read fuel and
one-round outer-fuel transition from the native workflow journal; both terminal
outcomes retain their actual status and all physical input.
`ClientHandshakeReplay.receive_hello` now composes this public reception with
honest DH derivation, both key installations, protected receiving/authentication,
and client Finished output. Its `hello_actual` theorem derives the composition
from the full native journal starting at `HsClientHelloSent`, preserving final
status, full physical sent/received bytes and unchanged entropy, including
ServerHello rejection and exhaustion. It consumes the pending suffix and read
cursor produced by this reception. Authentication/input scopes, receiving-prefix
receipt, completion transcript room and transport policies remain explicit
local obligations; deriving them for the endpoint execution, connecting startup,
and constructing the joint probabilistic observation are still required.
This is not a general arbitrary-ServerHello decoder correspondence or a paired
probabilistic endpoint theorem.
`ClientHandshakeReplay.initial` constructs the pre-ServerHello public entry
solely from the public ClientHello transcript: empty receive buffers and read
cursor, fresh authentication metadata and no installed traffic keys.
`initial_actual` relates it to native successful startup and ClientHello
production. `sent_actual` derives that relation from an actual completed
ClientHello send, including fresh key slots, the native transcript bound and
the exact physical output. It does not retain the selected private seed in
the public entry or assume that a partial ClientHello write completed.
`ClientReceiveBounds` derives receiving-input and transcript limits from the
typed honest flight and causal physical stream. Every remaining protected
wire suffix is bounded by the number of records left times 16645 bytes;
buffered input is a prefix of that suffix, even when reads coalesce records.
The receiving transcript is bounded by 33507 bytes. Its journal induction
derives the decoder/transcript part of `ClientReceiveJournal.scope`, leaving
the signature-profile obligations explicit.
`ClientHandshakeReplay.stream_actual` composes those bounds with the stream's
receiving-prefix receipt and Finished transcript room, so callers no longer
supply those three facts independently. It preserves actual status, physical
bytes, read cursor, write attempts and entropy.
`ClientFlightAuthentication` follows the actual Certificate, validated leaf,
CertificateVerify and its signed input through native receiving steps.
It derives the per-step signature scope from fresh authentication fields,
the honest flight and its public P256 leaf profile, including the 130-byte
signed-input and 72-byte signature bounds. Certificate rejection and signature
failure are not assumed away. `stream_actual` now composes this provenance
proof instead of requiring a signature-scope premise for every local step.
The profile concerns the leaf key and CertificateVerify, not issuer algorithms.
`ClientFlightAuthentication.completion` packages the derived scope, native
receiving-prefix witness and Finished transcript room. The
`ClientHandshakeReplay.pending_stream_actual` entry now composes these facts
through both handshake-key installations, including fuel exhaustion before
either installation. It derives the initial receiving stream state from the
honest hello transcript and preserves authentication provenance through the
installation steps, rather than requiring a receiving-prefix witness or
per-step numeric/signature scopes from its caller.
`honest_stream_actual` propagates this result through X25519 derivation.
`hello_stream_actual` starts before ServerHello reception and derives all
protected-flight read-causality obligations from a single physical-input
prefix of the honest ServerHello and protected flight. It preserves rejection,
exhaustion and incomplete physical input; it does not assume that the full
flight arrived. `ClientFlightStream.journal_causal` and `causal_suffix` justify
the per-step and sliced-journal obligations from that physical prefix.
`ClientReceiveJournal.scope_networks` now derives whole-message checks on the
receiving prefix from decoder scope and the native prefix receipt. The frame
and completion proofs need only that prefix, so all `ClientHandshakeReplay`
correspondence theorems have dropped the redundant whole-journal premise.
`ClientHelloSendReplay` derives the public startup/ClientHello prefix from the
native initial workflow. It retains all startup entropy calls, fuel exhaustion,
invalid public metadata and partial physical ClientHello writes. A complete
write yields the exact remaining fuel, fresh public receiving entry and native
continuation after the silent drain; removing startup preserves both physical
byte logs. Its current interface takes a matching serialized ClientHello and
a local write policy, rather than assuming a whole-execution correspondence.
`ClientHelloTranscript` computes the initial receiving transcript from the
completed public ClientHello record bytes. The send receipt exposes that
equality and the corresponding public receiving entry directly; no native
transcript witness or private startup field is needed to construct the entry.
`PairedHandshakeFrontend.observe_prefix` retains stopped prefixes verbatim
and resumes complete ClientHello output with that public entry, the exact
remaining fuel and the next write index. `prefix_entry` connects the resumed
plan to the actual post-send continuation. This does not yet discharge the
whole native continuation's policy and honest-peer premises.
`ClientEmptyServerReplay` handles the no-server-bytes branch: the public
observer exhausts its read fuel without changing either physical byte log,
independently of both traffic keys. The native theorem derives the empty-read
policy from the actual physical journal and proves the same exhaustion,
output silence and unchanged entropy. Its ServerHello profile argument is
only a proof witness for prefix classification; no ServerHello arrival,
server secret or successful DH exchange is assumed.
Its `initial_actual` theorem composes this replay from the native connection
entry, including connection failure, startup rejection, partial ClientHello
output and a completed send followed by exhausted reads. It identifies the
outer connection status, both physical byte logs and the complete final RNG
history with the computed terminal prefix. `empty_suffix` derives empty-input
alignment after removing startup and send/drain steps.
`ClientServerHelloStopReplay` extends this to nonempty partial ServerHello
output. A causal public reader cannot finish a strict prefix of the expected
record, so reception exhausts without using either traffic key. Its general
`actual` theorem also covers public ServerHello rejection, without a successful
DH premise. `initial_actual` composes the strict-prefix case from connection
entry and preserves the exact outer status, physical logs and startup entropy,
using local ClientHello-write and ServerHello-read policies. Startup receipts
now expose the native configuration, offered suites, absent ServerHello and
read alignment needed for this composition.

The module constructs a sequential entropy program for startup followed by
the public client observer. Native executions in the strict-prefix case execute
that program on precisely their recorded startup draws; no whole-tree
admissibility premise or selected native witness is used. Its distribution has
mass one and refines the ideal source under the local per-call randomness law.
The distribution construction is total for arbitrary supplied server bytes,
but native correspondence is established here only for strict ServerHello
prefixes. It is not yet a joint client/server endpoint distribution theorem.
`ClientHelloOnlyReplay` proves key independence when the server sends exactly
ServerHello and no protected flight, including exhaustion during derivation
or installation. Together with strict-prefix exhaustion, it constructs a
stopped paired stage for every unprotected ServerHello prefix.
`ClientPublicPrefix` computes the client startup/ClientHello result from the
public X25519 share and auxiliary samples, with no private exponent input,
and proves agreement with the sampled connection prefix.
`PairedHandshakePreparation` combines that prefix with a server stage and
public-share-indexed client plans. The new `ProtectedPrefix` stage retains
stopped client prefixes while still observing protected server output; complete
client sends resume the public continuation. Erasing client observations
recovers the original server stage, preserving its transcript compatibility
and the existing paired cryptographic bound. These are public construction
and compatibility results; native full-flight and joint-distribution
correspondence still need to be discharged.
`ClientStartupReceiving` now connects a completed native ClientHello send to
the full ServerHello/protected-flight/Finished replay. Startup provenance
identifies the private X25519 exponent with the actual recorded entropy;
honest peer agreement and primitive correspondence derive both installed
handshake traffic secrets from that exponent and the public hello transcript.
No independent traffic-key equations are assumed. The result preserves the
native workflow status, physical sent/received bytes and unchanged suffix
entropy, including rejection, exhaustion and partial flight input. It still
requires the honest-flight profile and local read/write policies; it is not
yet the paired-endpoint distribution theorem.
`ClientStartupHandshake` composes this result from the actual initial
connection. Its startup sample is tied to the native first-step entropy
history, and uniqueness rules out substituting an unrelated exponent.
The constructed sequential client program derives its keys from that sample
and its transcript from the completed public ClientHello and ServerHello
fragment. It preserves connection/startup failures, partial writes, workflow
status and both physical logs. Its distribution has mass one and refines the
ideal RNG under the per-call law. Workflow success is deliberately not equated
with outer connection success, which also checks read-ahead and installed
application keys. The server bytes, honest-flight profile and local continuation
policies remain inputs; constructing and identifying the joint native endpoint
distribution remains separate work.
`PairedStartupReplay` identifies this sampled client observer with the
prefix-aware paired real experiment, using the same two handshake keys for
server output and client processing. For protected stages,
`prepared_transcript` derives equality of the schedule transcript and the
client's public-byte transcript from the two serializer contracts, rather than
assuming that equality. Unprotected stages use the established key-independent
replay. This is pointwise sample correspondence; it does not yet identify a
joint native endpoint entropy distribution with the paired mixture.
`PairedHandshakePlans` constructs the public-share-indexed client plans and
paired observer. Expected ServerHello packets and fragments come from the
realizing public serializer. For stopped server stages it derives the
unprotected-prefix condition, including partial ServerHello writes; for
protected stages it derives the common view and transcript. A fallback view
is used only when no ServerHello was produced. The constructed observer
satisfies paired-game compatibility, and its real output agrees with the
sampled full client replay under the local causal-reader contract.
`PairedHandshakeProgram` constructs a chronological paired entropy program:
startup, optional server refresh and signing, followed by the public client
continuation using the same two handshake keys as the server. Its distribution
equals the paired observation mixture under the per-call RNG law, has mass one,
and satisfies the paired cryptographic bound. Inconsistent synthetic outcomes
are represented explicitly by `None`; their probability is proved zero, not
discarded by conditioning. `EntropyObservation` supplies the generic
observation map preserving sequentiality, exact entropy traces and expectations.
The program executes on the canonical handshake receipt's exact draws.
Identifying both endpoint observations with the native paired journals still
requires the local transport and honest-flight correspondence; the program
bound alone is not yet that native endpoint theorem.
`PairedHandshakeNative` now identifies the constructed observer with both
native physical journals and the client workflow status whenever the server
does not reach the protected-flight stage. Its strict ServerHello-prefix
condition is derived from the chronological receipt and the actual public
write policy, rather than assumed. Native first-step entropy identifies the
client startup sample uniquely. The server/peer receipts also expose their
honest-flight input-prefix proof, and the sampled ServerHello receipt exposes
the native public view and transcript, for the remaining protected-stage
composition.
Its `protected` theorem now completes that stage: native server production
and honest-peer receipts derive the flight input prefix, public hello
transcript and both client traffic keys from the recorded startup sample.
`actual` combines all branches and returns a chronological result executing
the constructed paired program on exactly the native startup and server
entropy history. Under `local_policy` for that result, the observation equals
both physical journals and the client workflow status. That predicate contains
only callback-realization and per-operation transport contracts, not an
assumed whole-execution observation or probability equality. Outer connection
success, application data and server final status remain outside this result.
`ClientInitialReplay` now derives that serialized packet from the actual
startup draws and the public serializer, eliminating the packet-matching
premise. Its explicit entropy program performs every startup call even after
an earlier failure, performs none at zero fuel, and then executes the exact
ClientHello prefix controller. The actual native prefix executes this program
on its recorded startup entropy. The program's distribution equals the sampled
prefix distribution, has mass one, and refines the ideal source under the
per-call randomness law. `ClientStartupSampling.with_samples` supplies the
generic sequential startup program and its trace/expectation proofs. These
are prefix results, not a reconstruction of the entire paired endpoint tree.
`ClientConnectReplay` lifts this prefix to the actual connection-entry
contract, including connection failure with no entropy or physical bytes.
It derives the 20000-byte output and 16384-byte certificate-check capacities
from the native driver contract and preserves them under journal slicing.
Stopped prefixes agree with the outer connection status; a completed
ClientHello still returns a continuation, not a successful TLS connection.
Transport policies remain premises; this does
not construct the actual endpoint entropy tree or discharge the final paired
endpoint distribution theorem.
This does not yet identify the network input as an honest client's Finished
or prove its public probabilistic replay.
This is still a post-ServerHello prefix controller, not the complete
endpoint/controller correspondence or its joint DH/auxiliary-entropy law.
`WriteReplay.server_packets` separates these content proofs from the
per-operation public transport-policy relation. `couple` combines both with
the actual journal's ordering to establish the replay obligations used by
`server_journal`; bounded counts alone do not prove that transport-policy
relation.
This proves the real-Core schedule execution for those transcripts.
`Adaptive` instead constructs server Finished using the handshake key returned
by the relevant game, rather than fixing a real-world transcript in both games.
`Finished` supplies the exact Atlas calculation for that callback. The adaptive
driver's security composition is a theorem about its oracle program; relating
its complete execution and observation to the Pulse endpoints remains required.
`AdaptiveExecution.schedule` proves the deterministic adaptive portion from an
initialized honest-DH state, using the actual checked handlers and phased store
readiness. Its Finished transcript is computed from the server handshake output,
not supplied independently of the keys.
`AdaptiveDHExecution` composes that result with actual generation and
collision-safe combination, without losing probability mass. Its `security`
theorem bounds the explicit independent-seed observation distribution against
the output simulator. It still assumes the driver's hello/Finished callbacks
produce compatible transcripts for the generated peers, and retains all
context-specific cryptographic reduction assumptions. This is not yet a
probability law for the external RNG or the Pulse endpoint execution.

`CoreLink.concrete_completed` has explicit premises: the completed rows are
present, direct, SHA-256-tagged, and have the specified parent/transcript
layout; the stores are consistent and satisfy real-Core provenance; and the
dummy roots and accepted DH input have their specified values. The existing
`TLS.CoreProvenance.initialized`, direct-log, and store-invariant proofs explain
where these premises come from in the structured model. The bridge does not
assert that every Atlas state-machine trace already supplies those rows.

`Reachable.checkpoint_correspondence` requires state consistency, no key-update
events, a stored 32-byte shared secret, and present, bounded hello and
server-Finished checkpoints. Its `snapshot` premise reads those state fields;
it does not assume their key-derivation equations. The theorem derives these
equations from the legal-transition closure and lineage/invariant proofs.
The handshake-slot invariant now identifies the stored traffic secret as well
as its key and IV, matching the existing application-slot invariant.

The Pulse harness requires the hello and server-Finished digest buffers to be
the hashes of the supplied raw transcripts. It preserves those inputs and the
shared-secret buffer. Proving that an Atlas execution has assembled precisely
these raw transcript prefixes and selected the right mode/share handles is
still a separate obligation: the reachable-state theorem alone does not
construct a structured-Core history or compile a probabilistic execution.
The separate `Buffers.finished` harness calls `KeySchedule.finished_verify_data`
and `Serializer.Handshake.serialize_finished_handshake_poc`, preserving the
input key/hash buffers and relating the actual 36-byte output to
`Finished.result`. It works for every 256-bit supplied key, rather than only
the real schedule key. Its prefix digest remains an explicit input premise.
`Buffers.finished_transcript` removes that digest premise: it hashes the
actual prefix buffer, computes/serializes Finished, copies prefix and wire
bytes into the transcript buffer, and hashes that actual assembled buffer.
`Buffers.adaptive_no_psk` composes those operations with the actual handshake
and application derivations, establishing all seven output buffers against
`Finished.material`. No Finished digest or application transcript is supplied
independently of the derived server key. `AdaptiveExecution.finished_material`
identifies this material with the Core evaluator when their callbacks agree
for every 256-bit handshake output. These are implementation-call harnesses,
not proofs that the complete client/server drivers execute these traces.
`FinishedTransition` separately connects actual legal state-machine deltas:
it derives the server handshake secret from reachability and `TH_SH`, then
uses the Finished legality check to identify the appended message. For the
client receive transition, it also identifies the atomically installed server
application traffic material with `Finished.material`. This does not assume
Finished correctness as a separate premise. Reachable hello/mode provenance
and whole-driver entropy/observation refinement remain separate obligations.

The transcript adapter scans extension tag 41 (`pre_shared_key`) explicitly:
Atlas's generated extension enum represents it as an **unknown extension**,
not as a dedicated PSK constructor. It rejects selected-PSK messages rather
than inferring no-PSK from the absence of a named constructor. Its no-PSK
producer uses `Serializer.Handshake.poc_canonical_sh`, the same shape required
by the actual ServerHello serializer's contract. The general state-machine
ServerHello matching predicate does not by itself exclude unknown extensions;
carrying this implementation-specific shape through execution is still required.

## Representation bounds and trust boundary

For any chosen finite transcript bound `limit`, primitive agreement covers
hash inputs of at most `limit` bytes, extract inputs and expansion keys of at
most 32 bytes, labels of at most 249 bytes, and expansion contexts of at most
255 bytes. The correspondence theorem explicitly requires both raw transcripts
to fit `limit`. All schedule contexts are 32-byte digests. The model's
one-bit `ZeroSalt` sentinel decodes to Atlas's empty salt; its 256 zero-bit
dummy PSK and zero IKM encode exactly 32 zero bytes.

Atlas's crypto specifications are ghost functions, whereas the game takes
total functions. Finite tabulation bridges that distinction without an axiom
or a ghost-to-total cast. These tables are proof-only mathematical values:
**do not execute or extract them**. Unsupported algorithms and out-of-bound
inputs use a size-correct fallback in the total extension; no correspondence
or security claim is made for those cases.

The bridge modules are checked without admissions at rlimit 10. The existing
Atlas dependency setup scripts use `ADMIT=1` when generating EverParse and
hacl-pulse caches; restoring those dependencies is not a fresh verification
of their bodies. The [isolated crypto dependency audit](../dependencies/README.md)
now verifies the relevant hacl-pulse implementation/proof closure without
admitted SMT queries. Its explicit hardware/memory contracts remain trusted;
EverParse/ASN.1 are not included in that audit. Local Atlas crypto specifications,
key-schedule implementation, and bridge proofs are checked against the pinned
upstream contracts.

## Not yet an Atlas cryptographic security theorem

The structured `TLS.Security.bound` now supports both selected-PSK and no-PSK
transcripts. This bridge establishes exact real computations, not primitive
security assumptions or probability preservation. Remaining obligations include
carrying the verified wire-mode/share adapter and canonical ServerHello shape
through raw execution, raw-execution/checkpoint correspondence,
refinement of the actual RNG to the ideal entropy model, a probabilistic
execution/observation model, consistent
replacement of keys **and their uses**, and composition with the idealization
theorem. The total DH completion is exact for honestly generated X25519 peers;
arbitrary-peer rejection and actual RNG failure paths still require an
execution-level model rather than this total interface.

In particular, `TLS13.Crypto.Random.random_bytes` and its `TLS13.Crypto`
wrapper currently promise only buffer length, even when returning success.
A deterministic all-zero source satisfies that contract. The client startup
also draws a public random, an X25519 seed, a separate P256 seed, and optionally
a hybrid seed before combining their success flags. The two-seed Core theorem
is therefore not a model of that entire Pulse call. An explicit probabilistic
entropy/driver interpretation must account for these calls and their failure
paths; ordinary state reachability cannot supply this missing probability law.

PSK/0-RTT/resumption implementation correspondence, hybrid 64-byte shared
secrets, active authentication, record/channel security, and traffic-key/IV
consumers are outside this first bridge. The exposed-parent counterexample
and its negative regression remain in the structured proof directory.
