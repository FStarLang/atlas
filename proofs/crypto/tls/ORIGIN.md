# ssprove-fstar

An incremental F* port of SSProve's probabilistic, stateful game-based reasoning.
**This is a verified partial SSProve port, including CPA/CCA constructions and
a real-to-ideal security proof for the structured TLS key-schedule model.**
It is not a full TLS protocol proof or a refinement proof for Bertie's Rust implementation.

## Repository layout

- `src/`: reusable SSProve definitions and reasoning rules (`SSProve.*`).
- `examples/`: basic symmetric-encryption constructions.
- **[`examples/tls/`](examples/tls/README.md): TLS key-schedule model and proofs
  (`TLS.*`), with their own tests and a README explaining the connection to Bertie.**
- `tests/`: framework and basic-construction regression proofs.

The TLS theorem's entry point is
[`TLS.Security.bound`](examples/tls/TLS.Security.fst).

## Reproducible setup

```sh
./setup.sh
make test
```

The setup script installs **F* nightly-2026-11-11**, commit
`2e55dbb27490de187f639daccd757014fef42e67`, from
[FStar-nightly](https://github.com/FStarLang/FStar-nightly/releases/tag/nightly-2026-11-11).
The version and commit are pinned in `scripts/toolchain.sh`; platform-specific
archive SHA-256 digests are pinned in `setup.sh`. Downloads are checked before
extraction. The archive includes the solver and checked standard library.
Linux x86_64/aarch64 and Intel macOS binaries are supported by the setup script.
It installs only under the gitignored `tools/` directory, without modifying
global installations.

The build defaults to `tools/fstar/bin/fstar.exe`, not whatever is on `PATH`.
To reuse an existing installation, run
`make test FSTAR_EXE=/absolute/path/to/fstar.exe`; the wrapper checks that both
its version and commit match the pin. A different compiler is rejected.
`make clean && make test` rechecks every project module. `make verify` omits
only the expected-failure test.

## Verified results

| Module | Result |
| --- | --- |
| `SSProve.Distribution` | Finite rationally weighted subdistributions; bind laws, expectation/bind and map laws, probability bounds, monotonicity, linearity, support reasoning. |
| `SSProve.Finite` | Uniform sampling from any nonempty finite list, exact expectation formula, normalization, support, and finite-sum monotonicity/additivity. |
| `SSProve.Game` | Observational equivalence, advantage bounds, triangle and union bounds, coupling soundness, the identical-until-bad bound for a supplied joint distribution, averaging advantage bounds. |
| `SSProve.Relational` | Coupling bind, return, and consequence rules with proved marginal preservation. |
| `SSProve.Oracle` | Dependently typed imports, finite adaptive adversaries, private state passed through oracle calls, failure, probabilistic sampling, syntactic linking, and expectation-level soundness of bind and linking. |
| `SSProve.Heap` | Heterogeneous functional heaps, read-after-write, framing, invariant preservation, and disjoint-write commutation. |
| `SSProve.Package` | Initialized packages, disjoint-interface parallel composition with private-state frames, sequential-linking soundness, and an explicit contextual advantage reduction via `Oracle.link`. |
| `SSProve.Simulation` | Observational equivalence for arbitrary adaptive programs from per-call couplings preserving a state relation and equal responses. |
| `SSProve.Stopped` | Terminal wins in addition to aborts; bind, sampling, and linking laws that preserve immediate termination. |
| `SSProve.StoppedSimulation` | Adaptive observational equivalence from state-invariant couplings, including terminal wins and different state representations. |
| `SSProve.Context`, `SSProve.Projection` | Compilation of stateful reductions with private state and terminal outcomes; adaptive simulation under a proved state projection. |
| `SSProve.Access`, `SSProve.Function` | Adaptive simulation for statically restricted requests, observational linking composition, and pointwise congruence of explicit function abstractions without adding an extensionality axiom. |
| `SSProve.Hybrid` | Finite hybrid telescoping, range-sum monotonicity, and the number-of-hops times per-hop bound. |
| `SSProve.Word` | Arbitrary fixed-width bitstrings, XOR cancellation, normalized uniform sampling, and invariance of uniform sampling under XOR. |
| `SSProve.Examples.OTP` | Encryption correctness and perfect secrecy for every width and every observation; a perfect distinguisher when a one-bit key is reused. |
| `SSProve.Examples.CounterCPA` | Correctness and adaptive left-or-right CPA security of stateful counter/PRF encryption; a proved connection between the concrete encryption oracle and the PRF reduction. |
| `SSProve.Examples.EncryptThenMAC` | Correctness and an adaptive left-or-right CCA reduction for encrypt-then-MAC, allowing stateful probabilistic base encryption. |
| `SSProve.Examples.CounterCCA` | Composition of the concrete counter scheme with encrypt-then-MAC: correctness and CCA security from two PRF and two MAC bounds. |
| `TLS.Types` | Symbolic names and keys, encoding roundtrips, concrete-name correspondence, and the precise level-erasing handle conversion. |
| `TLS.Dependencies` | Parent-graph correspondence, paper-correct output names, output/internal separation, resumption-aware parent ranking, and injectivity of serialized procedure identifiers. |
| `TLS.KeyPackage` | Write-once key-store semantics, retagging lookup, frame proofs, and normalization of the 60-key symbolic sampler. |
| `TLS.KeySchedule` | Extracted label bytes and dispatch, tagged extract/expand adapters, primitive-error propagation, and expansion-handle correspondence. |
| `TLS.Derivation` | Typed symbolic XTR/XPD programs with explicit primitive parameters, parent/level-indexed imports, honest-key randomization, and PSK-specific level/context handling. |
| `TLS.Exposure` | A verified two-query attack against exposing a parent secret while replacing its derived secret with an independent uniform value. |
| `TLS.Interface` | A symbolic derivation/output adapter whose public retrieval accepts only the eight output names, with parent-name and extract-algorithm checks. It is not yet a full game with DH and PSK registration. |
| `TLS.Handles` | Structured public handles retaining parents, labels, arguments and resumption levels; symmetric DH share-pair identifiers, constructor injectivity, and a decreasing derivation rank for valid handles. |
| `TLS.Secrets`, `TLS.Store` | Normalized actual-width bitstring sampling, handle-indexed stores, length/tag checks, repeated-registration semantics, honest-value independence, and state frames. |
| `TLS.StoreInvariant` | Bidirectional canonical log/store correspondence, preservation by real and ideal registration, correctness of returned aliases, initialized dummy stores, and transfer of log uniqueness to dishonest stored keys. |
| `TLS.StoreShape` | Stored-key validity, widths and level bounds; preservation by real/ideal SET; algorithm preservation for fresh commits, including remapping. |
| `TLS.StoreMetadata`, `TLS.StateInvariant`, `TLS.CoreShape`, `TLS.QueryBound` | Source/canonical algorithm agreement including repeated SETs, functional source logs, whole-Core metadata preservation, and an adaptive canonical-level bound from the number of Core calls. |
| `TLS.StoreExtension`, `TLS.StateExtension`, `TLS.CoreAccess` | Write-once stored keys through every Core operation, persistent source-log records through SET, and availability of returned handles. |
| `TLS.Provenance`, `TLS.CoreProvenance` | Adaptive derivation provenance for every source-log entry, including aliases without their own key rows, before SODH/internal idealization; cached derived SETs agree with fresh computation. |
| `TLS.MappingCorrespondence` | Initial original/canonical state relation, translated-handle validity and bounds, and equality of derived values under corresponding parents. |
| `TLS.MappingSimulation` | Couplings of actual original/mapped output reads and DH share generation, including unknown-handle rejection, shared sampling, group checks, and exponent updates; not yet a simulation of every Core request. |
| `TLS.OnceMapping`, `TLS.RegistrationCollision` | Adaptive one-use mapping invariants and equality of original/canonical level-zero registration aborts. |
| `TLS.OnceRoots` | Every used one-use flag retains both a dishonest root and a positive-level source witness; actual Core calls preserve these witnesses, and root A/D logging agrees. |
| `TLS.MappingUpdate`, `TLS.MappingCommit` | Exact key/log update correspondence and mapping-relation preservation for fresh commits, canonical cache hits, and repeated mappings. |
| `TLS.MappingRegistration`, `TLS.MappingDH` | Complete actual Register and Combine call couplings, including shared PSK sampling, repeated and malformed registrations, collision aborts, absent exponents, group rejection, and unlimited dishonest DH mapping. |
| `TLS.MappingEvaluation`, `TLS.MappingDerivedStore`, `TLS.MappingDerived`, `TLS.MappingExtract`, `TLS.MappingExpand` | Actual extraction/expansion couplings, including crypto-history updates, raw/hashed contexts, absent parents, malformed handles, original-level rejection, and fresh/cached canonical derivations. |
| `TLS.MappingInvariant`, `TLS.MappingSupport`, `TLS.MappingCalls`, `TLS.MappingIntroduction` | Complete adaptive map-introduction equality for the checked real game, with query-indexed canonical bounds and structural preservation of provenance and one-use flags. |
| `TLS.MappingCost`, `TLS.CoreLimit` | Checking/mapping uses at most `2q` Core calls for `q` adversary calls; canonical caps at least `2q` are probability-equivalent, including arbitrary supplied handles and terminal wins. |
| `TLS.KeyCode`, `TLS.LogContext` | SET/GET oracle programs proved equivalent to the store; explicit private-key-table/shared-log decomposition, preserving adaptive execution and terminal wins. |
| `TLS.KeyState` | Correspondence between key programs and SET in the full TLS state, including fresh sampling and repeated registration. |
| `TLS.Log` | Stateful Q/UNQ, collision policies Z/A/D/R/F, dishonest-only remapping, one-use mapping flags, lookup laws, complete collision-witness search, and canonical dishonest-key uniqueness under D/R/F. |
| `TLS.Crypto`, `TLS.Components`, `TLS.Core` | Explicit cryptographic parameters and collision tracking, initialized dummy secrets, PSK/DH registration, structured derivations and real/output-ideal policies. Core alone omits front-end checks. |
| `TLS.Check`, `TLS.Structure` | Binder/share/resumption checks with explicit transcript-parser parameters; separation of all PSK/DH-to-output paths, including resumption cycles; unique sibling representatives. |
| `TLS.Mapping` | A private original-to-canonical handle adapter, composed after the front-end checks; separate original/canonical level bounds and an explicit canonical policy. |
| `TLS.PrimitiveGames` | Executable extract, expand, SODH and preimage experiments with restricted interfaces. Defining these games does not assert their security. |
| `TLS.CollisionReduction` | An explicit, bit-independent adversary and proved state correspondence reducing collision-guard changes in the checked TLS model to the crypto-evaluation collision game. |
| `TLS.CryptoPruning` | Adaptive observational and probability equivalence when discarding history for unmonitored primitive kinds; monitored collisions and repeated inputs are preserved. |
| `TLS.PrimitiveAccess`, `TLS.ExpandState` | Selected-level key isolation, private/remote state reconstruction, update correspondence, and exact initialization, including the PSK destination-level increment. |
| `TLS.ExpandSecurity` | An explicit bit-independent XPD reduction and a proved checked-TLS expansion hop, via private/remote SET simulations and adaptive Core correspondence. |
| `TLS.SplitState`, `TLS.SplitRemote` | Reusable private/shared store reconstruction and adaptive remote execution, including sampling, mappings, log updates, crypto history, and exact initialization. Used by both XPD and XTR. |
| `TLS.ExtractAccess`, `TLS.ExtractState`, `TLS.ExtractSecurity` | Selected-extraction isolation and an explicit bit-independent XTR reduction, with a proved checked-TLS extraction hop for ES, HS, and AS at arbitrary selected levels. |
| `TLS.SODHSecurity`, `TLS.SplitLocal` | An explicit bit-independent SODH reduction and checked-TLS hop, with privately simulated unrelated stores and remotely owned DH exponents, DH secrets, early salts, and handshake secrets. |
| `TLS.PreimageSecurity` | Explicit bit-independent preimage reductions for the early-salt sibling family's D/R policies and output D/F policies, with full adaptive checked-game probability correspondence. |
| `TLS.Policy`, `TLS.HybridSchedule`, `TLS.HybridPolicies`, `TLS.HybridGames`, `TLS.KeyIndependence` | Exact policy transport, an eight-phase resumption-aware schedule, and quantitative composition of the actual SODH/XTR/XPD reductions with explicit collision-guard costs. |
| `SSProve.Hoare`, `SSProve.QueryBound` | Compositional partial-correctness rules for stopped adaptive programs, access-restricted invariant rules, and query-indexed invariants through oracle linking. |
| `SSProve.Support`, `SSProve.IndexedSimulation` | Structural-support rules for product/shared-sample couplings and budget-indexed adaptive equivalence, including zero-weight branches. |
| `TLS.ReductionObservation`, `TLS.CoreSecurity` | Reusable observation transport and all four primitive reductions at the Core boundary, allowing the original checking/mapping context to remain outside the reduction. |
| `TLS.Codependence`, `TLS.GuardedDerivation` | Collision decomposition and injectivity of recorded, guarded dishonest derivations from unique dishonest parents. |
| `TLS.CryptoHistory`, `TLS.DerivationTrace`, `TLS.CoreTrace` | Adaptive history correctness/separation and proof that every derived source-log entry, including aliases, has its required primitive inputs recorded. |
| `TLS.DishonestUnique`, `TLS.GuardedEvaluation` | Adaptive dishonest-key uniqueness under D/R/F or Unlimited mapping, and exact guarded derivation semantics including aborts. |
| `TLS.DPattern`, `TLS.DPatternState`, `TLS.DPatternCalls`, `TLS.DPatternIntroduction` | Perfect adaptive A/Z-to-D transformation in the actual checked mapped games with hash/extract/expand guards. |
| `SSProve.InvariantEquivalence`, `TLS.DPatternReduction` | Same-state adaptive equivalence using structural support, and a real-to-D bound with five explicit primitive collision reductions. |
| `SSProve.Stopping`, `TLS.RPatternIntroduction`, `TLS.RealHybrid` | Adaptive stopping sandwiches, including missing mass, and composition from the checked real game through D/R preprocessing and the canonical SODH/XTR/XPD chain. |
| `TLS.EndpointPolicies`, `TLS.EndpointReduction` | Exact endpoint/preimage policy correspondence, stopping on the complete early-salt sibling family, and explicit preimage reductions from R to D and output D to F. |
| `SSProve.NoWin`, `TLS.NoWins`, `TLS.RealEndpoint` | Win-free adaptive execution under non-R policies, resolution independence, and a composed checked-real to mapped canonical D/F/Z endpoint advantage bound. |
| `TLS.OutputUnique` | Adaptive F-policy output uniqueness for both honest and dishonest values; equal stored values imply equal canonical handles. |
| `TLS.OncePartition`, `TLS.OncePartitionState` | Adaptive one-use PSK source injectivity within each side of the level-zero boundary, including cached SETs and initial dummy keys. |
| `TLS.MappingSeparation`, `TLS.MappingCheckedSeparation` | Structural separation lemmas: binder labels distinguish root/resumed PSKs; unique binder values and transcript share checks distinguish protected output and resumption handles. |
| `SSProve.HoarePrefix`, `TLS.CoreSource` | Partial-correctness composition with unconstrained prefixes, and actual source-to-returned-alias logging for all successful Core constructors under arbitrary hybrid policies. |
| `TLS.LogExtension`, `TLS.DirectLogs`, `TLS.EndpointState`, `TLS.MappingHistory`, `TLS.MappingEndpointHistory` | Persistent source logs, unmapped-store identity logs, and write-once mapping history in actual adaptive endpoint executions. |
| `TLS.MappingDomain`, `TLS.MappingEvidence`, `TLS.MappingRead`, `TLS.MappingFront`, `TLS.MappingCheckedState` | Actual front-end binder/share checks establish persistent evidence for every mapped handle; new mapping entries correspond to actual constructor requests. |
| `TLS.MappingInjective`, `TLS.MappingOutputs` | Well-founded output-handle mapping injectivity in actual checked adaptive executions, and original-handle output-key uniqueness for both honesty flags. |
| `TLS.CoreWrites`, `TLS.MappingCoverage`, `TLS.OutputMappingExtension` | Precise Core write domains, private-only derivation reads, coverage of every stored canonical output by an original handle, and fresh/cached output-map extension. |
| `TLS.OutputFunctionality`, `TLS.OutputFunctionalityState`, `TLS.OutputSimulator` | Independent original-handle output sampling, adaptive output uniqueness, and an explicit simulator whose interface permits only binder reads. |
| `TLS.OutputLogRenaming`, `TLS.OutputStoreRenaming`, `TLS.OutputSimulatorState` | Output-log/query renaming, shared-randomness SET and GET couplings, and the initialized hidden-output simulator state relation. |
| `TLS.OutputPrivateSimulation`, `TLS.OutputSetSimulation`, `TLS.OutputBackendSimulation`, `TLS.OutputCoreSimulation` | Couplings for the actual simulator backend and whole Core operations under output-map alignment, including malformed-key rejection and structural-support transport. |
| `SSProve.CoupledExecution` | Constructive adaptive couplings with a separate structural-support preservation theorem, including zero-weight branches and terminal wins. |
| `TLS.OutputMapPreparation`, `TLS.OutputMappingAccess`, `TLS.OutputMappingPost`, `TLS.OutputMappedExecution`, `TLS.OutputMappedSimulation` | Actual mapping execution preserves the checked invariant and hidden-output relation under the returned mapping table, not just a temporary map. |
| `TLS.OutputReadSimulation`, `TLS.OutputCheckSimulation`, `TLS.OutputFrontSimulation` | Public retrieval, restricted binder retrieval, and actual front-end checks compose into a full per-request coupling. |
| `TLS.OutputIdealSemantics`, `TLS.OutputEquivalence` | Linkage to the restricted simulator interface and perfect canonical-endpoint/independent-functionality equivalence for arbitrary adaptive adversaries. |
| `TLS.Security` | Composed checked-real to independent-ideal key-schedule advantage bound, with only explicit primitive-game security premises. |

These are universally quantified proofs, not enumeration at a few small widths.
All delivered positive modules verify without project-local axioms, admissions,
lax checking, or SMT-query admission. The negative regressions intentionally try to prove false key-reuse and
exposed-parent security claims and construct forbidden public internal-key
and simulator non-binder output reads; all must fail. Positive regression proofs cover rational
sampling, heterogeneous heaps, parallel-state isolation, adaptive queries,
CCA replay/forgery handling, and Bertie operation traces and adapter edge cases.

The new structured model is separate from the legacy symbolic adapters. Its
secrets have 256/384/512 bits, not 60 symbolic values. Transcript parsing and DH
operations are explicit parameters; no RFC byte-parser or Rust implementation
refinement is claimed. `Check.observe`, rather than the unchecked `Core.observe`,
includes front-end checks. The core's label dispatch deliberately corrects EAM
and lowercase `resumption`; the legacy adapter remains unchanged.
DH inputs, including dummy `NoDH` values, are untagged; the dummy's hash
descriptor selects its zero-string length, not an extraction-algorithm tag.
This prevents DH remapping from introducing an incompatible algorithm tag.

### Exact security statements

`Game.gap_le p q epsilon` means both `p <= q + epsilon` and
`q <= p + epsilon`, equivalently `|p - q| <= epsilon`.
An observation's probability is its indicator's expectation. Missing mass from
`Abort` is not silently treated as a successful return of `false`.

**OTP:** `perfect_secrecy` equates the ciphertext distribution with uniform
sampling for any real-valued test. `left_right` specializes this to zero
distinguishing advantage for any two equal-length messages.

**Counter CPA:** encryption returns `(counter, message XOR F(key,counter))`
and increments its private counter. The adversary can adaptively choose the
next equal-width message pair from every previous answer and can use its own
randomness. `cpa_security` proves

```text
Adv_CPA(A) <= Adv_PRF(reduction(false,A)) + Adv_PRF(reduction(true,A)).
```

The ideal PRF is a lazy random function with a persistent table, **not** an
oracle that resamples repeated inputs. `ideal_reduction` maintains the
freshness invariant above the counter and proves that its answers hide the
selected plaintext. `real_game_equivalence` connects the real reduction to
the concrete stateful encryption game.

The counter uses mathematical natural numbers: no wraparound or state rollback
is modeled. This is a stateful, single-block scheme, not a proof for randomly
sampled nonces or an implementation of CTR over machine integers.

**Encrypt-then-MAC:** encryption and MAC keys are sampled independently.
The MAC is deterministic with canonical verification. The real MAC experiment
recomputes tags; the ideal experiment accepts only previously returned
ciphertext/tag pairs. Reductions have oracle access, not access to the MAC
key. The CCA game rejects every exact pair returned by its encryption oracle,
including on repeated challenge queries. Other queries are verified before
decryption. `ideal_mac_elimination` proves that all decryption queries in the
ideal hybrid return `None`; it does not assume this game hop.

`cca_security` proves

```text
Adv_CCA(A) <= Adv_MAC(R_left(A))
           + Adv_CPA(R_cpa(A))
           + Adv_MAC(R_right(A)).
```

The explicit adversaries are `mac_reduction` and `cpa_reduction`; the
experiments and their independent key distributions appear in the theorem.
The MAC premise is real/ideal unforgeability with verification queries.
It is **not** an assumption that the resulting encryption is already CCA
secure. No concrete PRF or MAC is asserted to be secure. The reduction from
PRF security to this MAC notion is not yet ported.

Messages in the generic encrypt-then-MAC theorem must be drawn from a
fixed-length message space, or its CPA premise must account for admissible
length leakage. The reductions apply even to subdistributions; to instantiate
a total encryption scheme, supply normalized key generation and lossless
encryption as well as correctness. No running-time or asymptotic
negligibility model is formalized yet.

**Counter CCA:** `CounterCCA.cca_security` instantiates the generic theorem with
counter/PRF encryption and proves the intervening CPA premise. Its bound is
`MAC_left + PRF_left + PRF_right + MAC_right`. The PRF premises name the
composed reductions `CounterCPA.reduction` applied to
`EncryptThenMAC.cpa_reduction`; they hold uniformly for the independently
sampled MAC key. MAC key generation must have mass one for this averaging
step. This is a scheme-level composition proof, not an assertion that any
particular implementation of a primitive satisfies its security premise.

**TLS collision hop:** `CollisionReduction.tls_collision_hop` bounds the
distinguishing advantage between two collision-guard policies by the advantage
of the same explicit `tls_adversary` against two crypto-evaluation games.
The reduction samples and maintains all private stores itself, delegates
hash/extract/expand evaluations, and preserves aborts and wins. Its proof
constructs the state projection and proves every call correspondence; it does
not assume the TLS game hop. The primitive oracle accepts tagged inputs to all
three public functions and guards collisions separately by function kind.
This proves the collision-instrumentation step, **not** the remaining
key-independence, remapping, or preimage reductions, nor the final TLS bound.

**TLS expansion hop:** `ExpandSecurity.tls_expand_hop` reduces the difference
between the two `ExpandReduction.hybrid_policy` games to the independently
defined `PrimitiveGames.xp_observe` experiment, with no advantage loss.
Both bits use the same explicit `ExpandReduction.adversary`. The selected
parent level is already ideal in both hybrids; the bit changes its sibling
children, at the next level for resumption PSKs. Other key slots remain private,
while the selected names' logs are shared. The proof covers arbitrary adaptive
adversaries, checked transcripts, repeated registrations, mappings, sampling,
aborts, terminal wins, and destination-level limits. Only hash collisions are
monitored in these hybrids; discarding other history is proved observationally
sound. This proves the selected-level XPD hop, not that the real TLS game has
already reached its required parent-randomized hybrid.

**TLS extraction hop:** `ExtractSecurity.tls_extract_hop` reduces the difference
between `ExtractReduction.hybrid_policy` games to `PrimitiveGames.xt_observe`,
with the same explicit `ExtractReduction.adversary` for both bits and no
advantage loss. The selected secret input is already ideal; the bit changes
the selected extraction output. The primitive owns that input/output level,
the public input store, and the relevant names' logs. All other key slots are
simulated privately. The proof covers arbitrary adaptive checked adversaries,
including resumption, dishonest registrations, repeated calls, mappings,
aborts, and terminal wins. These hybrids use DH-randomized HS extraction and
no crypto-collision guards, exactly as required by the XTR experiment.
The preceding transformations are composed with these hops by `RealHybrid`
and `RealEndpoint`; `OutputEquivalence` and `Security` connect their endpoint
to the independent ideal functionality.

**TLS SODH hop:** `SODHSecurity.tls_sodh_hop` reduces the change from real HS
extraction to sampling its output when the DH input is honest to
`PrimitiveGames.sodh_observe`, without advantage loss. The same
`SODHReduction.adversary` handles both bits, including adaptive DH generation,
combination, salt registration, extraction at every permitted level, and the
checked TLS front end. Its private state never obtains challenge exponents or
DH secrets. The hybrid fixes the primitive's R/D/Z log policies, unlimited dishonest DH
mapping, and unmapped salt/HS stores. `RealHybrid.real_sandwich` reaches those
log policies from the checked real game using the proved D/R transformations.

**TLS preimage hops:** `PreimageSecurity.tls_preimage_hop` applies to both
`EarlySalt` and `Outputs`, reducing their respective D/R and D/F log-policy
changes to `PrimitiveGames.pi_observe`. The selected parent and child stores
are already ideal. Hash collision checks remain active, and the same explicit
reduction is used for both policies. Keys above the primitive's level bound
remain private, so arbitrary public retrieval requests do not require an
unstated bound on adversary-supplied handles. The early-salt experiment covers
all siblings of ESALT, as in the paper. These hops do not establish the
preceding real-to-ideal transformations or the final endpoint equivalence.

**Composed key independence:** `KeyIndependence.canonical_key_independence`
telescopes the actual primitive reductions over every level from 0 through
`max_level`. The phase order is ES, ES's expansion family, BINDER, HS, HS's
expansion family, AS, AS's expansion family, then the next resumption PSK.
Every required input is proved ideal before its hop. Under uniform bounds,
`uniform_security` gives

```text
SODH + (max_level + 1) * (3 * XTR + 5 * XPD + 10 * hash_collision).
```

The additional collision terms explicitly insert and remove hash guards
around XPD hops; this is a conservative bound, not a claim of the paper's
tight bound. The starting game already has the canonical D/R/Z log policies
and PSK/DH mapping policies. It is not `Core.real_policy`. `RealEndpoint.bound`
connects the actual checked real game to this chain and both preimage steps.
`OutputEquivalence.endpoint` supplies mapping elimination and final
ideal-functionality equivalence; `Security.bound` composes the complete chain.

The SODH and HS-XTR games use unlimited dishonest DH mapping, as specified by
`Log` with superscript `Z` and infinity in Figures 8 and 7c. The infinity is
missing from plain-text extraction of the paper; the PDF figures were checked
directly. The canonical hybrid schedule retains this policy.

`checked_uniform_security` retains the transcript-checking front end.
`mapped_uniform_security` instead applies that front end before translating
handles, keeping original and canonical level limits separate. It does not
recheck canonical handles: for example, mapping can change a PSK's level, so
rechecking the original binder flag against its canonical parent would wrongly
reject an accepted request. Both corollaries use the same proved Core-level
composition; mapping introduction is established separately by
`MappingIntroduction.probability`.

**Adaptive mapping introduction:** `MappingIntroduction.probability` proves
equality between `Check.observe` under `Core.real_policy` and `Mapping.observe`
under `Mapping.canonical_policy`, for adversaries making at most `q` calls and
any canonical cap at least `2q`. The original level cap is independent.
The theorem preserves the caller's `on_win`, the checked public interface, and
adaptive registrations and derivations. Its coupled execution preserves
metadata, source-log provenance, and one-use flags structurally, rather than
trying to infer support from probability-equivalent marginals. This proves the
paper's Map-Intro step with an explicit conservative query-based canonical cap.

**Adaptive D-pattern introduction:** `DPatternIntroduction.probability` proves
perfect equality of the checked mapped A/Z and D/Z games when hash, extract,
and expand collisions abort. `DPatternReduction.checked_real_bound` combines
this equality with mapping introduction and five explicit primitive collision
games: introduce hash, extract, and expand guards, then remove the expand and
extract guards. The bound is the sum of those five advantages; the endpoint
retains the hash guard and has not introduced early-salt R wins.

The proof records derivation inputs for source-log aliases, proves guarded
co-dependence using unique dishonest parents, and retains both root and
positive-level witnesses for each used PSK mapping flag. The latter invariant
is restricted to actual Core access: arbitrary backend `Unique` requests can
overwrite witnesses and are not incorrectly covered.

**R stopping and endpoint reductions:** `RealHybrid.real_sandwich` connects
the actual checked real game to the two Win resolutions of the fully idealized
canonical chain. The mapped adversary is fixed across resolutions. The
stopping proof handles aborts as missing mass, rather than assuming equal
termination probabilities.

At that endpoint, `EndpointReduction.bound` inserts a hash guard, introduces
R on the complete early-salt sibling family, and applies the explicit
EarlySalt R-to-D and Outputs D-to-F preimage reductions. Introducing R on
the siblings matters: the central schedule uses R only on ESALT, whereas the
preimage primitive covers every ES child. `NoWins.core_probability` proves
that the resulting D/F/Z policy never emits a terminal Win, so both outer
resolutions agree.

`RealEndpoint.bound` therefore proves, for an adversary bounded by `q` calls
and a canonical cap `L >= 2q`,

```text
Adv(checked_real, mapped_canonical_D/F/Z_endpoint)
  <= preprocessing_collision_cost
     + entry_hash + SODH
     + (L+1) * (3 XTR + 5 XPD + 10 hash_collision)
     + endpoint_hash + early_salt_preimage + output_preimage.
```

Every premise is a bound on an explicitly constructed primitive-game
adversary, not an assumed TLS transition. This intermediate endpoint still has
a hash guard and the original-to-canonical mapping adapter. The perfect
equivalence below moves both into the explicit simulator.

**Output mapping injectivity:** `MappingOutputs.initialized` proves that every
successful state of an arbitrary adaptive checked mapped execution has injective
output mappings (also BIND and RM). `MappingOutputs.unique` then proves that equal
retrieved values at the same output name imply equal original handles, for honest
and dishonest keys alike. This is stronger than canonical output-value uniqueness.

The proof establishes persistent mapping history and actual binder/share-check
evidence first. A well-founded induction on original resumption level and
derivation phase then separates PSKs, ES, BIND, BINDER, and protected outputs.
Binder checks precede even early traffic outputs in this induction; resumed PSKs
recurse to an RM handle at a strictly smaller level. No mapping-injectivity
premise is assumed for initialized execution.

`OutputFunctionality` supplies the independent original-handle key service:
honest creation accepts no chosen value, and fresh honest keys are uniform before
the F-pattern uniqueness check. Its simulator interface permits sampling,
supplying dishonest keys, and reading binders, but not reading other output keys.
`OutputSimulator` retains internal canonical computations and hash guards while
outsourcing output creation to that service. `CoreWrites.no_output_reads` proves
that actual Core derivations cannot read outputs as parents.

`OutputMappingExtension` proves that cached canonical outputs already have their
original mapping, and that fresh output-map extensions remain injective.
`OutputLogRenaming` and `OutputStoreRenaming` prove the individual log, SET,
and GET correspondences, including shared sampling and aborts. These local
couplings have now been lifted through the actual private backend, output SETs,
and whole Core operations under an aligned output map. Their constructive
support-transport proofs do not infer structural support from
probability-equivalent marginals.

`OutputMappingPost` proves that successful mapping execution agrees with the
temporary map on every output handle. `OutputMappedSimulation` consequently
preserves the hidden-output relation under the actual returned map.
`OutputReadSimulation` covers absent mappings/keys, public reads, and the
simulator's binder-only reads. `OutputCheckSimulation` derives approval from
the actual binder/share/resumption checks; `OutputFrontSimulation` composes
these checks with the mapped calls.

**Final real-to-ideal theorem:** `OutputEquivalence.endpoint` proves perfect
output-probability equality between the mapped canonical endpoint and
`OutputSimulator.observe`, for arbitrary finite adaptive adversaries.
`OutputIdealSemantics` connects this execution to the actual independent
functionality through its restricted simulator interface. No per-call
simulation or endpoint-equivalence premise is assumed.

`Security.bound` therefore proves the same quantitative bound above with
`independent_ideal_with_restricted_simulator` in place of
`mapped_canonical_D/F/Z_endpoint`. Its left game is exactly
`Check.observe p parse dh Core.real_policy false original_limit adversary on_win`;
its right game is exactly
`OutputSimulator.observe p dh original_limit canonical_limit parse adversary on_win`.
The original level cap is independent of the canonical cap `L >= 2q`.
Honest output values are sampled by the functionality, not chosen or read by
the simulator (except for the explicitly permitted binder reads).
The exposure counterexample remains valid for the different, overexposed model.

## Correspondence with the source projects

The source revisions inspected for this port are:

* Rocq SSProve: `9a37fe0ab79d041f8d835e6cf18e37614b16a791`.
* Bertie: `ef65f76b4f86e96b9c273628739686f5506873b1`.

The closest source modules are `Crypt/package/pkg_core_definition.v`,
`pkg_semantics.v`, `pkg_composition.v`, `pkg_advantage.v`, `pkg_rhl.v`,
and `Crypt/examples/OTP.v` and `MACCCA.v`. The F* code re-expresses the
mathematics and selected rules; it is not an API-compatible line-by-line
translation. Original SSProve attribution is retained in `LICENSE`.

The main deliberate differences are:

* Probability is represented by finite binary sampling trees with rational
  branch weights and failure. Arbitrary finite cardinalities are supported;
  irrational weights and countably infinite distributions are not.
  `Finite.uniform` samples list positions, so repeated values retain their
  multiplicity. Structural support conservatively includes zero-weight branches.
* Interfaces use dependent request/response types rather than natural-number
  procedure identifiers and a closed universe of Rocq choice types.
* State is a typed handler parameter; heterogeneous heaps are total dependent
  functions. Parallel composition uses a disjoint sum of interfaces and a
  product of private states. This is not yet Rocq's full finite-map/location
  universe, nominal allocation system, or package algebra.
* Coupling soundness takes an explicit joint-distribution witness. Relational
  bind and state-invariant contextual simulation are proved, but the complete
  relational Hoare logic/tactic and coupling-construction automation is not ported.

## Mathematical references

Mike Rosulek, [The Joy of Cryptography](https://joyofcryptography.com/):
[one-time pads](https://joyofcryptography.com/otp/),
[CPA and nonce-based encryption](https://joyofcryptography.com/cpa/), and
[MACs and encrypt-then-MAC](https://joyofcryptography.com/cca/).
These are original formalizations of the mathematical constructions, not
reproductions of the book's text. The counter example follows the nonce-based
approach rather than the randomized-nonce construction of section 8.3.
The CCA theorem uses the left-or-right formulation, as in Rocq `MACCCA.v`,
rather than claiming the book's real-or-random ciphertext definition.

## Bertie correspondence and blockers

### An exposure-model obstruction

`TLS.Exposure.exposed_parent_attack` proves a necessary restriction on any
completed TLS secrecy theorem. For **any** deterministic derivation
`derive : word n -> word n`, any normalized parent-key distribution, and
`n > 0`, consider an adversary that reads a parent and its derived child and
checks `child = derive parent`. Its acceptance probabilities are:

```text
real (parent, derive parent):          1
ideal (parent, independent uniform):   2^(-n)
```

The proof uses the executable `Oracle.code` adversary and `Oracle.observe`
semantics, not just a numerical assertion. `Word.uniform_point` proves the
exact uniform-guessing probability. The resulting distinguishing gap is
`1 - 2^(-n)`, at least one half, regardless of the quality of the primitive.
For HKDF, the public derivation function fixes the label, transcript context,
algorithm, and output length.

This matters because `ExtraTypes.v`'s `O_star`, retained as
`TLS.Dependencies.source_output_names`, contains both ES and ESALT, and ESALT's
parent is ES. `Core.v` exports their `GET` procedures, whereas the ideal
`K_package` independently randomizes honest stored keys. The graph and export
facts are separately checked by `source_exports_parent_and_child`.

**Scope of the counterexample:** it proves the obstruction for this
parent/child projection with word-valued keys. It is not a formal refinement
of the entire incomplete Rocq `G_core`, and does not disprove an inequality
whose unspecified primitive advantages might themselves be large. It does
rule out claiming small real/independent-random advantage for that exposure
interface merely from ordinary hidden-key PRF security. The existing
60-element symbolic-key model is not silently equated with byte-valued HKDF.

The reference paper already supplies the relevant restriction; this is not an
obstruction to its stated security model. In the
[author-hosted ASIACRYPT version](https://static.siccegge.de/pdfs/BDEFKK22.pdf),
Section 1.2 explicitly excludes adversarial access to internal key values.
Sections 2.1 and 2.3 distinguish public handles from secret values and internal
package calls from exported oracles. Section 4.2, Figure 11 and Table 1 export
`GET` only for the eight output names:
`CET, EEM, BINDER, CHT, SHT, CAT, SAT, EAM`.
Neither ES nor ESALT is in that set.

The local Rocq `ExtraTypes.v:127-136` definition of `O_star` therefore does not
match the paper's output set. `Dependencies.output_names` now contains the
paper's eight outputs, and `source_output_names` preserves the old list solely
for source correspondence and the exposure regression.
The exposure result remains useful as a regression against that overexposed
interface. `TLS.Interface` separates internal requests from public output
retrieval at the type level; its adapter additionally rejects supplying a
wrongly named parent to an extraction/expansion call. This is a correction to
the copied interface, not an additional corruption/freshness model. It does
not change the old symbolic procedure interpreter. The separate structured
`TLS.Core` and `TLS.Check` now integrate non-erasing handles, actual-width
secrets, DH/PSK registration, transcript checks, and stateful uniqueness logs.
Their cryptographic reduction chain and independent ideal-functionality
equivalence are composed in `TLS.Security.bound`.

[Hansen's thesis](https://cmester0.github.io/Writing/thesis.pdf), Section 5.4,
Figures 5.1-5.3 and the core-package construction on pages 103-106, likewise
routes parent `GET` calls internally and uses `O_star` for the exposed outputs.
It refers to the original paper for the full model; those generic key-package
`GET` methods should not be read as all being externally available. The section
also explicitly introduces several game-hop lemmas without proof and describes
the instantiation result as partial. These sources identify the intended model,
but do not by themselves discharge the F* proof obligations; the new
structured-model proofs establish those game transitions independently.

### Remaining construction and refinement work

The available symbolic types, parent graph, procedure serialization, key-store
semantics, and XTR/XPD procedure bodies have been re-expressed in F*.
`TLS.KeySchedule` separately models the available byte-valued extracted
adapters. Its primitive functions are explicit parameters, not axioms or
claims about HKDF/HMAC security. There is no proved equivalence between the
symbolic key model and the byte-valued implementation.

Important source limitations are preserved, not repaired by silently changing
the theorem:

* `ExtraTypes.v` has only 60 symbolic keys, each an algorithm/name pair.
  Symbolic handles erase levels; the proved reverse roundtrip sets the level
  to zero. The name graph is cyclic through PSK and RM, so the name graph alone
  cannot justify a topological induction.
* The extracted `KEM` name maps to handwritten `DH`. This proves a name/graph
  correspondence, not equivalence of KEM and DH assumptions.
* Extracted labels map both EEM and EAM to the early-exporter label, and reject
  PSK. The symbolic XPD procedure nevertheless includes a PSK path. Both
  behaviors are retained and regression-checked, rather than inventing a
  missing implementation refinement.
* `KeyPackage` exposes the unresolved address mapping and uniqueness hook as
  parameters. Its hook can fail or sample, but it does not implement the
  separate stateful uniqueness-log package. XTR/XPD primitive and handle
  derivations likewise remain parameters; their tests check the procedure
  bodies, not cryptographic security.

An end-to-end TLS proof cannot be obtained by translating the supplied source
proofs alone. The following are missing definitions/proofs, not merely standard
cryptographic assumptions:

| Upstream location | Missing obligation |
| --- | --- |
| `handwritten/CoreTheorem.v:94-280` | Admitted games/reductions including `Gacr`, `R_cr`, `R_Z`, `R_D`, `R_xtr`, `R_xpd`, `R_pi`, and `Gxpd`; axiomatic `Gsodh`, `Gxtr`, `Gpi`, `Ai`, and `R_sodh`. |
| `handwritten/CoreTheorem.v:282-1379` | Admitted game hops `d2` through `d7` and supporting lemmas. The final `core_theorem` combines these obligations; its `Qed` does not discharge them. |
| `handwritten/BertieResult.v:411-429` | Missing handle/parent-index adapters, level/order bounds, heap/table mappings, and DH functions. |
| `handwritten/KeyPackages.v` | Unspecified `exists_h_star`/level machinery for the uniqueness log. |
| `handwritten/KeySchedulePackages.v` | Schedule package definitions are commented out rather than executable definitions. |
| `fextraction/Bertie_Tls13keyscheduler_Key_schedule.v` | Axiomatic crypto/map operations and admitted instance obligations; no completed implementation-to-symbolic refinement. |

These are not replaced with F* `assume` declarations or with the desired TLS
security result as a premise. Finite-sum monotonicity and hybrid telescoping
are proved independently, but are not advertised as a port of the missing
TLS game hops. The new structured model supplies executable primitive games,
the collision-instrumentation, selected-level XPD/XTR, global SODH, and preimage reductions.
The canonical key-independence chain now composes the actual reductions.
The D/R transformations, preimage endpoint transitions, and connection from
the actual checked real game are composed in `RealEndpoint.bound`.
`OutputEquivalence.endpoint` proves output mapping elimination and equivalence
to the independent functionality, using output-handle injectivity from actual
adaptive checked execution. `Security.bound` composes both results.
Concrete transcript-parser and implementation refinements remain absent.
The whole-execution bound proves that at most `q` Core calls leave stored
canonical keys at levels at most `q`, starting from the initial state.
`MappingCost.mapped` bounds checking/mapping overhead by `2q` Core calls for
`q` adversary calls, and `CoreLimit.mapped_probability` proves that any two
canonical caps at least `2q` are probability-equivalent. This does not equate
the original resumption-level limit with the canonical limit: a dishonest
application PSK can map to a higher-level resumption PSK.

`CoreProvenance.initialized` proves that every derived source-log entry in a
normal result of an adaptive Core execution contains the deterministic
extraction/expansion of its stored parents, with the corresponding honesty bit.
It covers arbitrary log patterns and mapping policies, but requires that only
level-zero PSKs may be idealized and that DH extraction randomization is off.
The invariant includes mapped aliases even when the source has no key row.
`Provenance.set_value` handles both fresh and repeated derived SETs.
`MappingCorrespondence.cached_value` connects that result to original parents:
when their mapped values agree, an already-cached canonical derivation has
exactly the newly computed original value. The initial mapping relation is
proved, and `MappingSimulation.get` and `generate` couple actual output reads
and DH share generation while preserving it. `MappingRegistration.call` and
`MappingDH.call` now do the same for every registration and combination branch.
`OnceMapping.initialized` establishes the adaptive one-use mapping invariant;
`RegistrationCollision.rejects_equally` uses it and root-log correspondence to
prove that canonical remapping cannot bypass an original level-zero A-pattern
abort. Value correspondence alone would not establish that fact.
`MappingExtract.call` and `MappingExpand.call` complete the remaining call
couplings. `MappingSupport` preserves the unary invariants on their actual
joint distributions, including zero-weight branches, and
`MappingIntroduction.probability` composes all calls into adaptive checked-game
equivalence.
These partial-correctness results do not assert losslessness or rule out terminal
wins.

The full SSProve API/tactic port, randomized-nonce CPA collision bounds, and
PRF-to-MAC reduction also remain outstanding. This repository does not claim
that these independent extensions are blocked by the missing Bertie proofs.

The trusted verification boundary includes F*, its standard library,
the SMT encoding (including real arithmetic), and Z3. The finite distribution
and game rules in this repository are proved on top of that boundary.