# TLS key-schedule proofs

**This example originates in the Bertie project's Rocq/SSProve key-schedule
development.** It re-expresses that development in F* and completes the
structured model's real-to-ideal reduction. It is an application of the
SSProve library in the pinned `tools/ssprove-fstar` dependency, not part of the library itself.
All example modules use the `TLS.*` namespace.

## Connection to Bertie

The starting point was `../bertie/proofs/ssprove`, relative to this repository's
root, inspected at Bertie revision
`ef65f76b4f86e96b9c273628739686f5506873b1`. That development includes handwritten
Rocq key packages and security games, together with extracted key-schedule
adapters. The F* port is not a line-by-line translation or an API-compatible
replacement.

There are two related parts:

- **Source-correspondence models:** `TLS.Types`, `TLS.Dependencies`,
  `TLS.KeyPackage`, and `TLS.KeySchedule` retain the symbolic types, parent
  graph, serialization, store semantics, and extracted byte-valued adapters.
  Their correspondence lemmas preserve and document upstream limitations.
- **Structured security model:** `TLS.Handles`, `TLS.Core`, `TLS.Check`, and
  the reduction modules use non-erasing handles, actual-width secrets,
  PSK/DH registration, transcript checks, and stateful uniqueness logs.
  This is the model covered by the final security theorem.

The supplied Rocq development contains admitted or axiomatic games, hops,
and refinement obligations. They were **not** translated into F* assumptions
of the desired transitions. This example defines the missing games and proves
the reductions, mapping transformations, and simulator equivalence. Security
premises concern explicitly constructed primitive-game adversaries.
The [historical source correspondence](ORIGIN.md#bertie-correspondence-and-blockers)
records the upstream gaps and model differences.

The model also follows the key-schedule paper
([ePrint 2021/467](https://eprint.iacr.org/2021/467),
[published-paper PDF](https://static.siccegge.de/pdfs/BDEFKK22.pdf))
and [Hansen's thesis, Section 5.4](https://cmester0.github.io/Writing/thesis.pdf).
In particular, internal parent-secret reads are distinct from public output
retrieval. The retained [`TLS.Exposure`](TLS.Exposure.fst) counterexample shows
why exposing a parent secret is incompatible with independently randomizing
its deterministically derived child.

## Start here

| File | Role |
| --- | --- |
| [`TLS.Security.fst`](TLS.Security.fst) | Final theorem, `bound`: checked real game to independent ideal functionality. |
| [`TLS.RealEndpoint.fst`](TLS.RealEndpoint.fst) | Quantitative composition of the cryptographic reduction chain. |
| [`TLS.OutputEquivalence.fst`](TLS.OutputEquivalence.fst) | Perfect adaptive equivalence of the canonical endpoint and independent functionality. |
| [`TLS.Core.fst`](TLS.Core.fst), [`TLS.Check.fst`](TLS.Check.fst) | Key-schedule operations and binder/share/resumption checks. |
| [`TLS.OutputFunctionality.fst`](TLS.OutputFunctionality.fst) | Original-handle output service that independently samples honest keys. |
| [`TLS.OutputSimulator.fst`](TLS.OutputSimulator.fst) | Explicit simulator; its output-read interface permits binders only. |
| [`TLS.PrimitiveGames.fst`](TLS.PrimitiveGames.fst) | Executable primitive experiments underlying the security premises. |

For an adaptive adversary making at most `q` calls and canonical cap `L >= 2q`,
`TLS.Security.bound` proves:

```text
Adv(checked_real, independent_ideal_with_restricted_simulator)
  <= preprocessing_collision_cost
     + entry_hash + SODH
     + (L+1) * (3 XTR + 5 XPD + 10 hash_collision)
     + endpoint_hash + early_salt_preimage + output_preimage.
```

The original resumption-level cap and canonical cap are separate parameters.
This conservative bound is not a claim of the paper's tight bound.
[`ORIGIN.md`](ORIGIN.md#exact-security-statements) documents the
individual reductions and exact game statements.

## Scope and limitations

`TLS.Check.transcript.mode` describes the selected PSK mode. With no selected
PSK, a checked derivation must descend from the unique zero-PSK early root for
the parsed hash algorithm. It does not read a binder. With a selected PSK, the
root must not be a no-PSK root and binder validation remains mandatory. Missing
or malformed mode information fails closed. Both modes retain the transcript
share checks for handshake/application outputs. The mapping-separation and
simulator proofs cover both branches; the no-PSK branch uses fixed-root equality
instead of binder uniqueness. Parsing mode selection from RFC wire bytes remains
a separate implementation-correspondence obligation.

The zero PSK is public, not an honest sampled secret. Security for no-PSK
handshake/application outputs comes from an honest key exchange, not from
idealizing early secrets. `tests/TLS.NoPSK.Tests.fst` exercises binder-free
traffic derivation, mode/algorithm/share mismatches, and the retained PSK checks.

This is a proof of the structured **TLS key-schedule model**, not the entire
TLS protocol, nor a refinement theorem for Bertie's Rust implementation.
Transcript parsing, DH operations, and cryptographic primitives are explicit
parameters. The [Atlas bridge](../bridge/README.md) proves bounded SHA-256
primitive and no-PSK key-schedule computation correspondence, including a Pulse
buffer-contract harness. It also supplies a conditional native paired-handshake
observation theorem for the supported SHA-256/X25519/P-256 profile, connecting
exact endpoint journals and chronological entropy to the paired security bound.
This does not establish arbitrary RFC-parser/full-protocol security or a
concrete HKDF/HMAC security instantiation.
The legacy source-correspondence adapters and the structured security model
remain distinct.

The proofs cover finite adaptive adversaries, aborts as missing probability
mass, and terminal wins. Honest output sampling belongs to the functionality;
the simulator cannot read non-binder output keys. No project-local axioms,
admissions, or lax checking are used.

## Build and regression checks

From the repository root:

```sh
./setup.sh
make test-key-schedule
make verify-key-schedule-bridge
```

Or, from this directory after setup:

```sh
make test
```

The dedicated build discovers these modules and the positive tests, supplies
the proof's F* include paths, and uses the F* nightly-2026-11-11 commit with a separate cache.
`scripts/setup-ssprove.sh` pins the library revision and accepts `SSPROVE_REPO`
for a local mirror. Before that revision is published, setup can use the sibling
`ssprove-fstar` checkout containing it. The dependency contributes only `src/`;
its historical TLS examples are not included. `ORIGIN.md` preserves the
pre-relocation proof inventory and its original paths for provenance.
`tests/negative/` contains expected-failure regressions for exposed-parent
secrecy, public internal-key access, and simulator non-binder output access.
The shared negative-test runner checks that each fails for the expected reason.
