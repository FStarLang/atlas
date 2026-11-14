# Admission-free crypto dependency audit

From the Atlas root:

```sh
make verify-key-schedule-dependencies -j3
```

This verifies the complete F* dependency closure of `Hacl.Hash.SHA2`,
`Hacl.HMAC`, `Hacl.HKDF`, `Hacl.Curve25519`, `Spec.HPKE.Correctness`,
`Spec.Ed25519.Order`, and `Spec.Group.ECDSA`, including imported implementations
whose interfaces hide their bodies. At hacl-pulse pin
`da2614194222fa1643973ba59df4db969ce525cd`, this is 122 checked source artifacts.
The SHA-256 dispatch includes its accelerated implementations, and the shared
HPKE specification brings in some additional algorithms.

The audit uses its own `_cache`, not the extraction cache populated by setup.
Only F*/Pulse library modules are marked already cached. `ADMIT` is forcibly
empty: in the upstream Makefile even `ADMIT=0` would enable admitted SMT
queries. No queries are skipped by this target.

## Remaining trusted boundary

Admission-free verification does **not** eliminate external contracts.
The audited closure contains 93 explicit `assume val` declarations in six
modules: `Hacl.Carry64`, `Hacl.Mem`, `Hacl.Vec128`, `Hacl.Vec256.Lane64`,
`Hacl.Vec256`, and `Hacl.X64`. These describe hardware operations, feature
detection, and memory-wiping/allocation helpers implemented outside F*.
Their C/intrinsic implementations, the compiler/runtime, and the F*/Pulse
libraries remain trusted. The audit does not establish a probabilistic
contract for the OS RNG.

This target does not audit EverParse/LowParse or ASN.1, and does not change
the normal setup scripts' extraction-oriented cache preparation. Their
existing trust boundary remains separate. It also does not prove cryptographic
hardness or primitive-game assumptions.
