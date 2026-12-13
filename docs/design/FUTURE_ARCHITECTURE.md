<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Future architecture: cryptography, UI, and industrial HMI

> **Planned Design Notes (Not Yet Shipped).** This document captures architectural designs planned for **Phase 1.1–2** (`stdlib::crypto` and signed symbol packages) and **Phase 3** (UI and industrial HMI host integration). None of the planned library APIs below are shipped yet; see the **Live today** notes in each part and [Roadmap](../ROADMAP.md) for current scope.

---

## Part 1 — Post-quantum cryptography and `stdlib::crypto` (Phase 1.1–2)

### What is live today

`sal-core` already enforces the static language foundations that `stdlib::crypto` builds on:
- **`Secret<T>` flow restrictions:** rejects covered secret flows into `log`, `net`, `io`, `ffi`, and `hw` calls ([Language specification](../reference/SPEC.md)).
- **Linear `must` obligations:** enforces single-use consumption of `must record` values at compile time.
- **Formal models and checker oracle:** scrub-on-drop, `CryptoPolicy` non-downgrade, keyring rotation, and nonce linearity are verified in [CryptoSecret.lean](../../proofs/SAL/Phase1/CryptoSecret.lean), `models/sal_crypto_*.qnt` (policy, keyring, machine, invariants, types, and 3 planted bug models: [sal_crypto_downgrade_bug.qnt](../../models/sal_crypto_downgrade_bug.qnt), [sal_crypto_keyring_bug.qnt](../../models/sal_crypto_keyring_bug.qnt), [sal_crypto_nonce_bug.qnt](../../models/sal_crypto_nonce_bug.qnt)), and [lean_checker_oracle.rs](../../crates/sal-burnin/tests/lean_checker_oracle.rs).

### Provider boundary and default algorithms (planned)

SAL programs will call `stdlib::crypto`, which delegates to one internal `CryptoProvider` trait so implementations swap cleanly without changing source or contracts. No default path may require a commercial library, cloud KMS, account, or network service; AWS-LC and OpenSSL are excluded as required dependencies ([Design philosophy](../explanation/PHILOSOPHY.md)).

| Purpose | Planned algorithms | Planned default backing |
| --- | --- | --- |
| Key encapsulation | ML-KEM-768, ML-KEM-1024 (FIPS 203) | `libcrux` |
| Signatures | ML-DSA-65, ML-DSA-87 (FIPS 204) | `libcrux` |
| Hash-based signatures | SLH-DSA (FIPS 205) | Pure-Rust crate (audit required) |
| Hybrid classical half | X25519 | `libcrux` |
| Hashes and XOF | SHA-3, SHAKE256 | `libcrux` |
| Fast content hashing | BLAKE3 | Pure-Rust crate (audit required) |
| Authenticated encryption | ChaCha20-Poly1305 / AES-256-GCM | `libcrux` / pure-Rust crate (audit required) |
| Transport | TLS 1.3 preferring `X25519MLKEM768` | `rustls` configured with SAL's provider (never stock AWS-LC) |

`libcrux` ships open-source machine-checked proofs for parts of its code, though SAL's Lean proofs do not cover external crates; every dependency requires a pinned version and recorded audit/proof scope before Phase 1.1 ships.

### Policy, envelopes, and key lifecycle (planned)

| Policy | Key establishment | Classical-only peer | `stdlib::crypto::compat` |
| --- | --- | --- | --- |
| `PostQuantumStrict` (default) | Requires ML-KEM alone or in `X25519MLKEM768` | Fails closed | Rejected |
| `HybridPreferred` | Offers `X25519MLKEM768` first | Falls back to X25519 | Allowed |

- **Fail closed and report.** `PostQuantumStrict` never downgrades silently on unavailable algorithms, unknown identifiers, or classical-only peers. Established TLS sessions expose `TlsInfo.isPostQuantum` (covering key establishment, not peer certificate chains; whether `PostQuantumStrict` should also require PQ certificate chains remains an open Phase 1.1 question for public web interoperability).
- **Quarantined classical compatibility.** `stdlib::crypto::compat` isolates legacy interoperability (`Ed25519` sign/verify, `P-256` sign/verify/key agreement, `RSA-PSS` verify-only, `SHA-256` hash) under an explicit import rejected by `PostQuantumStrict`.

| Planned type | Design guarantee |
| --- | --- |
| `Secret<T>` volatile zeroization | Scrubs key material with volatile writes on every drop/exit path; targets that cannot prevent dead-store elimination reject the program. |
| `must record EphemeralNonce` | Linear single-use consumption by exactly one seal call (preventing reuse/drop; distinct bytes still rely on a sound RNG or persisted counter). |
| `KeyRing` | Atomic rotation: new operations see either the old or new active key; retired keys open old data until revoked and never seal new data. |
| `SealedEnvelope` | Binds algorithm, key ID, version, and caller context as AAD so tampering causes opening to fail. |
| `SignedEnvelope` | Signs payload, algorithm, key ID, and context together to prevent cross-context replay. |

### Crypto status by guarantee

| Capability | Status | Evidence or plan |
| --- | --- | --- |
| Reject covered `Secret<T>` flows to `log`, `net`, `io`, `ffi`, `hw` and enforce `must` linearity | Live | `sal-core` · [Language specification](../reference/SPEC.md) |
| Formal proofs & Quint models for `Secret` scrub, non-downgrade, `KeyRing`, and `EphemeralNonce` | Live | [CryptoSecret.lean](../../proofs/SAL/Phase1/CryptoSecret.lean) · [sal_crypto_policy.qnt](../../models/sal_crypto_policy.qnt) · [lean_checker_oracle.rs](../../crates/sal-burnin/tests/lean_checker_oracle.rs) |
| Runtime volatile zeroization, `stdlib::crypto`, envelopes, and PQ-first TLS | Phase 1.1 (planned) | [Roadmap](../ROADMAP.md) |
| Cryptographic `ContentKey` (BLAKE3/SHA3-256) and ML-DSA-65/SLH-DSA signed symbol packages | Phase 2 (planned) | [Symbol-store contract](../reference/SYMBOL_STORE_CONTRACT.md#signed-package-certificates-phase-2-planned) (current `sal-sace` `ContentKey` is a non-cryptographic cache key) |

---

## Part 2 — UI and industrial HMI host architecture (Phase 3)

### Current examples vs. planned UI boundary

The existing [examples/hmi_demo.sal](../../examples/hmi_demo.sal) and [examples/plc_interlock.sal](../../examples/plc_interlock.sal) illustrate **pure state-update and PLC scan functions only**—they do not use the planned `UiNode` or `DrawCmd` types described below.

The planned UI library keeps SAL's language, core runtime, and proofs domain-agnostic with no HTML, JSX, or CSS syntax. A pure deterministic SAL core computes typed `UiNode` trees and flat `DrawCmd` buffers over `TagFrame` snapshots and `UserGesture` events, while platform hosts own rendering, input, scheduling, and device I/O:

| Planned pure function | Responsibility |
| --- | --- |
| `update(edit state: AppState, action: Action)` | Apply a typed `Action` choice value deterministically. |
| `tick(edit state: AppState, elapsed: Millis)` | Step stored springs (preserving velocity on interruption) and tweens using explicit elapsed time. |
| `view(read state: AppState) returns UiNode` | Build a typed view tree from current state. |
| `renderCanvas(read state: AppState, read tags: TagFrame, edit draw: DrawBuf)` | Append immediate-mode `DrawCmd` entries into a caller-owned buffer. |

### UI primitives and platform hosts (planned)

| Component | Planned contract |
| --- | --- |
| Layout & controls | `Row`, `Col`, `Stack`, `Scroll` with typed spacing/alignment/growth; `Box`, `Text`, `Button`, `Input`, `Canvas`. |
| Typed styles | Typed color, radius, spacing, border, shadow, opacity, and font size with composable presets ([Apollo brand](../reference/BRAND.md)). |
| Browser & React host | Map controls to native DOM elements for keyboard/accessibility; read WASM `DrawBuf` via typed array view with WebGPU → WebGL2 → Canvas 2D fallback; mount via `SalMount` / `SalHmiCanvas` forwarding typed `onAction`. |
| Mobile & desktop hosts | Project `UiNode` onto SwiftUI or Jetpack Compose; render `DrawCmd` via Metal, Vulkan, wgpu, or a software rasterizer. |

### Industrial HMI deployment discipline (planned)

1. **Offline-verified PQ bundle.** Publish the compiled WASM screen and a static manifest enumerating readable tags and allowable `PlcCommand` variants. Sign the WASM bytes and manifest hash together with **ML-DSA-65 or SLH-DSA** per `CryptoPolicy::PostQuantumStrict`, verify the bundle offline before loading, and instantiate with explicit host imports only.
2. **Bounded, zero-alloc display contract.** `renderHmi` executes within bounded scan time with zero per-frame allocation, reading a `TagFrame` snapshot, writing into caller-provided `DrawBuf`, and returning `Unit` with no command capability, ambient network, browser storage, or session credentials.
3. **Single-use operator intent.** The trusted host validates operator input and issues a linear `must record UserGesture`. `onClick` consumes it via `take` and may return `Option<PlcIntent>`; a trusted UI event is only a host signal, never an authorization grant.
4. **Backend and PLC command boundary.** The backend verifies the signed artifact and manifest, enforces operator RBAC and command allowlists, and delegates physical safety interlocks to the PLC.
5. **Deterministic replay.** Recording tag values, `Good`/`Stale`/`Faulted` quality flags, timestamps, and actions replays the exact `DrawCmd` stream through the pure SAL core (pixel output still depends on the host renderer configuration).

[Documentation hub](../README.md) · [Design philosophy](../explanation/PHILOSOPHY.md) · [Language specification](../reference/SPEC.md) · [Roadmap](../ROADMAP.md)
