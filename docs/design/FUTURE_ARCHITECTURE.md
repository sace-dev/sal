<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Future architecture: cryptography, UI, and industrial HMI

> **Design notes: Part 1 & Phase 2 browser stack shipped; Phase 3 native/HMI hosts planned.** Part 1 (`stdlib::crypto`, `stdlib::crypto::compat`, and PQ-first TLS 1.3 in `stdlib::http`) **shipped in SAL 1.1.5**, and `packages/sal-pkg` **shipped** in Phase 2 (only the `sal-sace` wire remains Phase 2). The Phase 2 browser DOM/SPA & WebGPU/WebGL2 stack (`packages/sal-ui`, `packages/sal-web`, lazy WASM heap, and `sal build --target web`) **shipped** ([Phase 2 web & SPA plan](PHASE_2_WEB_SPA.md)); mobile/desktop (SwiftUI/Compose) and industrial HMI hosts in Part 2 remain **planned for Phase 3**. See the **Live today** notes in each part and the [Roadmap](../ROADMAP.md).

---

## Part 1 — Post-quantum cryptography and `stdlib::crypto` (shipped in 1.1.5; `sal-pkg` shipped, `sal-sace` wire Phase 2)

### What is live today

**Shipped in SAL 1.1.5** ([Stdlib v1 design](SAL_1_1_5_STDLIB.md)):
- **`stdlib::crypto`:** ML-KEM-768/1024 and `X25519MlKem768` KEMs, ML-DSA-65/87 and SLH-DSA-128s signatures, SHA3-256/512, SHAKE256, BLAKE3 (plain and keyed), ChaCha20-Poly1305 and AES-256-GCM, linear `must record EphemeralNonce` / `KeyRing` (rotate, retire, revoke fail-closed), `SealedEnvelope` / `SignedEnvelope`, and `CryptoPolicy::PostQuantumStrict` (default) / `HybridPreferred`. Key material crosses the FFI as `Secret<Bytes>`, marked for zeroization before SAL sees it.
- **`stdlib::crypto::compat`:** Ed25519, P-256 (sign, verify, ECDH), RSA-PSS verify and SHA-256, each returning `PolicyRejected` under `PostQuantumStrict`.
- **`stdlib::http` PQ-first TLS 1.3:** `rustls` with SAL's own `libcrux` `CryptoProvider` (no AWS-LC, no OpenSSL). `PostQuantumStrict` requires `X25519MLKEM768` and fails closed (`PolicyRejected`) against a classical-only server; `HybridPreferred` falls back to `X25519` and reports it. Every response and request carries `TlsInfo` (`isTls`, `isPostQuantum`, `negotiatedGroup`, `cipherSuite`).
- **Runtime volatile zeroization:** `Secret<T>` scrub-on-drop in native codegen (1.1.4).
- **End-to-end gate:** `crates/sal-cli/tests/s115_stdlib_flagship.rs` seals, rotates and revokes a `KeyRing`, signs with ML-DSA-65, rejects `compat::sha256` under `PostQuantumStrict`, and completes a loopback `X25519MLKEM768` exchange in the JIT and in a standalone LLVM `-O3` executable.

`sal-core` enforces the static language foundations that `stdlib::crypto` builds on:
- **`Secret<T>` flow restrictions:** rejects covered secret flows into `log`, `net`, `io`, `ffi`, and `hw` calls ([Language specification](../reference/SPEC.md)).
- **Linear `must` obligations:** enforces single-use consumption of `must record` values at compile time.
- **Formal models and checker oracle:** scrub-on-drop, `CryptoPolicy` non-downgrade, keyring rotation, and nonce linearity are verified in [CryptoSecret.lean](../../proofs/SAL/Phase1/CryptoSecret.lean), `models/sal_crypto_*.qnt` (policy, keyring, machine, invariants, types, and 3 planted bug models: [sal_crypto_downgrade_bug.qnt](../../models/sal_crypto_downgrade_bug.qnt), [sal_crypto_keyring_bug.qnt](../../models/sal_crypto_keyring_bug.qnt), [sal_crypto_nonce_bug.qnt](../../models/sal_crypto_nonce_bug.qnt)), and [lean_checker_oracle.rs](../../crates/sal-burnin/tests/lean_checker_oracle.rs).

### Provider boundary and default algorithms (shipped)

SAL programs call `stdlib::crypto`, whose `sal_std_crypto_*` exports delegate to one internal provider module so implementations swap cleanly without changing source or contracts. No default path may require a commercial library, cloud KMS, account, or network service; AWS-LC and OpenSSL are excluded as required dependencies ([Design philosophy](../explanation/PHILOSOPHY.md)).

| Purpose | Algorithms | Default backing (1.1.5) |
| --- | --- | --- |
| Key encapsulation | ML-KEM-768, ML-KEM-1024 (FIPS 203) | `libcrux` |
| Signatures | ML-DSA-65, ML-DSA-87 (FIPS 204) | `libcrux` |
| Hash-based signatures | SLH-DSA-128s (FIPS 205) | `slh-dsa` (pure Rust) |
| Hybrid classical half | X25519 | `libcrux` |
| Hashes and XOF | SHA-3, SHAKE256 | `libcrux` |
| Fast content hashing | BLAKE3 | `blake3` |
| Authenticated encryption | ChaCha20-Poly1305 / AES-256-GCM | `libcrux` / `aes-gcm` (pure Rust) |
| Transport | TLS 1.3 preferring `X25519MLKEM768` | `rustls` with SAL's `libcrux` provider (`default-features = false`, never AWS-LC) |

`libcrux` ships open-source machine-checked proofs for parts of its code, though SAL's Lean proofs do not cover external crates; every dependency is pinned in `crates/sal-stdlib-ffi/Cargo.toml` (table in the [Stdlib v1 design](SAL_1_1_5_STDLIB.md#3-dependency-policy)).

### Policy, envelopes, and key lifecycle (shipped)

| Policy | Key establishment | Classical-only peer | `stdlib::crypto::compat` |
| --- | --- | --- | --- |
| `PostQuantumStrict` (default) | Requires ML-KEM alone or in `X25519MLKEM768` | Fails closed | Rejected |
| `HybridPreferred` | Offers `X25519MLKEM768` first | Falls back to X25519 | Allowed |

- **Fail closed and report.** `PostQuantumStrict` never downgrades silently on unavailable algorithms, unknown identifiers, or classical-only peers. Established TLS sessions expose `TlsInfo.isPostQuantum` (covering key establishment, not peer certificate chains, which are still Ed25519 / P-256 / RSA; requiring PQ certificate chains under `PostQuantumStrict` remains open for public web interoperability).
- **Quarantined classical compatibility.** `stdlib::crypto::compat` isolates legacy interoperability (`Ed25519` sign/verify, `P-256` sign/verify/key agreement, `RSA-PSS` verify-only, `SHA-256` hash) in its own namespace; every call is rejected by `PostQuantumStrict`.

| Type | Design guarantee |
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
| Runtime volatile zeroization, `stdlib::crypto`, `stdlib::crypto::compat`, envelopes, and PQ-first TLS 1.3 (`X25519MLKEM768`) | Live (1.1.5) | [Stdlib v1 design](SAL_1_1_5_STDLIB.md) · `stdlib/crypto/tests*.sal` · `stdlib/http/tests.sal` · [s115_stdlib_flagship.rs](../../crates/sal-cli/tests/s115_stdlib_flagship.rs) |
| Cryptographic `ContentKey` (BLAKE3/SHA3-256) and ML-DSA-65/SLH-DSA signed symbol packages | Live in `packages/sal-pkg/`; `sal-sace` wire Phase 2 | [Symbol-store contract](../reference/SYMBOL_STORE_CONTRACT.md#signed-package-certificates) · [`packages/sal-pkg`](../../packages/sal-pkg/README.md) |

---

## Part 2 — UI and industrial HMI host architecture (browser stack shipped; native/HMI Phase 3)

> **Live today (Phase 2):** The platform-neutral `sal-ui/v1` protocol (`packages/sal-ui`), the keyed browser DOM host (`packages/sal-web/dom.mjs`) and WebGPU/WebGL2 shader islands (`packages/sal-web/gpu.mjs`), the lazy WASM heap, and `sal build --target web` are **shipped** ([Phase 2 web & SPA plan](PHASE_2_WEB_SPA.md)). The immediate-mode `DrawBuf` canvas pipeline, industrial HMI deployment hosts, and native mobile/desktop (SwiftUI/Compose) hosts below remain **planned for Phase 3**.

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
