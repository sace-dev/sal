<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Cryptography architecture

Look up how SAL's standard library will provide post-quantum cryptography without tying you to a commercial or cloud vendor.

> **Status: design, planned for Phase 1.1.** `stdlib::crypto`, `CryptoProvider`, `CryptoPolicy`, and the types on this page do not exist yet. Phase 0 (live) provides the `Secret<Value>` flow checks and `must record` linearity that the design builds on. See [Status by guarantee](#status-by-guarantee).

## Provider boundary

SAL programs call `stdlib::crypto`. The library calls one internal `CryptoProvider` trait, so an implementation can be replaced without changing a program's source or contracts.

- No default code path requires a commercial library, a cloud KMS, an account, or a network service.
- The boundary excludes AWS-LC and OpenSSL as required dependencies. See [explicit non-goals](../explanation/ARCHITECTURE_DECISIONS.md#explicit-non-goals-and-deferred-ideas).
- A third-party provider implements the same trait and is subject to the same policy checks.

## Default algorithms

| Purpose | Algorithms | Default implementation |
| --- | --- | --- |
| Key encapsulation | ML-KEM-768, ML-KEM-1024 (FIPS 203) | `libcrux` |
| Signatures | ML-DSA-65, ML-DSA-87 (FIPS 204) | `libcrux` |
| Hash-based signatures | SLH-DSA (FIPS 205) | Pure-Rust crate, audit required |
| Classical half of hybrid key exchange | X25519 | `libcrux` |
| Hashes and XOF | SHA-3, SHAKE256 | `libcrux` |
| Fast content hashing | BLAKE3 | Pure-Rust crate, audit required |
| Authenticated encryption | ChaCha20-Poly1305 | `libcrux` |
| Authenticated encryption | AES-256-GCM | Pure-Rust crate, audit required |
| Transport | TLS 1.3 preferring `X25519MLKEM768` | `rustls` with SAL's provider |

`libcrux` is open source and ships machine-checked proofs for parts of its code. The proof scope differs by algorithm and platform, and SAL's own Lean proofs do not cover it. Before Phase 1.1 ships, each dependency needs a pinned version and a recorded statement of what was verified or audited. A crate marked "audit required" is not selected until that record exists.

`rustls` must be configured with SAL's provider. Its stock cryptography backend is AWS-LC, which this boundary excludes.

## Policy

`CryptoPolicy` states what a connection or operation may negotiate.

| Policy | Key establishment | Classical-only peer | `compat` algorithms |
| --- | --- | --- | --- |
| `PostQuantumStrict` (default) | Requires ML-KEM, alone or in `X25519MLKEM768` | Fails the handshake | Rejected |
| `HybridPreferred` | Offers `X25519MLKEM768` first | Falls back to X25519 | Allowed |

- **Fail closed.** Under `PostQuantumStrict`, an unavailable algorithm, an unknown identifier, or a peer without ML-KEM returns an error. Nothing downgrades silently.
- **Report the outcome.** Every established TLS session exposes `TlsInfo.isPostQuantum`. Under `HybridPreferred`, read it before sending data that must stay confidential against a future quantum attacker.
- **Scope.** `isPostQuantum` describes key establishment only. It does not claim that the peer's certificate chain uses post-quantum signatures.

Open question for Phase 1.1: whether `PostQuantumStrict` also requires post-quantum certificate chains. Public web certificates mostly use classical signatures, so requiring them would reject most public servers.

## Type-level guarantees

| Type | Guarantee |
| --- | --- |
| `Secret<Value>` | Key material is zeroized with volatile writes when dropped, on every exit path. The optimizer may not remove the writes. A target that cannot promise this rejects the program. |
| `must record EphemeralNonce` | A nonce value is consumed by exactly one seal operation. Reusing or dropping it is a compile error. |
| `KeyRing` | Rotation is atomic. New operations see either the old active key or the new one. Retired keys can open old data until revoked and never seal new data. |
| `SealedEnvelope` | Ciphertext carries its algorithm, key identifier, and version, all bound as associated data (AAD) with the caller's context. Changing any of them makes opening fail. |
| `SignedEnvelope` | The signature covers the payload, algorithm, key identifier, and context, so a signature cannot be replayed in another context. |

Linearity stops a program from using one nonce value twice. It cannot prove that two values hold different bytes, so nonce generation still needs a sound random source or a persisted counter.

## Classical compatibility

`stdlib::crypto::compat` holds the algorithms needed to talk to existing systems:

| Algorithm | Operations |
| --- | --- |
| Ed25519 | Sign, verify |
| P-256 | Sign, verify, key agreement |
| RSA-PSS | Verify only |
| SHA-256 | Hash |

The module is a separate import, so classical use is visible in a symbol's references. `PostQuantumStrict` rejects every operation in it.

## Symbol packages and content keys (Phase 2)

Phase 2 distributes SAL packages as symbols addressed by cryptographic `ContentKey`s (BLAKE3 or SHA3-256) with signed certificates (ML-DSA-65 or SLH-DSA). The certificate fields and checks are part of the [SalStore v1 contract](SYMBOL_STORE_CONTRACT.md#signed-package-certificates-phase-2-planned).

> The Phase 0 `ContentKey` in `sal-sace` is a non-cryptographic cache key. Do not use it to establish trust.

## Status by guarantee

| Capability | Status | Evidence or plan |
| --- | --- | --- |
| Reject covered `Secret` flows to `log`, `net`, `io`, `ffi`, `hw` calls | Phase 0 (live) | [Language specification](SPEC.md) |
| Enforce `must record` linearity | Phase 0 (live) | [Language specification](SPEC.md) |
| Model `Secret` scrub-on-drop and `CryptoPolicy` non-downgrade in Quint and Lean | Phase 1.0 (planned) | [Roadmap](../ROADMAP.md) |
| Zeroization, `stdlib::crypto`, policy, envelopes, PQ-first TLS | Phase 1.1 (planned) | [Roadmap](../ROADMAP.md) |
| Signed symbol packages | Phase 2 (planned) | [Roadmap](../ROADMAP.md) |

[Documentation hub](../README.md) · [Symbol-store contract](SYMBOL_STORE_CONTRACT.md) · [Architecture decisions](../explanation/ARCHITECTURE_DECISIONS.md)
