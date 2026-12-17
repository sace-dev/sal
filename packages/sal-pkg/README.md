# `sal-pkg` — Pure-SAL Verified Package Manager & CLI

`packages/sal-pkg/` is a self-hosted, post-quantum-first package toolchain written entirely in SAL using `stdlib::*`. It unites symbol-level content addressing, post-quantum certificates, SQLite-backed persistence, and `PostQuantumStrict` registry transport into one standalone CLI and library.

## Architecture

| File(s) | Namespace | Responsibility |
| --- | --- | --- |
| `types.sal`, `manifest.sal`, `cert.sal`, `cert_json.sal` | `sal.pkg` | Canonical `sal.manifest.json` schema, BLAKE3 / SHA3-256 `ContentKey` hashing, `PostQuantumStrict` ML-DSA-65 & SLH-DSA-128s `PkgCertificate` signing, validation, and JSON serialization (`cert_json.sal`) |
| `store.sal`, `store_proj.sal` | `sal.pkg.store` | SQLite-backed `SalStore` (`trusted_signers`, `symbols`, `pins`), signer revocation, path-traversal guards, deterministic `.sal` namespace materialization (`store_proj.sal`) |
| `registry.sal`, `registry_codec.sal`, `registry_policy.sal` | `sal.pkg.registry` | Content-addressed registry client, JSON/key codecs (`registry_codec.sal`), URL/namespace/key policy guards (`registry_policy.sal`), and HTTP/PQ-HTTPS request handler enforcing `PostQuantumStrict` TLS 1.3 (`X25519MLKEM768`) with explicit loopback opt-in |
| `workflow.sal`, `cli_json.sal` | `sal.pkg.cli` | Fail-closed end-to-end workflows uniting signing, registry fetch, trust checks, SQLite storage, deterministic workspace dependency resolution, and JSON entry codecs (`cli_json.sal`) |
| `cli.sal` | `sal.pkg.cli` + `salPkgMain` / `main` | Standalone native CLI entry point parsing `stdlib::os::args()` and dispatching subcommands |
| `tests_cert.sal`, `tests_store.sal`, `tests_registry.sal`, `tests_cli.sal`, `tests_security.sal`, `tests_security_e2e.sal` | `sal.pkg*` | Unit, law, loopback HTTP & PQ-HTTPS (`X25519MLKEM768`), negative tampering/revocation, security hardening (`tests_security.sal`, `tests_security_e2e.sal`), and CLI subcommand tests |
## Workflow API (`sal.pkg.cli`)

- `initManifest(name, version, sourcePath) -> Result<String, PkgError>`: validates inputs and returns canonical `sal.manifest.json`.
- `packAndSignSymbol(entry, signingKey, opts) -> Result<SignedBundle, PkgError>`: enforces `CryptoPolicy::PostQuantumStrict`, computes the canonical BLAKE3 or SHA3-256 `ContentKey`, signs an ML-DSA-65 or SLH-DSA-128s `PkgCertificate`, and returns `entry` + `cert` + `certJson`.
- `verifyAndStoreSymbol(edit store, entry, cert, trustedSigner) -> Result<Unit, PkgError>`: verifies the PQ signature and recomputed `ContentKey` via `sal::pkg::verifySymbolCert` **before** inserting into `SalStore` (never writes unverified symbols).
- `installDependency(edit store, client, baseUrl, dep, outDir) -> Result<String, PkgError>` (plus non-blocking `installDependencyStart` / `installDependencyFinish` for single-process loopback servers):
  1. Looks up the active (non-revoked) trusted signer in `SalStore` first (fail-closed before any network I/O).
  2. Fetches the content-addressed bundle from the registry, enforcing `PostQuantumStrict` TLS (`X25519MLKEM768`) and constant-time `contentKey` matching.
  3. Parses and verifies the PQ certificate and recomputed `ContentKey` against the trusted signer.
  4. Persists the verified symbol in `SalStore`, pins the namespace, and materializes a deterministic `.sal` projection under `outDir`.
- `resolveWorkspaceDeps(edit store, manifest, outDir) -> Result<List<String>, PkgError>`: performs a two-pass atomic check verifying every declared dependency's active trusted signer, namespace pin, and stored symbol certificates before materializing any `.sal` file into `outDir`.

## Security Guarantees (Fail-Closed)

- **Post-Quantum Strict Signatures:** Only `CryptoPolicy::PostQuantumStrict` with `ML-DSA-65` or `SLH-DSA-128s` over `BLAKE3` or `SHA3-256` `ContentKey` digests is accepted.
- **No Unverified Storage:** Tampered bodies, mismatched `ContentKey`s, unknown signers, and invalid signatures are rejected before any SQLite insert or disk write.
- **Immediate Revocation Enforcement:** Once `sal::pkg::store::revokeSigner` marks a signer revoked, both `installDependency` and `resolveWorkspaceDeps` reject that signer with `PkgError::UntrustedSigner`.
- **Safe Projections:** Namespace names and output paths reject path traversal (`..`, slashes, control characters) and render deterministic, hash-stamped `.sal` files.

## CLI Subcommands

```sh
sal-pkg help
sal-pkg init <name> [version] [--out <path>]
sal-pkg check-manifest <manifest.json>
sal-pkg verify-cert <entry.json> <cert.json> <pubkey-hex>
sal-pkg store-list <store.db> <namespace>
sal-pkg materialize <store.db> <namespace> <out-dir>
```

### Exit Codes

- `0`: command succeeded.
- `1`: operational, validation, I/O, store, or cryptographic verification error (details written to `stderr`).
- `2`: missing or unknown CLI subcommand (usage written to `stderr`).

## Checking, Testing, and Building a Standalone Native Executable

```sh
# 1. Verify types, units, MVS, effects, and linear resources
sal check --stdlib packages/sal-pkg/

# 2. Run all package unit, law, PQ-HTTPS loopback, and CLI tests
sal test --stdlib --filter sal::pkg packages/sal-pkg/

# 3. Build a standalone native object (Cranelift AOT or LLVM --release -O3)
#    Note: SAL reserves bare C `main` in native objects, so AOT exports `salPkgMain`.
sal build --stdlib --entry salPkgMain packages/sal-pkg/ -o sal_pkg.o

# 4. Link with a 2-line C entry shim + staged runtime archives
cat <<'C' > sal_pkg_entry.c
#include <stdint.h>
extern int32_t salPkgMain(void);
int main(void) { return (int)salPkgMain(); }
C
cc sal_pkg_entry.c sal_pkg.o libsal_stdlib_ffi.a libsal_rt.a -lpthread -ldl -lm -o sal-pkg

# 5. Run the standalone native CLI binary
./sal-pkg help
./sal-pkg init demo-app 0.1.0 --out sal.manifest.json
./sal-pkg check-manifest sal.manifest.json
```
