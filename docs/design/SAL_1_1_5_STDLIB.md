# SAL 1.1.5 — Standard Library v1 (Design)

Status: **Shipped** (SAL 1.1.5, Waves 0–4). This document records the boundary, the final module
inventory, the dependency policy, linking and the dev loop. The Wave 4A gate
(`crates/sal-cli/tests/s115_stdlib_flagship.rs`) runs one program over all 15 namespaces in the
Cranelift JIT and as a standalone LLVM `-O3` executable (§4).

## 1. Two halves: pure SAL and `sal-stdlib-ffi`

| | Pure SAL (`stdlib/**/*.sal`) | Hosted (`crates/sal-stdlib-ffi`) |
| :--- | :--- | :--- |
| What | Algorithms over `Bytes`, `String`, arrays, records | OS, IPC, clock, crypto primitives, TLS, `SQLite` |
| Namespace | `namespace stdlib` (`stdlib::bytes`, `stdlib::json`, …) | `sal_std_*` C-ABI exports |
| Verification | `law` tests, Lean 4 proofs of pure cores, every backend | Rust unit tests + SAL-level `law`/`test` through the externs |
| Targets | All (JIT, AOT, LLVM, WASM, emitters) | Native (JIT and linked objects) |

Rule: anything expressible in SAL is written in SAL. A function goes to Rust only when it needs
the host (syscalls, entropy, time), an audited primitive (ML-KEM, AES-GCM), or a vendored engine
(`SQLite`, `rustls`).

### The `sal_std_*` reservation

- An `extern function` whose name starts with `sal_std_` is accepted only inside
  `namespace stdlib` (and its children); user code cannot declare or shadow one (Wave 0A
  checker rule, like the existing `sal_rt_*` reservation).
- Each stdlib extern declares its *semantic* effects (`io`, `net`, `time`, `entropy`, …), not a
  blanket `ffi`, so effect checking stays meaningful at call sites; `Secret<Bytes>` may flow into
  `stdlib::crypto` externs and stays blocked from `io` / `log` / `net` / `hw` / `ffi`.
- The declaration is never trusted on its own (P0-1, `sal-core` `checker/ffi/std_policy.rs`):
  `sal_std_<subsystem>_*` must be an audited subsystem (`version`, `time`, `log`, `os`, `fs`,
  `ipc`, `proc`, `crypto`, `crypto_compat`, `http`, `sqlite`), sit in exactly its namespace
  (`sal_std_fs_*` only in `stdlib.fs`), and declare that subsystem's mandatory effects (`io`
  for fs/os/proc/sqlite/time, `log` for log, `io` + `net` for ipc/http except the in-memory
  header/message helpers and `*_open_count` probes). Only `sal_std_crypto_*` may take or
  return a `Secret<T>`.
- Source provenance (`sal-cli`): a file outside the `--stdlib` root may not add items to
  `namespace stdlib.*` while `--stdlib` is active, and may declare a `sal_std_*` extern only
  with the exact signature of the audited stdlib built into `sal` (so byte-identical copies of
  stdlib sources still work). The `sal_std_*` JIT exports are registered only for a module
  that declares such externs.
- Public SAL wrappers (`stdlib::fs::readFile`, …) are the API; the raw `sal_std_*` externs are an
  implementation detail and may change between minor versions. `sal_std_version()` (`10105`)
  lets a stdlib source tree reject a mismatched FFI build.

### Values across the boundary

- Scalars pass as `Int64` / `Bool` / `Float64`. Status codes are `Int32` from
  `sal_stdlib_ffi::handles` (`ERR_OK = 0` … `ERR_LIMIT = 11`, stable names via `error_name`).
- `String` / `Bytes` cross as runtime handles. `unsafe` in `sal-stdlib-ffi` is confined to
  `rt_bridge`, narrow POSIX/C-ABI shims (`flock`, `sigaction`, `clock_gettime`, `SyncSymbols`),
  and the `#[unsafe(no_mangle)]` export attributes. In `rt_bridge`, `read_sal_str` / `read_sal_bytes` copy a view (`sal_rt_*_data` + `sal_rt_*_len`) out at once;
  `make_sal_str` returns a fresh, **non-interned** string from `sal_rt_str_from_utf8_owned`
  (runtime data never enters the intern table, so it cannot grow without bound or alias), and
  `make_sal_bytes` uses `sal_rt_bytes_from_slice`.
- Results are owned by the SAL caller and released automatically at scope exit like any other
  `String` / `Bytes` local; the FFI never frees a handle it returned.
- Host resources (files, sockets, child processes, database connections, key rings) live in a
  `HandleTable<T>`: `Mutex<BTreeMap<i64, T>>`, handles start at `1`, increase monotonically and
  are **never reused**, so a stale or double close is always `ERR_INVALID_HANDLE` (no ABA). SAL
  wraps each in a linear `must record` (`FileLock`, `ChildProcess`, `Connection`, …) so the
  checker forces the close.
- The runtime is per-thread: a `sal_std_*` export may touch `String` / `Bytes` handles only on
  the calling thread. `HandleTable`s are process-wide and thread-safe.

### `Secret<Bytes>` zeroization flow

1. Key material produced in Rust (key generation, decapsulation, KDF output) is returned with
   `make_sal_secret_bytes`, which allocates the runtime buffer and marks it secret
   (`sal_rt_secret_scrub_bytes`) **before** SAL code sees the handle.
2. SAL types it `Secret<Bytes>`; the checker keeps it out of `io` / `log` / `net` / `hw` / `ffi`.
3. Passing it into a `stdlib::crypto` extern reads it with `read_sal_bytes` into a Rust buffer the
   subsystem zeroizes before returning (`zeroize` on drop).
4. The final release of the SAL handle (scope exit) zeroes the runtime copy.

## 2. Module inventory

**SAL 1.1.5 baseline:** 15 namespaces, 78 `.sal` files (13.2k lines), 398 public functions, 179
`test`s and 70 `law`s (`sal test --stdlib`), 165 `sal_std_*` externs (166 `stdlib_jit_symbols()`
including `sal_std_version`). As of SAL 1.1.6, every public non-`extern` stdlib function takes at
most 3 parameters by grouping multi-argument inputs into typed records (`AeadSealInput`,
`AeadOpenInput`, `SignRequest`, `VerifyEnvelopeRequest`, `SealInput`, `VerifyInput`,
`HttpRequestSpec`, `PostRequest`, `TlsServerConfig`, `HttpReply`, `ObjectEntry`, `LogEntry`,
`ProcessRunSpec`).

> **Post-1.1.5 delta:** The stdlib has since grown to **18 namespaces** and **95 `.sal` files**,
> adding pure `stdlib::audio`, `stdlib::gfx`, and `stdlib::math`, plus Wave 2A durable
> `stdlib::fs` (expanding `stdlib::fs` from 20 to **44 `sal_std_fs_*` externs** and bringing
> `stdlib_jit_symbols()` to **190 total symbols**).

| Wave | Module | Kind | Public fns | `sal_std_*` | Tests + laws | Highlights |
| :--- | :--- | :--- | ---: | ---: | ---: | :--- |
| 1 | `stdlib::bytes` | pure | 65 | – | 15 + 14 | `ByteWriter` / `ByteReader`, BE/LE ints, varints, length prefixes |
| 1 | `stdlib::utf8` | pure | 20 | – | 12 + 15 | validation, `decodeAt`, fallible `fromBytes`, code point encode / count |
| 1 | `stdlib::encoding` | pure | 14 | – | 13 + 11 | hex, base64 / base64url (padded and not), strict decode |
| 1 | `stdlib::hash` | pure | 29 | – | 10 + 8 | xxHash64, SipHash-2-4, CRC32, FNV-1a (non-cryptographic) |
| 1 | `stdlib::text` | pure | 44 | – | 36 + 12 | format / parse (`Int64`..`UInt128`, hex, `Bool`, `parseDecimal`), split, trim, case |
| 1 | `stdlib::json` | pure | 43 | – | 35 + 6 | strict RFC 8259 parser, `JsonDoc` builder, canonical / pretty output |
| 2 | `stdlib::time` | hosted | 18 | 3 | 11 + 4 | `Instant` / `Duration`, wall clock, RFC 3339 UTC |
| 2 | `stdlib::log` | hosted | 18 | 5 | 4 + 0 | text / JSON lines, level filter, test capture; refuses `Secret<T>` |
| 2 | `stdlib::os` | hosted | 12 | 12 | 6 + 0 | args, env, cwd, exit, stdio, pollable shutdown flag |
| 2 | `stdlib::fs` | hosted | 17 | 20 | 6 + 0 | atomic write-then-rename, `walkDir`, linear `FileLock` *(Wave 2A: 44 `sal_std_fs_*`)* |
| 2 | `stdlib::ipc` | hosted | 11 | 10 | 3 + 0 | Unix sockets: linear `UnixListener` / `UnixStream`, timeouts |
| 2 | `stdlib::proc` | hosted | 10 | 14 | 5 + 0 | deadlock-free `spawn` / `wait` / `runCapture`, linear `ChildProcess` |
| 3 | `stdlib::crypto` | hosted | 43 | 35 | 9 + 0 | ML-KEM-768/1024, X25519MLKEM768, ML-DSA-65/87, SLH-DSA-128s, SHA-3, SHAKE256, BLAKE3, ChaCha20-Poly1305 / AES-256-GCM, linear `EphemeralNonce` / `KeyRing`, sealed and signed envelopes |
| 3 | `stdlib::crypto::compat` | hosted | 9 | 11 | (in `crypto`) | Ed25519, P-256 sign / verify / ECDH, RSA-PSS verify, SHA-256; every call is rejected under `PostQuantumStrict` |
| 3 | `stdlib::http` | hosted | 17 | 26 | 5 + 0 | HTTP/1.1 client / server, PQ-first TLS 1.3 (`X25519MLKEM768`), `TlsInfo` |
| 3 | `stdlib::sqlite` | hosted | 28 | 29 | 9 + 0 | bundled `SQLite`, linear `Connection` / `Transaction`, typed `SqlValue` |

At the 1.1.5 baseline, `stdlib_jit_symbols()` exported 166 unique names (the 165 externs above
plus `sal_std_version`); after Wave 2A durable `stdlib::fs`, it exports **190** unique names, and
the flagship gate asserts uniqueness and coverage.

Each hosted subsystem lives in its own module of `sal-stdlib-ffi` and appends its exports to
`stdlib_jit_symbols()` (one `("sal_std_…", f as *const u8)` line per symbol), so Waves 2 and 3
never edit each other's files.
## 3. Dependency policy

- Zero AWS-LC, zero OpenSSL, no C crypto: `cargo tree -p sal-stdlib-ffi` must stay free of
  `aws-lc-*`, `openssl` / `openssl-sys`, `boring-sys` and `ring` (asserted by the flagship
  gate). `openssl-probe`, pulled in by `rustls-native-certs`, only locates the system CA files;
  it links no OpenSSL.
- Crypto: `libcrux-*` (formally verified ML-KEM, ML-DSA, X25519, SHA-3, ChaCha20-Poly1305),
  `slh-dsa`, `blake3`, `aes-gcm` (compat only), `zeroize`.
- TLS: `rustls` with SAL's own `CryptoProvider` built on the crates above (no default provider
  features).
- Database: `rusqlite` with `bundled` (no system `libsqlite3`).
- Each wave adds only the crates its subsystem needs, in that subsystem's commit; Wave 0 has no
  dependencies at all.

Pinned direct dependencies (`crates/sal-stdlib-ffi/Cargo.toml`):

| Area | Crates |
| :--- | :--- |
| OS / POSIX | `libc 0.2.191` |
| Post-quantum + symmetric | `libcrux-ml-kem 0.0.13`, `libcrux-ml-dsa 0.0.13`, `libcrux-ecdh 0.0.11`, `libcrux-sha3 0.0.13`, `libcrux-chacha20poly1305 0.0.12`, `slh-dsa 0.2.0`, `blake3 1.8.9`, `aes-gcm 0.11.1`, `sha2 0.11.3`, `hkdf 0.13.0`, `getrandom 0.4.3`, `zeroize 1.9.2` |
| Classical compat + certificates | `ed25519-dalek 3.0.0`, `p256 0.14.0`, `rsa 0.10.0` |
| HTTP + TLS 1.3 | `rustls 0.23.48` (`default-features = false`: no `aws-lc-rs`), `rustls-pki-types 1.16.0`, `rustls-webpki 0.103.17`, `rustls-native-certs 0.8.5`, `rustls-pemfile 2.2.0`, `httparse 1.10.1` |
| Storage | `rusqlite 0.43.0` (`bundled`) |

TLS 1.3 offers `TLS13_AES_256_GCM_SHA384`, `TLS13_CHACHA20_POLY1305_SHA256` and
`TLS13_AES_128_GCM_SHA256`; key exchange is `X25519MLKEM768` (required by `PostQuantumStrict`)
or `X25519` (`HybridPreferred` fallback). Certificate chains are still classical (Ed25519,
P-256, RSA): `TlsInfo.isPostQuantum` covers key establishment only.
## 4. Building and linking

- `sal-stdlib-ffi` builds as `rlib` + `staticlib`. The `sal` binary links the `rlib`; the JIT
  binds `stdlib_jit_symbols()` through `sal-native`'s extra-symbol hook
  (`register_extra_jit_symbols`, Wave 0A).
- `libsal_stdlib_ffi.a` leaves every `sal_rt_*` symbol undefined. Link order:
  `app.o [--link inputs] libsal_stdlib_ffi.a libsal_rt.a <system libs>`. Both archives bundle
  Rust `std`; the linker only pulls the archive members it needs, and the x86_64 Linux flagship
  links with no duplicate symbols (a combined archive stays the fallback for a platform linker
  that reports any).
- A Rust binary that keeps `stdlib_jit_symbols()` (the `sal` JIT, an integration test) must also
  link the `sal-native` runtime its exports call through `rt_bridge`; a test that touches only
  `sal_stdlib_ffi` references `sal_codegen::runtime::runtime_symbols()` to keep it.
- `sal build` (native) stages `libsal_stdlib_ffi.a` next to the object when the module declares a
  `sal_std_*` extern (from beside the object, the `sal` executable, its `../lib`, or
  `$CARGO_TARGET_DIR` / `./target` `{release,debug}`), warns when none is found, and prints the
  extra link inputs. `--link <lib_or_path>` (repeatable) adds `-l<name>` or an existing archive /
  object; values that look like linker options are rejected.

Standalone executable (what the flagship gate does, x86_64 Linux):

```sh
cargo build -p sal-stdlib-ffi            # uplifts target/debug/libsal_stdlib_ffi.a (or --release)
sal build --release --stdlib=stdlib --entry flagshipMain flagship.sal -o flagship.o
# stages libsal_stdlib_ffi.a and libsal_rt.a next to flagship.o (CARGO_TARGET_DIR names the
# target dir with the sal-native rlib, else a prebuilt libsal_rt.a beside `sal` is copied)
cc main.c flagship.o libsal_stdlib_ffi.a libsal_rt.a -lpthread -ldl -lm -o flagship
```

`main.c` is a C `main` calling the exported `int64_t flagshipMain(void)`. With debug-profile
Rust archives the unstripped flagship executable is about 76 MB.

### Fixed by the Wave 4A gate

- `sal-cli` tests that call `sal_stdlib_ffi::stdlib_jit_symbols()` failed to link (`mold:
  undefined symbol: sal_rt_str_len`, ...): they now keep the `sal-native` runtime linked.
- `match` on a call result whose payload is a record holding `Secret<Bytes>` (for example
  `match sigKeygen(alg) case Ok(kp)`) failed `verify_mir_native` on the JIT (`sal run`),
  Cranelift AOT and LLVM (`secret local $rb.N is not dropped`). The release pass's payload
  bindings now verify, and a scrubbed aggregate is released through a `$sec` copy taken before
  its scrub `Drop` (which zeroes its handle words), so the secret buffer is no longer leaked.

## 5. `--stdlib` discovery

Every `sal` command except `fmt` accepts `--stdlib[=<dir>]`. A bare flag tries
`$SAL_STDLIB_DIR` (which must exist when set), `./stdlib`, `<exe_dir>/stdlib`, then
`<exe_dir>/../share/sal/stdlib`. Every regular `.sal` file under the root is added recursively in
sorted order, never through a symbolic link; files also named on the command line are kept once.
With `--stdlib`, the path list may be empty (`sal test --stdlib`).

## 6. Fast SAL-only dev loop

`bash burnin/stdlib_sal.sh` runs `sal check --stdlib` and `sal test --stdlib` over `stdlib/` with
a prebuilt `sal` (`$SAL_BIN`, else `${CARGO_TARGET_DIR:-target}/{debug,release}/sal`) and
prints the elapsed milliseconds. Cargo runs only when no `sal` exists yet (or with
`SAL_STDLIB_REBUILD=1`), so editing `.sal` files is a sub-second loop. Extra arguments go to
`sal test` (`--filter json`). With no stdlib sources yet it exits `0`.
