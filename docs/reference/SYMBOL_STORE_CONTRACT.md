<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Symbol store and artifact contract

Normative boundary between SAL's compiler, SACE symbol storage, derived portability metadata, and authenticated proof artifacts. This specification clearly separates the **live contract** (`sal-core`, `sal-sace`, `sal-mir`, `sal-prove`) from **planned Phase 2 extensions**.

## Live `sal-sace` adapter (`SalAdapter`) and `SalStore` v1

`SalAdapter` ([crates/sal-sace/src/lib.rs](../../crates/sal-sace/src/lib.rs)) is a zero-sized, lock-free `Send + Sync` SACE `LanguageAdapter` (`SoundnessMode::StaticSound`).

- **Symbol IDs and containers.** Every SAL symbol is addressed as `sal:<namespace>:<qualified_name>`, where `<namespace>` is `type` (`unit`, `type_alias`, `record`, `must_record`, `choice`, `interface`), `value` (`fn`, `extern_fn`), `test`, or `law`, and `<qualified_name>` is `a::b::name` (or plain `name` at top level). Lexical imports use `sal:use:<path_meta>:<qualified_name>`, symbol-stored workspace manifests use `sal:manifest:<name>` ([crates/sal-sace/src/manifest.rs](../../crates/sal-sace/src/manifest.rs)), and containers use `ctr:<path_meta>` ([crates/sal-sace/src/import.rs](../../crates/sal-sace/src/import.rs)).
- **Visibility.** Stored as `"pub"` (default `public`) or `"private"`; `is_public` accepts `"pub"` / `"public"`.

| Operation | Surface | Role |
| --- | --- | --- |
| `import_source`, `import_map` | `SalAdapter` inherent | Zero-disk-I/O import of one or many `.sal` projections into a linked `Snapshot`. |
| `symbol_contracts` | `SalAdapter` inherent | Extract `SymbolContract` with derived `resource_facts`, `target_resource_facts`, and `target_compat` for every live symbol. |
| `validate_scoped` | `LanguageAdapter` | True `O(\|to_check\| + deg)` scoped parse and semantic check over a snapshot overlay. |
| `impacted`, `analyze_symbol` | `LanguageAdapter` | Exact reverse callers and outgoing `(DependencyEdge, Contract)` extraction. |
| `parse_symbol`, `project_container` | `LanguageAdapter` | Single-item parse/contract decode and deterministic container text projection. |
| `rename_symbol_body` | `LanguageAdapter` | Token-aware body identifier rename preserving comments and string literals. |
| `import_repo`, `import_files`, `parse_in_memory`, `classify_compat` | `LanguageAdapter` | Repository/file import, in-memory parse, and contract-hash compatibility classification. |

- **Validation cache and work-set planner** ([crates/sal-sace/src/cache.rs](../../crates/sal-sace/src/cache.rs)). `SalValidationCache` (`compute_key`, `validate_scoped_cached`, `stats`, `clear`) caches both `Ok(())` and `Err(Vec<Diagnostic>)` outcomes by `ContentKey`. `plan_work_set(old, new, edited)` plans `{edited}` for body-only edits and adds the transitive contract-exposed reverse-dependency closure whenever any symbol's live contract hash changes (including additions, deletions, and renames).

| Digest | Algorithm and inputs | Purpose |
| --- | --- | --- |
| `SymbolContract.hash` | SHA-256 over `"sal\0" \|\| surface` (64 hex chars; excludes body and derived facts) | Canonical semantic contract identity ([crates/sal-core/src/contract.rs](../../crates/sal-core/src/contract.rs)). |
| `ContentKey` | `SHA-256("SAL-SACE-KEY\0" \|\| symbol_id, body, contract_hash, sorted transitive contract-exposed callee hashes)` truncated to 128 bits (`[u64; 2]`) + 64-bit `SHA-256(body)` prefix (`body_hash`) | Deterministic validation cache key ([crates/sal-sace/src/cache.rs](../../crates/sal-sace/src/cache.rs)). |

- **Live `SalStore` v1 (`PROTOCOL_VERSION = 1`)** ([crates/sal-sace/src/store.rs](../../crates/sal-sace/src/store.rs), [crates/sal-sace/src/manifest.rs](../../crates/sal-sace/src/manifest.rs)). Provides the deterministic 6-operation store over a SACE `Snapshot`, revision log, exact reverse-caller index (`IndexExact`), content-addressed artifact table, and offline `.salstore` archives (`export_archive` / `import_archive`):

| Operation | Contract |
| --- | --- |
| `get_symbol(sym_id) -> Option<SymbolRecord>` | Read identity, contract, parsed body, and outgoing `SymId` edges. |
| `get_contract(sym_id) -> Option<Contract>` | Read boundary metadata only. |
| `get_callers(sym_id) -> Vec<SymId>` | Read exact incoming caller IDs (`IndexExact`). |
| `get_artifact(content_key) -> Option<&CompiledBlob>` | Read content-addressed compiled code or certificate. |
| `changed_since(rev) -> Vec<SymId>` | Read exact symbol IDs modified since `rev`. |
| `apply_edit(edit_batch) -> Result<u64, StoreError>` | Atomically apply symbol edits and maintain incoming edges. |

## Live `SymbolContract` derived facts (`sal-core`)

`SalAdapter::symbol_contracts(&snapshot)` (via `extract_module_contracts`) populates `surface`, `hash`, and four additive fields excluded from `hash`:

| Field | Contents | Omitted when |
| --- | --- | --- |
| `resource_facts` | `may_alloc`, `may_suspend` (`io`/`net`), `uses_decimal`, `uses_ffi`, `is_recursive`, `capability_tier`, `compatible_targets` | Not derived |
| `target_resource_facts` | `BTreeMap<TargetId, ResourceFacts>` — per-target resource facts for functions with `target(...)` overrides | Empty |
| `target_compat` | Per-target `Compatible` or `Incompatible([reasons...])` across all 9 targets | Empty |
| `opt_deps` | Reserved for Phase 4 inlining, region, and specialization dependencies (always empty today) | Empty |

Because derived fields never enter `hash`, body-only edits that alter facts do not invalidate callers' semantic contracts; consumers caching derived facts must key by the dependency closure. Compact v1 JSON sketch:

```json
{
  "surface": "function addFee(amount: Decimal, fee: Decimal) returns Decimal effects none",
  "hash": "8520812343be2766…",
  "resource_facts": {
    "may_alloc": false, "may_suspend": false, "uses_decimal": true, "uses_ffi": false,
    "is_recursive": false, "capability_tier": "Core64",
    "compatible_targets": ["Native", "Wasm", "C11", "Rust", "Swift", "Kotlin", "Js"]
  },
  "target_compat": { "Native": "Compatible", "Wgsl": { "Incompatible": ["UsesDecimal"] }, "St": { "Incompatible": ["UsesDecimal"] } }
}
```

### Capability tiers and target compatibility

A symbol's `CapabilityTier` is the maximum tier required across itself and its dependency closure ([crates/sal-core/src/checker/targets.rs](../../crates/sal-core/src/checker/targets.rs)):

| Tier | Admits | Typical host |
| --- | --- | --- |
| `Core32` | `Bool`, `Unit`, integers ≤ 32 bits, `Float32`, and aggregates | MCU, GPU, PLC |
| `Core64` | Adds 64-bit scalars, `Int128`/`UInt128`, and `Decimal` | CPU, WASM, JVM |
| `Alloc` | Adds heap values (`String`, `Bytes`, `Own<T>`, `List`, `Map`, `Set`, `Queue`, `Pool`) and `alloc`, `io`, `net`, `log` | Hosted native & WASM (lazy linear-memory heap) |

`analyze_module_targets` formats a one-line report (`Native ✓ / WASM ✓ / C11 ✓ / Rust ✓ / Swift ✓ / Kotlin ✓ / JS ✓ / WGSL ✗ (UsesDecimal) / PLC ✗ (UsesDecimal)`) backed by all 18 live `TargetIncompatibilityReason` variants:

| Reason code | Trigger |
| --- | --- |
| `UsesEffect(name)` | Effect unsupported by the target |
| `UsesHeapType(name)` | `String`, `Bytes`, `Own`, or heap collection (`List`/`Map`/`Set`/`Queue`/`Pool`) |
| `UsesGenericType(name)` | Built-in non-heap generic (`Option`, `Result`, `Slice`, `StrSlice`, `Secret`, `Id`) |
| `UsesDecimal` | `Decimal` arithmetic |
| `Uses128BitScalar(name)`, `Uses64BitScalar(name)`, `UsesNarrowScalar(name)` | Scalar width unsupported by the target (`Int128`/`UInt128`, 64-bit, or 8/16-bit) |
| `UsesChoiceOrMatch`, `UsesPayloadChoice` | `choice`/`match`, or a variant carrying payload fields |
| `UsesScalarEdit`, `UsesFixedArray` | Non-referenceable `edit` parameter, or unsupported fixed `Array` form |
| `UsesRecursion`, `UsesExternFn`, `UsesInterface` | Direct/mutual recursion, `extern function`, or `interface` |
| `UsesBuiltin(name)` | Built-in not lowered by the target |
| `PendingLowering(name)` | Item not exported by the target (e.g., `test` items outside Native JIT) |
| `UnknownType(name)`, `TransitiveCallee(name)` | Undeclared type, or incompatible/undeclared callee |

The analysis inspects declared types, effects, constructs, builtins, and the call graph without full expression type inference; backends remain final authority and fail closed.

## Live authenticated proof-artifact contract (`sal-proved-facts/1`)

`sal prove --emit-facts <path>` writes and all 10 codegen/execution targets consume authenticated proof facts via `--proofs <path>` across `build`, `run`, `bench`, and `emit` (including `emit llvm`) ([crates/sal-mir/src/facts.rs](../../crates/sal-mir/src/facts.rs), [crates/sal-prove/src/facts_sig.rs](../../crates/sal-prove/src/facts_sig.rs)):

```text
sal-proved-facts/1
fn <name> <64-hex SHA-256 fir_fn_hash>
site <id> certified|certified-byte|smt
prover <prover_build_id>
mac <64-hex HMAC-SHA256(key, "SAL-FACTS-MAC\0" || all lines above)>
```

- **Transitive FIR binding (`fir_fn_hash`).** SHA-256 under `"SAL-FIR-FACT\0"` over `FACTS_SCHEMA`, the function's canonical `FIR` (contract, sites, reachable types), and the canonical `FIR` of every function transitively called from its body or contract clauses. Backends recompute this hash at build time and ignore stale functions.
- **Trust tiers (`FactTrust`).** `Certified` (`certified`, Lean kernel or Tier 0) and `CertifiedByte` (`certified-byte`, certified cast safety + kernel `UInt8` range proof) elide checks by default; `SmtChecked` (`smt`, two independent SMT solvers) is admitted only under `--elide=smt` and **only for contract clause elision** (body-check elision, `f$proved` clones, and `ProvedVariant` thinning require `Certified`).
- **Fail-closed verification (`verify_signed_facts`).** Authenticated with HMAC-SHA256 under the per-user proof-cache key and domain separator `"SAL-FACTS-MAC\0"`, bound to `prover_build_id()`. Unsigned, tampered, foreign-key, malformed, or cross-build files yield zero facts.

## Planned Phase 2 extensions

`SalStore` v1 (`PROTOCOL_VERSION = 1`), its 6-operation API, offline `.salstore` archives, and `sal:manifest:<name>` symbol manifests are live in `sal-sace`. Remaining Phase 2 work covers standalone daemon wiring (`sace-adapter-stdio`, optional `sal=builtin`) and wire-level certificate verification (additive wire evolution; breaking changes require v2).

### Signed package certificates

Published symbols carry a certificate binding a cryptographic `ContentKey` (BLAKE3 or SHA3-256 over body, contract, and referenced contracts), the contract hash, and an ML-DSA-65 or SLH-DSA-128s signature with signer key ID. Consumers verify the content key and signature before use and re-derive `resource_facts` and `target_compat` locally instead of trusting publisher copies. Pure-SAL signing, verification, revocation, and SQLite `SalStore` persistence are live in [packages/sal-pkg](../../packages/sal-pkg/README.md); native `sal-sace` wire integration remains Phase 2. See [FUTURE_ARCHITECTURE.md](../design/FUTURE_ARCHITECTURE.md).

## Incremental proof scope and isolation

- **Mechanized guarantees.** Body-only edits plan a single-symbol work set ([Locality](../../proofs/SAL/Sace/Locality.lean), [CompilerComplexity](../../proofs/SAL/CompilerComplexity.lean)); contract edits include direct callers with exact reverse-index updates ([Impact](../../proofs/SAL/Sace/Impact.lean), [IndexMaint](../../proofs/SAL/Sace/IndexMaint.lean)); contract-preserving hot-swaps flip one dispatch entry while active calls pin their entered epoch ([HotSwap](../../proofs/SAL/HotSwap.lean)).
- **Crate isolation.** Keep SACE dependencies strictly inside `sal-sace` (pinned to an exact revision for releases). `sal-core`, `sal-mir`, `sal-codegen`, `sal-emit`, `sal-native`, `sal-cli`, and `proofs/` depend only on symbol identities and edges independent of projection paths.

[Documentation hub](../README.md) · [Cheat sheet](CHEATSHEET.md) · [Language specification](SPEC.md)
