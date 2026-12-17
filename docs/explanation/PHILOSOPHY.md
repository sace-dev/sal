<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Zero shortcuts, zero workarounds, zero legacy baggage

SAL is designed for engineers and agents who need to understand the consequences of changing one symbol. A signature states what a call can read, edit, take, and do; the graph tells you which callers depend on that contract. Keeping those facts explicit lets local changes stay local.

## Put meaning in symbols

Every SAL declaration carries a stable identity, logical namespace, `public`/`private` visibility, checked contract, and resolved dependency edges in the symbol graph — never in filesystem layout or file-relative imports. A body-only edit that preserves its contract limits recompilation to that symbol, with work proportional to its body size in the formal model. [Locality proof](../../proofs/SAL/SaceLocality.lean)

- **Projection-invariance law.** Splitting one `.sal` file across N files, or merging N `.sal` files into one, MUST produce the exact same checked symbol graph, `SAL-MIR`, Lean 4 / SMT verification obligations, proof-cache hashes, and native machine code. No compiler pass, visibility rule, name-resolution rule, or proof rule may ever inspect which `.sal` file a symbol was projected from. Multi-file CLI inputs load `.sal` projections into one flat symbol graph, keeping per-file spans strictly for human diagnostics.
- **Store progression.** **Live:** the CLI checks and compiles `.sal` projections through `SAL-MIR`, and `sal-sace` imports and validates stored symbols. **Phase 2 (planned):** integrated tooling resolves cross-package dependencies by logical namespace, public contract, and cryptographic `ContentKey` in `SalStore`. [Roadmap](../ROADMAP.md)

## Earn features with evidence

Start with Lean 4 theorems (zero `sorry`, zero custom axioms) for intended semantics and Quint state machines for failure and interleaving. Apalache checks those state machines within explicit bounds, planted bug models give every invariant concrete opportunities to fail, and `sal emit quint` / `sal test --replay <trace.itf.json>` bridge Quint models with executable SAL tests. The execution oracle then checks the Rust compiler and generated artifacts against independent evaluators. A feature fits these foundations before it expands the language. [Verification evidence](FORMAL_VERIFICATION.md)

This upfront discipline keeps failures attributable to a rule, a model, or a lowering step. One typed middle IR (`SAL-MIR`) lowers checked arithmetic, contracts, typed outcomes, and ownership once before feeding **10 targets across 3 tiers** (`Tier1`: `Jit`, `Aot`, `Wasm`, `C`, `Rust`; `Host`: `Swift`, `Kotlin`, `Js`; `Device`: `Wgsl`, `St`) while keeping host effects at explicit boundaries. [Target guide](../guides/MULTI_TARGET.md)
## The deliberate "no" list

| SAL leaves out | SAL uses instead |
| --- | --- |
| Rust-style trait-solver complexity and implicit coherence | Gleam-style lowercase opaque type parameters, explicit behavior arguments, and SACE-cached specialization. |
| `'a` lifetime annotations | `read`, exclusive `edit` (including disjoint field paths), and ownership transfer with `take`. |
| Tracing GC pauses in the SAL runtime | Scope-based drops, copy-on-write (including copy-on-write `Own<T>` with `O(1)` clone and `rc == 1` in-place mutation), and explicit pools. |
| Manual data stacks in surface syntax | Logical value semantics in source; symbolic regions resolved in `SAL-MIR` / `SalStore`. |
| Hidden I/O and implicit ambient state | Checked effect budgets and explicit host interfaces. |
| Proof claims across foreign calls or syntax sugar | Sugar lowers to the proven core; `effects [ffi]` quarantines unverified OS, C, and TLS boundaries. |
| Silent integer overflow or sentinel OOB reads | Checked arithmetic and bounds checks with deterministic traps. |
| Default sticky fault flags on host native/C11 hot paths | Cold hardware traps / `abort()` by default; recoverable fault flags are opt-in for embedded/RTOS and PLC targets. |
| Linking C++ `libLLVM` into `sal` | Pure-Rust compiler (`unsafe_code = "forbid"`): Cranelift for dev/JIT plus typed `.ll` text for `clang -O3`/`-Oz` release builds. |
| Platform-dependent `usize` / `isize` integers | Fixed-width integers for bit-exact 32-bit (MCU/WASM) and 64-bit (ARM64/x86-64) parity. |
| Legacy 8-bit / 16-bit CPU backends | 32-bit+ targets natively; C11 covers niche emulation without 16-bit compiler assumptions. |
| Primitive `Complex`, `Mat4`, `Q15`, `Uuid`, `Timestamp` keywords | Zero-cost stdlib `record` and nominal `unit` types over generics, `Array<T, N>`, SIMD, and bitwise ops. |
| Forcing full heap/async semantics on every target | Three target tiers (`targets.rs`, 10 targets): `Tier1` (`Jit`, `Aot`, `Wasm`, `C`, `Rust`), `Host` (`Swift`, `Kotlin`, `Js`), and `Device` (`Wgsl`, `St`) for verified zero-heap subsets. |
| Vendor- or cloud-locked cryptography | Swappable open-source `CryptoProvider` boundary (`libcrux` / `rustls`), excluding required AWS-LC, OpenSSL, or cloud KMS. [Planned crypto design](../design/FUTURE_ARCHITECTURE.md) |
| File-order compilation, headers, or path-based `import`/`include`/`mod` | Stable symbol IDs, logical namespaces, and projection-invariant dependency graphs. |

In the live compiler today, nominal `unit` types keep dollars distinct from milliseconds, `Decimal` gives exact base-10 arithmetic within its range, live refinement predicates constrain domain values, typed `Option<T>` / `Result<T, E>` / `try` handle recoverable outcomes explicitly, `effects [ffi]` marks foreign trust boundaries, shipped durable `stdlib::fs` staged writes (`StagedWrite` → `SyncedWrite` → `commitRename` in [`stdlib/fs/durable.sal`](../../stdlib/fs/durable.sal)) enforce crash-safe file commits via linear `take`, and the checker enforces `must` linearity and covered `Secret<T>` flow restrictions. Generated programs on managed platforms still run under the host's memory manager.
## Performance-verifiable core

**Live today:** Release and proof-driven thinning stays bounded by construction and isolated behind the **Fast-Path Firewall** (`ThinProfile::thins()` in `crates/sal-mir/src/opt.rs`, enforced by `crates/sal-cli/tests/ci_budgets.rs`). Wave 4 MIR passes (`variant_thin`, `stack_promo`, `excl_cow`, `int_narrow`, `specialize`, `fuse`) run strictly under `--release`, `--size`, or `--proofs`, keeping dev `sal check`, `sal run`, and `sal test` zero-overhead.

**Phase 3 (planned):** Distinct from Wave 4's bounded release passes, decidable compile-time `guarantees` contracts will let engineers and agents declare `alloc = 0`, `rc = 0`, `locks = 0`, or `no_recursion` — failing the build if a change violates a contract.

SAL deliberately avoids claiming general deadlock/livelock freedom, building undecidable `O(n)` provers or opaque global ILP cost solvers, requiring whole-compiler CompCert-style proofs, or adding effect-polymorphic continuations. Premature whole-program cost and layout solvers wait for Phase 4+ once flagship workloads can guide them with real profiles. [Roadmap](../ROADMAP.md)

[Try the ledger](../tutorials/FIRST_PROGRAM.md) · [Ownership and concurrency](CONCURRENCY.md)
