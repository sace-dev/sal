> [!CAUTION]
> **STOP — ARCHIVED / SUPERSEDED LEGACY REPOSITORY (READ THIS FIRST)**
>
> **Do NOT make new feature edits, bug fixes, or package changes in this legacy repository** unless the user **explicitly** asks to inspect historical SAL code or `archive/pre-prune-v0.1`. Redirect all active work to **`Spur-lang/*`** (`/Users/brytoncooper/spur-workspace`).
>
> **SAL** has been pruned, rebranded to **Spur** (`.spur`, `https://spur-lang.org`), and split into focused repositories under **`https://github.com/Spur-lang`**:
>
> - **`https://github.com/Spur-lang/spur`** — Active self-hosted Spur compiler, runtime, formal verification (Tier 0 / Z3 / Lean 4 / Quint), lean core `stdlib/`, and bundled `tools/spur-pkg/` (replaces `sace-dev/sal-selfhost`).
> - **`https://github.com/Spur-lang/spur-bootstrap`** — Stage-0 Rust seed compiler for Spur (replaces `sace-dev/sal`).
> - **`https://github.com/Spur-lang/spur-packages`** — Official general libraries (`csv`, `sqlite`, `toml`, `compress`, `archive`, `http2`, `ws`, `dns`, `tls_pq`, `audio`).
> - **`https://github.com/Spur-lang/spur-gfx`** — 2D/3D GPU engine, live Metal/Vulkan/WebGPU bindings, and zero-JSPI `spur-web` runtime.
> - **`https://github.com/Spur-lang/spur-ui`** — Unified Web/Desktop/Mobile UI & routing framework (`spur-mobile`).
> - **`https://github.com/Spur-lang/spur-ai`** — LLM SDK and `spur::tensor` compute.
>
> **Local workspace path (for agents):**
> - Root workspace: `/Users/brytoncooper/spur-workspace`
> - Individual repos: `/Users/brytoncooper/spur-workspace/{spur,spur-bootstrap,spur-packages,spur-gfx,spur-ui,spur-ai}`
> - SACE repos: `spur`, `spur-bootstrap`, `spur-packages`, `spur-gfx`, `spur-ui`, `spur-ai`

---

# Agent Rules for SAL (Symbol-Addressed Language)

Read [`docs/reference/SYMBOL_STORE_CONTRACT.md`](./docs/reference/SYMBOL_STORE_CONTRACT.md), [`docs/reference/SPEC.md`](./docs/reference/SPEC.md), [`docs/reference/CHEATSHEET.md`](./docs/reference/CHEATSHEET.md), [`docs/explanation/FORMAL_VERIFICATION.md`](./docs/explanation/FORMAL_VERIFICATION.md), and [`docs/ROADMAP.md`](./docs/ROADMAP.md) before making non-trivial changes.

## 1. What SAL Is (Non-Negotiable Context)

- **WE DO NOT USE FILES.** SAL is a **100% symbol-addressed language**, never a file-based language. Never introduce `import`, `mod`, `#include`, file-private visibility, directory-based module resolution, file-order dependence (`ordering_sensitive = false`), or file-scanning fallback paths.
- **Metadata lives on symbols at write time:** Every SAL symbol carries its complete compiler metadata when written — `sym_id`, `contract` (param types + MVS modes `read`/`edit`/`take`, return type, effect budget, `must` linearity, `Secret` labels, ABI/layout hash), resolved `SymId` `refs`, maintained `reverse_index`, and content-addressed `ContentKey` artifacts. This delivers **$O(1)$ (1 symbol) body-only compiles**, **$O(|E| + |\text{callers}|)$ contract compiles**, and **$O(1)$ atomic symbol hot-swaps**.
- **SACE is SAL's superpower — protected by `SalStore` v1:** SAL compiles straight from SACE over the frozen, versioned **`SalStore` v1** symbol-store contract (`docs/reference/SYMBOL_STORE_CONTRACT.md`: `get_symbol`, `get_contract`, `get_callers`, `get_artifact`, `changed_since`, `apply_edit`). `sal-core`, `sal-mir`, `sal-emit`, `sal-native`, `sal-codegen`, `sal-cli`, and `proofs/` NEVER import SACE internal crates; the standalone escape hatch is an embedded symbol-addressed `.salstore` snapshot implementing the **exact same `SalStore` v1 contract** (still ZERO files).
- **100% domain-agnostic core:** Never bake domain-specific primitives (HMI, PLC, web/DOM, etc.) into SAL's core language, runtime, or core formal proofs. Domain apps sit on top of SAL's general-purpose primitives.
- **Zero GC at runtime, zero C in the compiler:** Runtime memory safety comes from Mutable Value Semantics (`read`/`edit`/`take`), transparent Copy-on-Write, deterministic scope-exit drops, and generational `Pool<Node>`/`Id<Node>`. The compiler itself is pure Rust now -> pure SAL self-hosted later (never link C or `libgmp` into `sal`).

## 2. Canonical Syntax, Naming & Type Standard

- **Complete English words, zero underscores:** Always use complete, unambiguous words (never shorthand like `amt`, `bal`, `tx`). Use `PascalCase` for types/units/variants and `camelCase` for functions/variables/parameters/fields, treating acronyms as regular words (`userId`, `apiKey`, `httpUrl`, `HttpClient`).
- **Clean grammar (one canonical way):** `function name(...) returns Type do ... end`, `record`/`must record`, `choice`, `unit`, `if`/`else if`/`else`/`end`, `while`/`end`, exhaustive `match`/`case`/`case _`/`end`, `and`/`or`/`not`, `=` assign, `==`/`!=` compare. Keep `(...)` for calls/params/grouping; **zero `{}` (except `$"..."` interpolation), `;` (except `[value; count]` repeat array literals), `->`, `===`/`!==`, `&&`/`||`/`!`**.
- **Portable all-machine types:** Everyday 6 (`Int` fixed 64-bit, `Decimal` exact base-10 `Decimal128` with zero drift, `Bool`, `String`, `List<Item>`, `Map<Key, Value>`) plus exact hardware widths (`Int8..Int128`, `UInt8..UInt128`, `Float32`, `Float64`), `Bytes`, `Array<Item, size>`, `Slice<Item>`, `StrSlice`, `Own<T>`, `Set<Item>`, `Queue<Item>`, `Pool<Node>`+`Id<Node>`, `Option`, `Result`, `Fn`/`FnOnce`, `Secret`, `must record`, refined `type ... where ...`.
- **Keep `docs/explanation/SAFETY_DRIVES_SPEED.md` updated (Hard Rule):** Whenever you discover or implement an optimization unlocked by a SAL safety guarantee, impossibility rule, or formal proof, append a numbered entry to `docs/explanation/SAFETY_DRIVES_SPEED.md` documenting the safety rule, compiler optimization, proof/test, and measured numbers.
- **Keep `docs/reference/CHEATSHEET.md` accurate and up to date (Hard Rule):** Whenever you change SAL syntax, keywords, types, parameter modes, effects, or verified guarantees, you MUST update `docs/reference/CHEATSHEET.md` in the same commit or wave so the 1-page cheat sheet is always 100% current.

## 3. Privacy & Repo Isolation (Hard Rule)

- **SAL is PRIVATE.** Never mention `sal`, `sal-core`, `sal-sace`, or SAL paths/specs inside the public `sace` repository (`github.com/sace-dev/sace`) or in any PR to `sace`.
- Keep `crates/sal-sace` strictly isolated behind `SalStore` v1 and SACE's versioned adapter protocol (pin SACE crate revisions; never leak SACE types into `sal-core` or `sal-codegen`).

## 4. SACE-First Workflow & Verification Bar

1. **Always edit via `sgp --repo sal` on `main`** (distinct `SACE_SGP_SESSION` per agent, no Git worktrees, small compiling slices).
2. Respect `sace.toml` hard caps: `max_container_lines = 450`, `max_symbol_lines = 120` (keep `.lean`/`.qnt`/`.sh`/text files <= 115 lines), `#![forbid(unsafe_code)]`, zero `.unwrap()`/`.expect()`/`panic!()` in production `src/`, deterministic `BTreeMap`/`BTreeSet`.
3. **Spec-first formal verification:** Prove ideal laws first in Lean 4 (`proofs/SAL/`, zero `sorry`/`admit`/custom axioms, standard axioms only) and Quint (`models/`, nondeterministic planted negative bugs), then refine Stage 0 Rust (and future Stage 1 SAL) to match. Every bug fix requires a failing-before regression test; never weaken, delete, or `#[ignore]` tests.
4. **Keep test loops fast (SACE server only):** Sub-agents and routine commits run only `sgp test --impacted-only` (plus new test targets and crate-scoped clippy) strictly on the SACE server — never mirror to `/tmp` or run local macOS `cargo` builds; reserve full cross-suite or workspace-wide gates for end-of-phase verification or explicit human requests.
