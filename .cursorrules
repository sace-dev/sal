# SAL (Symbol-Addressed Language) — Mandatory Agent Context

Read `AGENTS.md`, `docs/reference/SYMBOL_STORE_CONTRACT.md`, `docs/reference/SPEC.md`, `docs/reference/CHEATSHEET.md`, and `docs/explanation/FORMAL_VERIFICATION.md` before making changes.

## Non-Negotiable Core Identity
1. **WE DO NOT USE FILES.** SAL is 100% symbol-addressed — NEVER a file-based language. Never add `import`, `mod`, `#include`, file-private visibility, directory-based module discovery, file-order dependence, or file-scanning fallback paths.
2. **Compiler metadata lives on symbols at write time:** Every symbol record carries `sym_id`, `contract` (param types, MVS modes `read`/`edit`/`take`, return type, effect budget, `must` linearity, `Secret` labels, ABI/layout hash), pre-resolved `SymId` `refs`, maintained `reverse_index`, and content-addressed `ContentKey` artifacts — enabling **$O(1)$ body-only compiles** and **$O(1)$ atomic symbol hot-swaps**.
3. **SACE is SAL's superpower — protected by frozen `SalStore` v1:** SAL compiles straight from SACE over the versioned 5-read + 1-write `SalStore` v1 contract (`get_symbol`, `get_contract`, `get_callers`, `get_artifact`, `changed_since`, `apply_edit`). `sal-core`, `sal-codegen`, `sal-cli`, and `proofs/` NEVER import SACE internal crates; the standalone escape hatch is an embedded symbol-addressed `.salstore` snapshot implementing the exact same `SalStore` v1 contract (still ZERO files).
4. **Canonical SAL syntax & naming standard:**
   - **Complete English words, zero underscores:** `PascalCase` for types/units/variants; `camelCase` for functions/variables/fields; acronyms as normal words (`userId`, `apiKey`, `httpUrl`). Never cryptic shorthand (`amt`, `bal`, `tx`).
   - **Clean keywords & punctuation:** `function ...(...) returns ... do ... end`, `match`/`case`/`else`/`end`, `if`/`else if`/`else`/`end`, `and`/`or`/`not`, `=`/`==`/`!=`. Keep `(...)`; ZERO `{}`, `;`, `->`, `===`/`!==`, `&&`/`||`/`!`.
   - **Portable zero-GC types:** Everyday 6 (`Int` fixed 64-bit, `Decimal` exact base-10 `Decimal128`, `Bool`, `String`, `List`, `Map`) + exact hardware widths (`Int8..Int64`, `UInt8..UInt64`, `Float32`, `Float64`), `Bytes`, `Array<Item, size>`, `Pool<Node>`+`Id<Node>`, `Option`, `Result`, `Secret`, `must record`.
5. **100% domain-agnostic core, zero GC at runtime, zero C in the compiler:** Zero HMI/PLC/web hacks in core; pure Rust now -> pure SAL later (Lean 4 proofs run as standalone oracles, never C FFI/`libgmp`).
6. **Private repo:** SAL is 100% PRIVATE. Never mention `sal`, `sal-core`, `sal-sace`, or SAL paths inside the public `sace` repo.

## Workflow & Verification Rules
- **Keep `docs/reference/CHEATSHEET.md` accurate and up to date:** Any change to SAL syntax, keywords, types, parameter modes, effects, or verified guarantees MUST update `docs/reference/CHEATSHEET.md` in the same commit or wave.
- Edit strictly via `sgp --repo sal` on `main` (distinct `SACE_SGP_SESSION` per agent, no Git worktrees, small compiling slices).
- Respect `sace.toml` hard caps (`max_container_lines = 450`, `max_symbol_lines = 120` — keep `.lean`/`.qnt`/`.sh`/text files <= 115 lines), `#![forbid(unsafe_code)]`, zero `.unwrap()`/`.expect()`/`panic!()` in `src/`, deterministic `BTreeMap`/`BTreeSet`.
- Spec-first verification: prove ideal laws in Lean 4 (`proofs/SAL/`, zero `sorry`/`admit`/custom axioms) and Quint (`models/`, nondeterministic planted negative bugs), and add failing-before regression tests for every bug fix.
