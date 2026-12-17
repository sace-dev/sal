<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Phase 2 · SAL Web & SPA Stack Plan

> **Status: Stages 1–3 Complete & Blind-Audited · Ready for Stage 4 (`sal-demos/sal-site`).** **Stage 1** (lazy WASM heap, `e317202`), **Stage 2A** (platform-neutral `packages/sal-ui/`), **Stage 2B** (generic browser host `packages/sal-web/`), and **Stage 3** (`sal build --target web` multi-chunk bundler) have all shipped on `main`, passed 4 independent blind adversarial audits (2 for Stage 1 + 2 for Stages 2–3), and passed live end-to-end SPA + lazy chunk verification in Node. This plan runs **after** the integrated CLI/manifest, refined integers, `target(...)` overrides, and symbol-addressed packages, and **in front of** the SAL LSP, SACE Core flagship dogfood, and self-hosted compiler bootstrap. See the [Roadmap](../ROADMAP.md) and [Future architecture](FUTURE_ARCHITECTURE.md).
## Execution order inside Phase 2

1. Integrated CLI & workspace manifest.
2. Refined bounded integers (`UInt24`, `Int24`, `UInt48`, `Port`).
3. Zero-`#ifdef` `target(...)` overrides.
4. Symbol-addressed packages (`SalStore v1` + ML-DSA/SLH-DSA certificates).
5. **SAL Web & SPA stack (this plan)** — dogfoods the Phase 2 manifest and symbol package manager to ship `sal.ui` and `sal.web` as real packages and deploy a dynamic, zero-server SAL website.
6. SAL LSP (editor diagnostics, hover, go-to-definition, rename, completions).
7. Flagship SACE Core dogfood in SAL.
8. Self-hosted SAL compiler bootstrap (after Phase 2.1).

## Design goals

- **Zero-cost for zero-alloc WASM:** Games, DSP, cryptography, and industrial HMI modules that do not allocate must link **0 bytes** of heap runtime and keep sub-10 KB WASM footprints.
- **No HTML, JSX, or CSS in core SAL:** The language, checker, and formal proofs stay domain-agnostic. Declarative UI lives in opt-in packages (`packages/sal-ui` + `packages/sal-web`) consuming standard SAL `record` and `choice` values.
- **Write once, run anywhere (WORA):** `packages/sal-ui` is 100% platform-neutral. Every platform concern (DOM, CSS, storage, network, clipboard) lives in a host that interprets `UiNode` trees and `AppCmd` values.
- **Zero-server dynamic web apps:** A single static bundle (`index.html` + lazy `.wasm` chunks + `.wasm.mjs` bridges + thin JS host) runs client-side routing, search, filtering, persistence, and interactive demos with no backend server.
- **Forward-compatible with Phase 3:** The same pure `update` / `view` / `UiNode` / `AppCmd` contract projects to Phase 3's mobile/desktop hosts (SwiftUI, Jetpack Compose, desktop, WebGPU) and benefits directly from Phase 3's structured fibers.

## Stage 1 · Lazy WASM heap (`TargetId::Wasm`) — ✅ Complete

> **Landed in commit `e317202`.** `TargetId::Wasm` now runs SAL's COW handle-table heap with the same semantics as the native targets (`Jit`, `Aot`, LLVM).

### What shipped

- **Memory layout:** `[0, stack_bytes)` call stack, `[stack_bytes, rodata_end)` static `rodata`, and the heap in `[heap_base, memory.size * 65536)`; `memory.grow` is capped by `--wasm-memory-pages` and OOM traps fail closed.
- **Generational handles:** Every heap handle carries a generation tag, so stale or reused handles are rejected (ABA closed) instead of aliasing a recycled slot.
- **All 8 container families:** `String`, `Bytes`, `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`, and `Own<T>` run on `--target wasm`, including **`SAL-7` multi-word containers** (element payloads wider than one machine word).
- **Lazy emission:** The allocator, handle table, and release paths are emitted **only** when a module references heap types.
- **Lazy `.wasm.mjs` marshaling:** The generated bridge only includes UTF-8 `String` / `Bytes` marshaling helpers when the exported surface uses them, preserving `Secret<T>` exclusions and zeroization.
- **Real stdlib on the web:** `stdlib::json`, `stdlib::text`, `stdlib::bytes`, `stdlib::utf8`, `stdlib::encoding`, and `stdlib::hash` run on WASM with parity tests matching Cranelift JIT outputs.

### Verification results

- **0 extra bytes, verified bit-for-bit:** Recompiling the zero-alloc Apollo Breaker module still produces the identical **`10,065 B`** `.wasm` binary — no allocator, handle table, or marshaling code leaks into heap-free modules.
- **Native ↔ WASM parity:** Container and stdlib suites produce identical results on Cranelift JIT and WASM.
- **2 blind audits resolved:** Two independent read-only adversarial audits of the allocator, linear-memory guards, generational handles, and `.wasm.mjs` marshaling; all findings are fixed and pinned by regression tests.

## Stage 2 · Platform-neutral UI (`sal-ui/v1`)

`packages/sal-ui/` is **100% platform-neutral**: zero HTML, zero CSS, and zero browser APIs. It describes *what* the UI is and *what* the app wants done; hosts decide *how*. Phase 2 projects it onto the Web DOM (Stage 2B); Phase 3 projects the same values onto SwiftUI, Jetpack Compose, and desktop hosts without changing app code.

### App contract

- **Deterministic architecture (`effects none`):** Apps expose `init() -> AppState`, `update(edit state: AppState, action: Action) -> List<AppCmd>`, and `view(read state: AppState) -> UiNode`.
- **Pure core, effectful host:** `update` never performs I/O. It returns `AppCmd` values; the host executes them and feeds results back as typed `Action`s.

### `UiNode` primitives

- **Layout & content:** `Row`, `Col`, `Stack`, `Scroll`, `Box`, `Text`, `Button`, `Input`, `Link`, `Code`, and `CanvasIsland` — matching the contract in [Future architecture](FUTURE_ARCHITECTURE.md#ui-primitives-and-platform-hosts-planned).
- **Keyed children:** Every list child carries a stable key so hosts can reorder instead of recreate, preserving focus, selection, and native accessibility state.
- **Flat encoding:** `UiNode` trees and keyed diffs are encoded into linear memory so a host reads them through one typed-array view with minimal boundary crossings.

### Typed Apollo styles

- Typed color, spacing, radius, border, shadow, and typography records with built-in [Apollo brand](../reference/BRAND.md) presets (light/dark tokens).
- Styles are data, not CSS strings: the Web host maps them to `apollo.css` classes and custom properties; native hosts map them to SwiftUI modifiers or Compose `Modifier` chains.

### Routing & client-side search

- **`Route`:** A pure SAL parser/matcher mapping path segments and query params to typed `choice` variants, plus the inverse `Route -> String` for links.
- **Client-side search:** Pure SAL tokenizing, ranking, and filtering over in-memory indexes (built on the Stage 1 `stdlib::text` / `Map` heap), so search works offline and identically on every host.

### Platform-neutral `AppCmd`

| Command | Meaning (host-agnostic) |
| --- | --- |
| `Navigate(Route)` | Change the current route (push or replace). |
| `Kv(KvOp)` | Small key/value persistence (get / set / delete). |
| `Db(DbOp)` | Structured local storage for larger records and indexes. |
| `HttpFetch(Request)` | Network fetch; the response returns as a typed `Action`. |
| `ClipboardCopy(String)` | Copy text to the system clipboard. |
| `PrefetchChunk(ChunkId)` | Warm a lazily loaded code chunk before it is needed. |

No command names a browser API; each host binds them to its native platform services.

## Stage 2B · Browser host (`packages/sal-web/`)

Extends the existing opt-in [packages/sal-web](../../packages/sal-web/README.md) canvas/audio/input host (`sal_web.mjs`, `render.mjs`, `input.mjs`, `audio.mjs`) with the Web projection of `sal-ui/v1`. All DOM and browser glue stays outside `stdlib/` and outside `packages/sal-ui/`.

| Module | Responsibility |
| --- | --- |
| `dom.mjs` | Keyed DOM patcher: creates, updates, and reorders real semantic elements from the flat `UiNode` encoding. **Zero `innerHTML`** — text goes through `textContent` and attributes through an allowlist, so SAL strings can never inject markup. Delegated event dispatch turns clicks, inputs, and key events into typed `Action` payloads. |
| `router.mjs` | Zero-reload SPA router: intercepts internal `<a href>` clicks, manages `history.pushState` / `popstate`, executes `Navigate`, and dispatches typed route actions into WASM. |
| `apollo.css` | The only stylesheet: Apollo tokens as CSS custom properties plus the class vocabulary that typed `sal-ui` styles map onto (light/dark via `prefers-color-scheme`). |
| `cmds.mjs` | `AppCmd` executor: `Kv` → `localStorage`, `Db` → `IndexedDB`, `HttpFetch` → `fetch`, `ClipboardCopy` → Clipboard API, and session cookies written with `SameSite=Lax`. |
| `islands.mjs` | Lazy `.wasm` chunk loader (backs `PrefetchChunk`) and the `CanvasIsland` / JS widget escape hatch: mounts a zero-alloc SAL WASM canvas (e.g. Apollo Breaker) or a third-party JS widget (charts, maps, payments) inside the SAL tree. |
| `app.mjs` | `mountSalApp(root, module)`: instantiates the entry `.wasm`, runs `init`, renders `view`, and wires `update` → `cmds.mjs` → `dom.mjs` in one loop. |

## Stage 3 · One-command static web bundler (`sal build --target web`)

`sal build --target web` wraps `--target wasm` and emits a ready-to-deploy static `dist/` directory.

### Multi-chunk lazy WASM

- The entry module compiles to the initial `.wasm` + `.wasm.mjs`; each declared chunk compiles to its own lazily loaded `.wasm` + bridge, fetched on first use or on `PrefetchChunk`.
- Zero-alloc chunks keep the Stage 1 guarantee: **0** heap runtime bytes.

### `sal.manifest.json` `web` section

```json
{
  "web": {
    "title": "SAL",
    "chunks": { "benchmarks": "src/benchmarks.sal", "play": "src/play.sal" },
    "assets": ["assets/"]
  }
}
```

- `title` → the `<title>` of the generated shell.
- `chunks` → named lazy WASM chunks (`ChunkId` values for `PrefetchChunk`).
- `assets` → static files copied verbatim into `dist/`.

### Output layout

- `index.html`: minimal SPA shell that loads `apollo.css` and calls `mountSalApp`.
- Entry and chunk `.wasm` binaries plus generated `.wasm.mjs` bridges.
- `sal-web` host modules, tree-shaken to only what the app imports.
- `_redirects`: deep-link fallback to `index.html` for Cloudflare Pages / Netlify (plus `404.html` for GitHub Pages).
- Preserve SAL's sub-second incremental build loop and reject native-only `effects` (`io`, `net`, `hw`) at compile time with clear diagnostics.

## Stage 4 · Flagship SAL Website SPA (`sal-demos/sal-site`)

Keep the demo website in the standalone `sal-demos` SACE repository (not inside the `sal` compiler repo) and deploy it to `https://sal-lang.pages.dev/` as a live, zero-server proof of the Phase 2 web and package stack:

| Route | Interactive pure-SAL features |
| --- | --- |
| `/` | Apollo-branded landing page, interactive code walkthroughs, and an embedded zero-alloc **Apollo Breaker** WASM canvas island. |
| `/benchmarks` | Filterable, sortable benchmark explorer (x86_64 and Apple Silicon; check vs. dev vs. release; SAL vs. Go, Zig, C, and Rust). |
| `/stdlib` | Instant client-side searchable browser across all `stdlib::*` modules, signatures, effects, and laws. |
| `/docs` | Zero-reload interactive guide and cheat-sheet viewer. |
| `/play` | Live interactive WASM demos and inspectable SAL source cards. |

## Verification gates before moving to SACE Core

- **Zero-alloc regression check:** ✅ Apollo Breaker stays bit-for-bit `10,065 B`; Stage 3 zero-alloc chunks link `0` bytes of heap runtime (`335 B` verified).
- **Native ↔ WASM parity:** ✅ Stage 1 containers/stdlib and Stage 2A `sal-ui` `update` / `view` / `Route` / search tests match Cranelift JIT (`28/28` SAL tests & laws).
- **Platform neutrality:** ✅ `packages/sal-ui/` contains zero HTML, CSS, or browser API references.
- **Blind adversarial audits:** ✅ Stage 1 (2 audits resolved) + Stages 2–3 (2 audits resolved; live E2E SPA + lazy chunk boot verified in Node; WASM `List`/`UiTree` allocator churn verified flat at 2 pages).

[Roadmap](../ROADMAP.md) · [Documentation hub](../README.md) · [Future architecture](FUTURE_ARCHITECTURE.md)
