<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Phase 2 · SAL Web & SPA Stack Plan

> **Status: Planned · Phase 2 (before LSP & SACE Core dogfood).** None of the lazy WASM heap, `packages/sal-ui`, or `sal build --target web` APIs are implemented yet. This document records the implementation plan scheduled **after** the integrated CLI/manifest, refined integers, `target(...)` overrides, and symbol-addressed packages, and **in front of** the SAL LSP, SACE Core flagship dogfood, and self-hosted compiler bootstrap. See the [Roadmap](../ROADMAP.md) and [Future architecture](FUTURE_ARCHITECTURE.md).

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
- **Zero-server dynamic web apps:** A single static bundle (`index.html` + `.wasm` + `.wasm.mjs` + thin JS DOM host) runs client-side routing, search, filtering, and interactive demos with no backend server.
- **Forward-compatible with Phase 3:** The same pure `update` / `view` / `UiNode` contract projects to Phase 3's mobile/desktop hosts (SwiftUI, Jetpack Compose, WebGPU) and benefits directly from Phase 3's structured fibers.

## Stage 1 · Lazy WASM heap (`TargetId::Wasm`)

Native targets (`Jit`, `Aot`, LLVM) already run SAL's COW handle-table heap (`String`, `Bytes`, `List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`, `Own<T>`). `TargetId::Wasm` currently sets `supports_heap: false` only because no linear-memory allocator is wired yet.

### Stage 1A · Core linear-memory allocator & primary containers

- **Memory layout:** Keep `[0, stack_bytes)` for call stack and `[stack_bytes, rodata_end)` for static `rodata`; place the WASM heap in `[heap_base, memory.size * 65536)` with `memory.grow` capped by `--wasm-memory-pages` and fail-closed traps on OOM.
- **Lazy emission:** Emit the bump/free-list allocator and COW handle table **only** when the compiled module actually references heap types (`0` extra bytes when unused).
- **Primary types:** Enable `String`, `Bytes`, `List<T>`, and `Own<T>` on `--target wasm`, plus UTF-8 string marshaling helpers in the generated `.wasm.mjs` bridge (preserving `Secret<T>` exclusions and zeroization).

### Stage 1B · Associative collections & stdlib unlock

- **Collections:** Enable `Map<K, V>`, `Set<T>`, `Queue<T>`, and `Pool<T>` on `--target wasm`.
- **Stdlib on the web:** Unlock pure-SAL `stdlib::json`, `stdlib::text`, and collection-backed modules on WASM with parity tests comparing native JIT/AOT outputs against WASM execution.

## Stage 2 · Declarative UI (`packages/sal-ui` + `packages/sal-web/dom.mjs`)

Build on the existing opt-in [packages/sal-web](../../packages/sal-web/README.md) canvas/audio/input host while keeping DOM and browser glue cleanly outside `stdlib/`.

### Pure SAL UI package (`packages/sal-ui`)

- **Deterministic architecture (`effects none`):** Apps expose `init() -> AppState`, `update(edit state: AppState, action: Action)`, and `view(read state: AppState) -> UiNode`.
- **Typed primitives:** `Row`, `Col`, `Stack`, `Scroll`, `Box`, `Text`, `Button`, `Input`, `Link`, `Code`, and `CanvasIsland` — matching the planned contract in [Future architecture](FUTURE_ARCHITECTURE.md#ui-primitives-and-platform-hosts-planned).
- **Typed styles & themes:** Typed color, spacing, radius, border, shadow, and typography records with built-in [Apollo brand](../reference/BRAND.md) presets (no raw CSS string concatenation required).
- **Client-side SPA routing:** Pure SAL `Route` parser/matcher mapping URL paths and query params to typed `choice` variants.
- **Flat patch / command encoding:** Encode keyed `UiNode` diffs or trees into linear memory so the browser host reads them via a single typed-array view with minimal WASM↔JS boundary crossings.

### Generic browser DOM host (`packages/sal-web/dom.mjs`)

- **~250-line DOM patcher:** Creates, updates, and reorders real semantic DOM elements (preserving native keyboard navigation, focus, text selection, and accessibility).
- **Zero-reload SPA router:** Intercepts internal `<a href>` clicks, manages `history.pushState` / `popstate`, and dispatches typed route actions into WASM.
- **Delegated event dispatch:** Translates clicks, form inputs, and key events into typed SAL `Action` payloads.
- **Island escape hatch (`mountIsland`):** Allows a SAL `CanvasIsland` node to mount a zero-alloc SAL WASM canvas (such as Apollo Breaker) or a third-party JS widget (charts, maps, payment elements) without leaving the SAL component tree.

## Stage 3 · One-command static web bundler (`sal build --target web`)

- Add `--target web` (or a thin wrapper over `--target wasm`) to `sal-cli` so one command outputs a ready-to-deploy static directory (`dist/`):
  - Compiled `.wasm` binary and auto-generated `.wasm.mjs` typed bridge.
  - Bundled `sal-web` runtime (`dom.mjs`, `sal_web.mjs`, `render.mjs`, `input.mjs`, `audio.mjs` — tree-shaken to only what the app imports).
  - Minimal `index.html` SPA shell with deep-link fallback (`_redirects` / `404.html`) for Cloudflare Pages, Netlify, GitHub Pages, or any static host.
- Preserve SAL's sub-second incremental build loop and reject unsupported native-only `effects` (`io`, `net`, `hw`) at compile time with clear diagnostics.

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

- **Zero-alloc regression check:** Recompiling zero-alloc WASM benchmarks and Apollo Breaker produces `0` bytes of heap allocator overhead.
- **Native ↔ WASM parity:** Every Stage 1A/1B heap container and `stdlib::json` test passes identically on JIT, AOT, and WASM.
- **Blind adversarial audit:** Independent read-only security and soundness audit across the WASM allocator, linear-memory guards, `.wasm.mjs` string/view marshaling, `packages/sal-ui`, and `packages/sal-web/dom.mjs` before publishing `sal-lang.pages.dev`.

[Roadmap](../ROADMAP.md) · [Documentation hub](../README.md) · [Future architecture](FUTURE_ARCHITECTURE.md)
