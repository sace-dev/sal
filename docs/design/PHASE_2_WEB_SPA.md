<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Phase 2 · SAL Web & SPA Stack Plan

> **Status: Stages 1–3 + App-State / Router / Realtime Polish Complete & Blind-Audited · Ready for Stage 4 (`sal-demos/site`).** **Stage 1** (lazy WASM heap, `e317202`), **Stage 2A** (`packages/sal-ui/` + typed `router.sal`), **Stage 2B** (`packages/sal-web/` DOM host, scroll restoration, UX/shortcuts, WS/SSE realtime), **Stage 3** (`sal build --target web` with `stylesheets`/`favicon`/`description`/`404.html`), and **`ChildKind::Str`** container string ownership have all shipped on `main`, passed 6 independent blind adversarial audits, and passed live end-to-end SPA verification in Node. See [Planned web platform extensions](#planned-web-platform-extensions-post-opening-page) for the next tooling wave, plus the [Roadmap](../ROADMAP.md) and [Future architecture](FUTURE_ARCHITECTURE.md).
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

## Stage 2/3 polish · App-state ergonomics & platform reach — ✅ Complete

All six high-leverage app-state, routing, control, realtime, bundler, and memory-hygiene extensions have shipped and passed independent blind audits:

- **Pure-functional `SalFrame.state` & 2-arg `salAppEvent(state, eventJson)`:** `SalFrame` carries `state` + `hasState` (allowing explicit reset to `""`), threaded synchronously by `packages/sal-web/app_loop.mjs` with full 1-arg backwards compatibility.
- **Typed router (`packages/sal-ui/router.sal` + `router_href.sal` + `sal-web/router_scroll.mjs`):** Declarative `RouteTable`, static/non-ASCII literals, `:param`, trailing `*rest` wildcards, internal-only cycle-free redirects, reverse `buildHref`/`hrefFor`, query sync (`withQueryParam`/`syncQueryCmd`), route-linked lazy chunk lookup, plus browser scroll-to-top, Back/Forward scroll restoration, and `#hash` anchor scrolling.
- **Native semantic controls:** `textarea`, `select`/`option` (strictly paired in `addChild`), `dialog` (`showModal`/`close`/`cancel` → `"close"` event), `divider`, `ariaLabel`, and `button`/`link` children with matching Apollo CSS (`apollo_forms.css`).
- **Browser UX, shortcuts & realtime `AppCmd`s:** `SetTheme`, `SetTimeout`/`CancelTimer`, `Focus`, `ScrollTo`, `SetMeta` (allowlisted), `ShortcutAdd`/`ShortcutDel` (`mod+k`, `escape`, `?`, `isComposing`-safe), and same-origin/allowlisted `WsConnect`/`WsSend`/`WsClose` + `SseConnect`/`SseClose` (1 MiB cap, max-8 cap, 512 queue backpressure cap, full cleanup on `destroy()`).
- **`sal.manifest.json` `web` polish:** Optional `stylesheets`, `favicon`, `description`, and byte-identical `404.html` SPA fallback alongside `_redirects`.
- **`ChildKind::Str` container string ownership:** `String` elements and record fields inside `List`, `Map`, `Set`, `Queue`, and `Pool` are owned and reclaimed on both Native and WASM (2,000 × 50-node dynamic-string record lists stay flat at `131,072 B` / 2 pages with 0 leaked strings).
### Pure-functional app state

- **`SalFrame.state`:** The app's state travels inside the returned frame instead of mutable module globals. The host stores the opaque state and passes it back on the next event.
- **2-arg `salAppEvent(state, eventJson)`:** Each event is a pure `(state, event) -> SalFrame` step. There are zero mutable globals, replay is deterministic, and state updates stay synchronous within one 60 fps frame (no async round-trip before the next render).

### Declarative typed router

| Piece | Responsibility |
| --- | --- |
| `packages/sal-ui/router.sal` | `RouteTable` of typed patterns with `:param` captures and `*rest` wildcards, reverse `buildHref` (route → canonical URL), declarative redirects, query-string sync, and route-linked chunk prefetch (a route can name the `ChunkId`s it needs). |
| `packages/sal-web/router.mjs` | Scroll-to-top on push navigation, Back/Forward scroll restoration, and `#hash` anchor scrolling. |

### Native semantic controls

- New `UiNode` primitives: `textarea`, `select` / `option`, `dialog`, and `divider`, plus an `ariaLabel` attribute on interactive nodes. The Web host maps each to the matching semantic element. Phase 3 hosts map them to native pickers, sheets, and separators.

### Browser UX & realtime `AppCmd`s

| Command | Meaning |
| --- | --- |
| `SetTheme` | Switch light / dark / system Apollo tokens. |
| `SetTimeout` / `CancelTimer` | One-shot timers that reply as typed events; cancel by id. |
| `Focus` / `ScrollTo` | Move focus or scroll to a keyed node. |
| `SetMeta` | Update `<title>` and allowlisted `<meta>` tags per route. |
| `RegisterShortcut` / `UnregisterShortcut` | Global keyboard shortcuts delivered as typed events. |
| `WsConnect` / `WsSend` / `WsClose` | Browser WebSocket client; frames return as typed events. |
| `SseConnect` / `SseClose` | Browser `EventSource` client for server-sent events. |

### `sal.manifest.json` `web` polish

- New `web` keys: `stylesheets` (extra CSS after `apollo.css`), `favicon`, and `description` (emitted as `<meta name="description">`).
- `dist/` always ships `404.html` and `_redirects` for deep-link fallback.

### `ChildKind::Str` container string ownership

- `sal-mir`, the native runtime, and the WASM heap model `String` elements inside `List` / `Map` / `Set` / `Queue` / `Pool` / `Own` as owned children (`ChildKind::Str`), so container release frees nested strings too.
- Result: **zero dynamic-string leaks** in long-running SPAs and native services, pinned by native ↔ WASM churn tests.

## Stage 4 · Flagship SAL Website SPA (`sal-demos/sal-site`)

Keep the demo website in the standalone `sal-demos` SACE repository (not inside the `sal` compiler repo) and deploy it to `https://sal-lang.pages.dev/` as a live, zero-server proof of the Phase 2 web and package stack:

| Route | Interactive pure-SAL features |
| --- | --- |
| `/` | Apollo-branded landing page, interactive code walkthroughs, and an embedded zero-alloc **Apollo Breaker** WASM canvas island. |
| `/benchmarks` | Filterable, sortable benchmark explorer (x86_64 and Apple Silicon; check vs. dev vs. release; SAL vs. Go, Zig, C, and Rust). |
| `/stdlib` | Instant client-side searchable browser across all `stdlib::*` modules, signatures, effects, and laws. |
| `/docs` | Zero-reload interactive guide and cheat-sheet viewer. |
| `/play` | Live interactive WASM demos and inspectable SAL source cards. |

## Planned web platform extensions (post-opening-page)

These four features follow the Stage 4 launch of `sal-lang.pages.dev`. Each one keeps the same invariants: pure-SAL apps, typed `AppCmd` / event boundaries, zero `innerHTML`, and fail-closed hosts.

### 1 · File picker & blob download

- **Architecture:** `AppCmd::PickFile(PickSpec)` opens the platform picker and replies with a typed event that carries `Bytes` (or UTF-8 `String`) plus a sanitized name and MIME type. `AppCmd::DownloadBlob(BlobSpec)` saves app-produced `Bytes` / `String` as a file. Phase 3 maps both to native file sheets on macOS, iOS, and Android.
- **Security invariants:** MIME and extension allowlists are required. Each pick has an explicit byte-size cap, and oversized files are rejected before they reach WASM. Filenames are sanitized (no path separators, control characters, or reserved names), and the host writes a safe `Content-Disposition`. Apps get zero ambient filesystem access: they only see bytes the user picked.
- **API sketch:**

  ```sal
  PickFile(PickSpec { accept: ["text/csv", ".csv"], maxBytes: 1_048_576, asText: true })
  DownloadBlob(BlobSpec { name: "report.csv", mime: "text/csv", data: csvBytes })
  ```

- **Verification gates:** Host tests reject disallowed MIME types and extensions, oversize files, and hostile filenames (`../`, NUL, `CON`). Binary and UTF-8 payloads round-trip byte-exactly in both directions. Invalid UTF-8 fails closed when `asText` is set.

### 2 · Build-time static pre-rendering (`sal build --target web --prerender`)

- **Architecture:** `sal-cli` runs the pure-SAL `salAppInit(route)` natively at build time for every route listed in `web.prerender`. It projects the resulting `sal-ui/v1` `UiTree` to sanitized static HTML with `<title>` / `<meta>` snapshots, writes one HTML file per route into `dist/`, and lets the WASM app take over on load. The result is instant First Contentful Paint and fully crawlable SEO.
- **Security invariants:** HTML is generated from the same attribute allowlist and text escaping as `dom.mjs`, with zero `innerHTML` and zero raw-HTML nodes. Pre-rendering requires `effects none` (no I/O at build time), and identical inputs produce byte-identical output.
- **API sketch:** `"web": { "prerender": ["/", "/benchmarks", "/stdlib"] }` plus `sal build --target web --prerender`.
- **Verification gates:** Pre-rendered DOM matches the first client render node-for-node, so take-over causes no flash and no re-mount. Escaping fuzz tests cover hostile strings. Rebuilds are byte-for-byte deterministic.

### 3 · Live-reload dev server (`sal dev`)

- **Architecture:** A zero-Node, pure-Rust localhost server inside `sal-cli`. It watches manifest sources and assets, re-runs incremental `--target web` builds on save (sub-100 ms target), serves `dist/` with SPA fallback, and pushes reload notifications over a tiny localhost SSE endpoint.
- **Security invariants:** The server binds to `127.0.0.1` only. It serves files only from `dist/` (no path traversal), and the reload script is injected in dev builds only, never into `sal build` output.
- **API sketch:** `sal dev [--manifest sal.manifest.json] [--port 8080] [--open]`.
- **Verification gates:** An edit-to-reload loop test, traversal and non-loopback rejection tests, a check that build errors show up in the browser and the terminal without killing the server, and a check that `sal build` output has zero dev-reload bytes.

### 4 · Native server-side WebSockets & SSE (`stdlib::http`, Phase 3)

- **Architecture:** RFC 6455 handshake, framing, and client-mask validation, plus streaming SSE responses in `stdlib::http`. Both run on Phase 3 structured fibers, so one server handles thousands of concurrent streams without blocking OS threads. They complement Phase 2's browser-side `Ws*` / `Sse*` commands, so a full-stack SAL app speaks one typed protocol at both ends.
- **Security invariants:** Strict handshake validation (`Sec-WebSocket-Key` / `Accept`, `Origin` allowlist), mandatory client masking, explicit frame-size and message-size caps, ping/pong timeouts, and bounded per-connection `Channel<T>` backpressure. Connections run over PQ-first TLS 1.3, and each stream is a linear handle that is closed exactly once.
- **API sketch:** `wsAccept(request) -> Result<WsConn, HttpError>`, `wsRecv(edit conn)`, `wsSend(edit conn, msg)`, and `sseStream(response) -> SseWriter` with `sseEvent(edit w, name, data)`, all under `effects [io, net]`.
- **Verification gates:** RFC 6455 conformance (Autobahn-style) and fuzzed frame parsing, a concurrent-stream soak at ≥ 10k connections with flat memory, and DST replay of fiber interleavings.

## Verification gates before moving to SACE Core

- **Zero-alloc regression check:** ✅ Apollo Breaker stays bit-for-bit `10,065 B`; Stage 3 zero-alloc chunks link `0` bytes of heap runtime (`335 B` verified).
- **Native ↔ WASM parity:** ✅ Stage 1 containers/stdlib and Stage 2A `sal-ui` `update` / `view` / `Route` / search tests match Cranelift JIT (`28/28` SAL tests & laws).
- **Platform neutrality:** ✅ `packages/sal-ui/` contains zero HTML, CSS, or browser API references.
- **Blind adversarial audits:** ✅ Stage 1 (2 audits resolved) + Stages 2–3 (2 audits resolved; live E2E SPA + lazy chunk boot verified in Node; WASM `List`/`UiTree` allocator churn verified flat at 2 pages).

[Roadmap](../ROADMAP.md) · [Documentation hub](../README.md) · [Future architecture](FUTURE_ARCHITECTURE.md)
