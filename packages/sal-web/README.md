# `packages/sal-web`

Opt-in, zero-dependency ES2022 browser host runtime and pure SAL interop types for running SAL WASM modules on HTML `<canvas>` and WebAudio.

## Why `packages/sal-web/` lives outside `stdlib/`

`stdlib/` stays **100% pure SAL** with zero browser DOM, Canvas, or WebAudio FFI so standard library modules remain portable across native, embedded, PLC, server, and WASM targets. Browser integration is an opt-in host adapter that consumes linear memory and pure exported functions from any SAL WASM module.

## Contents

- [`types.sal`](./types.sal): Pure SAL (`effects none`) interop records (`WebInput`, `WebAudioTrigger`) and key bitmask constants/helpers (`keyLeftPressed`, `keyRightPressed`, `keyUpPressed`, `keyDownPressed`, `keyActionPressed`).
- [`sal_web.mjs`](./sal_web.mjs): Zero-dependency ES2022 browser runtime exporting `mountSalCanvas`, `createSalAudio`, and `KEY_*` bitmask constants (with modular internals in `render.mjs`, `input.mjs`, and `audio.mjs`).
- [`apollo.css`](./apollo.css) stylesheet suite: Apollo design tokens and `sal-ui/v1` base layout styles (`apollo.css`), semantic form/dialog controls (`apollo_forms.css`), and full-bleed GPU island framing (`apollo_gpu.css`).
## Quick Start (~15 lines)

### 1. Build your SAL module to WebAssembly

```bash
sal check app.sal
sal build --target wasm app.sal -o app.wasm
```

### 2. Mount on `<canvas>` + WebAudio in the browser

```html
<canvas id="screen" width="320" height="240"></canvas>
<script type="module">
  import { mountSalCanvas, createSalAudio } from "./packages/sal-web/sal_web.mjs";

  const audio = createSalAudio({ sampleRate: 44100 });
  const app = await mountSalCanvas({
    canvas: "#screen",
    wasmUrl: "./app.wasm",
    fixedHz: 60,
    initFn: "init",
    stepFn: "step",
    renderRgbaFn: "renderRgba", // Direct Uint8ClampedArray view of sal.memory
    onUserGesture: () => audio.unlock(),
    onFrame: ({ fps, frameMs, sal, statePtr }) => {
      const dur = sal.pollAudioDurationMs?.(statePtr) ?? 0;
      if (dur > 0) {
        audio.playTrigger(
          { patch: sal.pollAudioPatch(statePtr), freqHz: sal.pollAudioFreqHz(statePtr), gainQ10: 768, durationMs: dur },
          sal.renderAudioSample,
        );
      }
    },
  });
</script>
```

### Palette-Indexed Band Streaming Mode

For memory-constrained or retro palette engines, pass `renderBandFn` + `paletteFn` instead of `renderRgbaFn`:

```js
const app = await mountSalCanvas({
  canvas: "#screen",
  wasmUrl: "./app.wasm",
  width: 320,
  height: 200,
  bandHeight: 20,
  paletteFormat: "rgb24", // "rgb24" (0xRRGGBB), "rgba32", or "abgr32"
  paletteFn: "paletteColor",
  renderBandFn: "renderBand", // returns byte ptr to width * rows palette indices
  stepFn: "step",
});
```

## API Overview

### `mountSalCanvas(options)`

| Option | Description |
| --- | --- |
| `canvas` | `<canvas>` element or CSS selector string |
| `wasmUrl` / `wasmBytes` / `instance` / `exports` | WASM module source |
| `wasmImports` | Optional custom WebAssembly imports object merged during instantiation |
| `width`, `height` | Logical framebuffer size (positive integers; defaults to canvas attributes) |
| `fixedHz`, `maxDtMs`, `maxSubSteps` | Fixed-timestep RAF accumulator settings (default `60`, `100`, `4`) |
| `initFn`, `stepFn` | Export name or JS callback `(sal, ...)` |
| `renderRgbaFn` (+ optional `rgbaPtr`) | Direct RGBA framebuffer mode via `Uint8ClampedArray` over `sal.memory` |
| `renderBandFn`, `paletteFn`, `bandHeight`, `paletteSize`, `paletteFormat`, `dynamicPalette` | Palette-indexed band streaming mode |
| `touchAction`, `preventKeyScroll` | Input ergonomics: CSS `touch-action` override on the canvas and whether arrow/space keys suppress page scrolling |
| `onFrame` | Optional `({ fps, frameMs, sal, statePtr, input, frame }) => void` |
| `onUserGesture` | Optional callback invoked on pointer/touch/key gestures (ideal for `audio.unlock()`) |

Returns `{ stop, sal, statePtr, canvas, ctx, getInput, triggerAction }`. Global `window` pointer, multi-touch (`touch.identifier`), and keyboard listeners are automatically cleaned up by `stop()`. Primary pointer down, touch start, action keys, and `triggerAction()` all set `input.action |= 1` (cleared once consumed by `stepFn`, or after `onFrame` when `stepFn` is omitted).
### `createSalAudio({ sampleRate = 44100, renderSampleFn, sal, pcmFormat = "i16", maxGain = 0.85, autoUnlock = true })`

- Configures `navigator.audioSession.type = "playback"` and primes a 1-sample silent buffer for reliable iOS Safari unlock.
- `autoUnlock = true` registers passive `pointerdown`, `touchstart`, and `keydown` listeners on `window` to unlock on the first user gesture (pass `autoUnlock: false` to unlock manually).
- `playTrigger({ patch, freqHz, gainQ10, durationMs }, customRenderFn?)`: synthesizes mono PCM samples directly from any SAL DSP function `fn(sampleIdx, sampleRate, patch, freqHz, gainQ10)` and plays them (sanitizing non-finite values and clamping to `[-1, 1]`).
- `playBuffer(bytePtr, sampleCount, { pcmFormat, memory })`: plays a validated, clamped pre-rendered PCM buffer directly from WASM linear memory.
- `unlock()`, `setMuted(bool)`, `isUnlocked()`, `getContext()`, `close()`.

## SPA runtime (`sal-ui/v1`): commands, lazy chunks & `mountSalApp`

- [`app.mjs`](./app.mjs): `mountSalApp({ root, sal | wasmUrl, bridgeUrl, initialPath, islands, router, chunks, manifestUrl, cmdOptions, win, doc })` adds `sal-root` to `root`, instantiates the generated `<app>.wasm.mjs` bridge (`instantiateSal`; relative `wasmUrl` / `bridgeUrl` resolve against `document.baseURI`) unless `sal` is passed, calls `sal.salAppInit(path)`, patches the DOM with `patchTree` (`./dom.mjs`), binds delegated events + the SPA router (`./router.mjs`), runs each frame's `AppCmd`s, and feeds replies back through `sal.salAppEvent(JSON.stringify(ev))`. Pure-functional apps export a 2-arg `salAppEvent(state, eventJson)` instead: the runtime keeps the last string `frame.state` (initially `""`) and passes it back with every event (1-arg apps are detected via `salAppEvent.length` and keep working). Returns `{ dispatch, navigate, destroy, islands, chunks, sal, tree, trapped, appState }`; a `WebAssembly.RuntimeError` trap stops the app (`trapped === true`).
- [`cmds.mjs`](./cmds.mjs): `createCommandRunner({ root, win, doc, storage, idb, fetchImpl, router, chunkLoader, clipboard, allowExternalFetch = false, allowedOrigins = [], kvPrefix = "sal:", dbName = "sal_app_db", maxResponseBytes, timeoutMs, dispatch, isLive, WebSocketImpl, EventSourceImpl, setTimeoutImpl, clearTimeoutImpl })` returns `{ run(cmd) -> Promise<SalEvent | null>, dispose() }`; timers, shortcuts and sockets push later events through `dispatch` while `isLive()`.
- [`islands.mjs`](./islands.mjs) (loader in [`chunks.mjs`](./chunks.mjs), re-exported): `createChunkLoader({ fetchImpl, instantiateImpl, importImpl, chunks, manifestUrl })` (`loadWasmChunk`, `loadModuleChunk`, `loadChunk`, `prefetchChunk`, `evictChunk`) and `createIslandRegistry(handlers, { chunkLoader })` (`register`, `mount`, `update`, `unmount`, `unmountAll`).
- Internals stay in small focused modules: [`app_loop.mjs`](./app_loop.mjs) (event queue, `parseFrame`, `normalizeEvent`), [`cmds_util.mjs`](./cmds_util.mjs), [`cmds_store.mjs`](./cmds_store.mjs) (kv + cookies), [`cmds_idb.mjs`](./cmds_idb.mjs), [`cmds_http.mjs`](./cmds_http.mjs), [`cmds_ux.mjs`](./cmds_ux.mjs), [`cmds_shortcuts.mjs`](./cmds_shortcuts.mjs), [`cmds_realtime.mjs`](./cmds_realtime.mjs), plus the [`apollo.css`](./apollo.css) / [`apollo_forms.css`](./apollo_forms.css) / [`apollo_gpu.css`](./apollo_gpu.css) stylesheet suite.

```js
import { mountSalApp } from "./packages/sal-web/app.mjs";
const app = await mountSalApp({ root: "#app", wasmUrl: "./app.wasm", islands: { play: (el, { exports }) => startGame(el, exports) } });
```
### Event loop guarantees

All host events (delegated DOM events, `route`, async command replies) go through one FIFO queue drained by a single pump, so WASM is never re-entered while `salAppInit` / `salAppEvent` is on the stack; storms beyond 256 events per pump yield to the browser, and while 512 events are queued new ones are dropped (`dispatch` returns `false`, `onError` fires once per burst) so a runaway socket cannot exhaust memory. Unknown event kinds are dropped (the SAL decoder fails closed on them), frames must be `v === 1`, an empty-string frame means "no change", and at most 64 commands run per frame (overflow commands that expect a reply get `ok: false, status: 429`). Nothing runs after `destroy()`.

### `AppCmd` -> `SalEvent` replies

| Command | Reply `kind` | Behaviour |
| --- | --- | --- |
| `kv_get` / `kv_set` / `kv_del` | `kv` | `localStorage` keys prefixed with `kvPrefix`; missing key, quota or private-mode `SecurityError` -> `ok: false` |
| `db_get` / `db_put` / `db_del` / `db_list` | `db` | Lazy IndexedDB open, stores created on demand (serialized version bumps), names `[A-Za-z0-9_-]{1,64}`; `db_list` value is a JSON array of keys; no IndexedDB -> `ok: false` |
| `http_fetch` | `http` | `GET`/`POST`/`PUT`/`DELETE` only; same-origin by default (`allowExternalFetch` / `allowedOrigins` widen it); `javascript:`/`file:`/`data:`, credentials-in-URL are rejected; redirects are never followed (`ok: false`) unless `allowExternalFetch`, and then off-origin final URLs are still rejected; `status` is the HTTP status; responses over `maxResponseBytes` (4 MiB) or `timeoutMs` (15 s) -> `ok: false` |
| `cookie_get` / `cookie_set` | `cookie` | RFC 6265 token names only, URL-encoded values, always `Path=/; SameSite=Lax` (+ `Secure` on `https:`), `maxAge`: omitted or negative = session cookie, `0` deletes, `N > 0` capped at 400 days; a write the browser silently drops replies `ok: false` |
| `clipboard_copy` | `clipboard` | `navigator.clipboard.writeText` |
| `navigate`, `title`, `prefetch_chunk` | none | Router `navigate` (internal `/` paths only), `document.title`, `chunkLoader.prefetchChunk` |
| `set_theme` | none | `value` `dark` / `light` / `system` (`prefers-color-scheme`) -> `data-sal-theme` on `<html>` and `root` |
| `set_timeout` / `cancel_timer` | `timer` | `ms` clamped to `0..=3600000`, same `id` replaces, max 64 pending (`ok: false, status: 429`); cleared by `destroy()` |
| `focus` / `scroll_to` | none | Exact `data-sal-id` (or `id` for `#x`) attribute compare, never a CSS selector; `scroll_to` `target` is `top`, `#id` or `id:<data-sal-id>`, `value` `auto` / `smooth` |
| `set_meta` | none | `key` in `description`, `theme-color`, `robots`, `og:title`, `og:description`, `og:image`; content control chars stripped, capped at 512 |
| `shortcut_add` / `shortcut_del` | `key` | `value` combo such as `escape`, `mod+k`, `mod+/`, `shift+?` (normalized: lowercase, sorted `alt`/`ctrl`/`meta`/`mod`/`shift`; `mod` = Cmd or Ctrl), max 64; one lazy `keydown` listener; plain keys are ignored while typing in inputs / `contentEditable` (`escape` and chords still fire); reply `value` is the combo |
| `ws_connect` / `ws_send` / `ws_close` | `ws` | See realtime below |
| `sse_connect` / `sse_close` | `sse` | See realtime below |

Every reply has the exact shape `{ kind, id, value, checked: false, ok, status }` (`status` is `0` except for `http`, `ws`, `sse` and overflow `429`s).

### Realtime: WebSocket + SSE

`ws_connect` / `sse_connect` (`id`, `url`) resolve `url` against the page: relative paths like `/ws/live` become `wss:` on `https:` pages (`ws:` on `http:`); insecure `ws:` / `http:` from `https:` pages, credentials in the URL, control characters and other schemes are rejected, and connections are same-origin unless `allowExternalFetch` / `allowedOrigins` widen it (as for `http_fetch`). At most 8 sockets + event sources are open; reconnecting an `id` replaces (and silences) the old one. Events: `open` -> `status: 1`, text `message` -> `value: data, status: 2` (over 1 MiB UTF-8 closes it with `ok: false, status: 413`), WebSocket `close` -> `value: reason, ok: wasClean, status: 3`, errors / blocked URL / cap -> `ok: false, status: 0`. `ws_send` (`id`, `value`) needs an open socket and a <= 1 MiB payload; `ws_close` / `sse_close` close without further events, and `destroy()` closes everything and ignores late callbacks. Tests inject `WebSocketImpl` / `EventSourceImpl` through `cmdOptions`.

### Lazy chunks & islands

Chunk URLs must be relative or same-origin `http(s)`. Concurrent `loadWasmChunk(url)` calls share one in-flight promise and the instantiated result is cached (failures are evicted so retries work); `instantiateStreaming` falls back to `arrayBuffer()` when the server sends the wrong MIME type. Custom `extraImports` bypass the cache. A `chunks` map (`{ breaker: { wasm: "./chunks/breaker.wasm", bridge: "./chunks/breaker.wasm.mjs" } }`) or `manifestUrl` (`web-manifest.json`, loaded on first use; `loader` is accepted for `bridge`) maps logical names to files, and a chunk with a bridge instantiates via the bridge's `instantiateSal(bytes)` (raw `WebAssembly.instantiate` only without one). `prefetchChunk(url)` fetches bytes once per URL without instantiating or executing modules; prefetched bytes are released once instantiated. Island mounters (registered, or a `.mjs` chunk's `mount`/`default` export) may return a cleanup function or `{ update?(node), unmount? | cleanup? | destroy? }`: `update` receives the new node when a re-render keeps the island, and the cleanup runs exactly once on unmount, also when the unmount races a pending mount.

### Built-in `sal-gpu` island (WebGPU first, WebGL fallback)

A pure-SAL app emits `island(tree, "sal-gpu", configJson, style)`; the registry resolves `sal-gpu` to [`gpu.mjs`](./gpu.mjs) `mountSalGpu` (a registered handler of the same name wins) and treats a JSON `chunk` as config, not a URL. Config keys (defaults in [`gpu_sim.mjs`](./gpu_sim.mjs) `GPU_DEFAULTS`): `shader`, `sim` (loaded as chunk `sim` or `./<sim>.wasm`), `mode` (`fragment` | `points`), `statePtr`, `paramsPtr` / `paramsFloats` (<= 64), `texPtr` / `texW` / `texH`, `vertsPtr` / `vertsCount`, `preset`, `flags`, `palette`, `action` / `actionSeq`, `fade`, `stepFn` / `initFn` / `pointerFn` / `actionFn` / `renderFn` and `bg`. Pointers may be numbers or the name of a zero-arg export returning one. When `navigator.gpu` yields an adapter, device and `webgpu` context, `./shaders/<shader>.wgsl` is used ([`gpu_wgsl.mjs`](./gpu_wgsl.mjs)); otherwise, or when the WGSL fails, a fresh canvas gets `webgl2` / `webgl` and `./shaders/<shader>.glsl` ([`gpu_webgl.mjs`](./gpu_webgl.mjs)). Both see `u_meta = (time, aspect, mx, my)`, `u_ctrl = (down, preset, flags, dpr)` `u_params[16]` read in place from WASM memory and (WebGPU, to size point quads) `u_view = (w, h, 1/w, 1/h)` in one 304-byte block, plus an optional `sal_tex` (`rgba8unorm`, linear) uploaded once per frame from `texPtr`. Points mode uploads `vertsCount` x `vec4` from `vertsPtr`, draws them additively (WebGPU: 6 vertices per instance; GLSL: `#pragma sal-fragment` splits vertex / fragment) and fades the previous frame by `fade` for trails ([`gpu_points.mjs`](./gpu_points.mjs)). Input ([`gpu_input.mjs`](./gpu_input.mjs)) forwards normalized pointer down / move / up plus tap, double-tap, long-press, pinch and wheel actions to the sim. A re-render that keeps the island calls `update(node)`: `preset` / `flags` / `actionSeq` apply in place (same canvas, context and sim), and `shader` / `mode` / size changes rebuild only the pipeline. Telemetry is written every 500 ms to `data-sal-gpu-stats`, to a `[data-sal-id="gpu-tele"]` node and as a `sal-gpu-stats` event. Shaders are pure SAL: manifest `web.shaders` (`{"fx": {"entry": "fx.sal", "stage": "fragment" | "points"}}`) builds `shaders/<name>.wgsl` + `.glsl` (GLSL ES 3.00) from `shade` (fragment) or `shadePoint` + `shadeDot` (points); `sal emit wgsl|glsl --stage=...` prints them. `web.fullscreen: true` pins the viewport and tags `<body class="sal-gpu-fullscreen">`. [`apollo_gpu.css`](./apollo_gpu.css) makes the island a full-bleed safe-area stage and floats the next sibling (wordmark, `.sal-gpu-hud`) and the last sibling (glass pill, `.sal-gpu-pill`) over it.
### Tests

```bash
sgp test -- node packages/sal-web/tests/cmds_test.mjs
sgp test -- node packages/sal-web/tests/dom_test.mjs
sgp test -- node packages/sal-web/tests/gpu_test.mjs
```
