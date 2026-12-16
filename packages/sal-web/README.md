# `packages/sal-web`

Opt-in, zero-dependency ES2022 browser host runtime and pure SAL interop types for running SAL WASM modules on HTML `<canvas>` and WebAudio.

## Why `packages/sal-web/` lives outside `stdlib/`

`stdlib/` stays **100% pure SAL** with zero browser DOM, Canvas, or WebAudio FFI so standard library modules remain portable across native, embedded, PLC, server, and WASM targets. Browser integration is an opt-in host adapter that consumes linear memory and pure exported functions from any SAL WASM module.

## Contents

- [`types.sal`](./types.sal): Pure SAL (`effects none`) interop records (`WebInput`, `WebAudioTrigger`) and key bitmask constants/helpers (`keyLeftPressed`, `keyRightPressed`, `keyUpPressed`, `keyDownPressed`, `keyActionPressed`).
- [`sal_web.mjs`](./sal_web.mjs): Zero-dependency ES2022 browser runtime exporting `mountSalCanvas`, `createSalAudio`, and `KEY_*` bitmask constants (with modular internals in `render.mjs`, `input.mjs`, and `audio.mjs`).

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
| `width`, `height` | Logical framebuffer size (positive integers; defaults to canvas attributes) |
| `fixedHz`, `maxDtMs`, `maxSubSteps` | Fixed-timestep RAF accumulator settings (default `60`, `100`, `4`) |
| `initFn`, `stepFn` | Export name or JS callback `(sal, ...)` |
| `renderRgbaFn` (+ optional `rgbaPtr`) | Direct RGBA framebuffer mode via `Uint8ClampedArray` over `sal.memory` |
| `renderBandFn`, `paletteFn`, `bandHeight`, `paletteSize`, `paletteFormat`, `dynamicPalette` | Palette-indexed band streaming mode |
| `onFrame` | Optional `({ fps, frameMs, sal, statePtr, input, frame }) => void` |
| `onUserGesture` | Optional callback invoked on pointer/touch/key gestures (ideal for `audio.unlock()`) |

Returns `{ stop, sal, statePtr, canvas, ctx, getInput, triggerAction }`. Global `window` pointer, multi-touch (`touch.identifier`), and keyboard listeners are automatically cleaned up by `stop()`. Primary pointer down, touch start, action keys, and `triggerAction()` all set `input.action |= 1` (cleared once consumed by `stepFn`, or after `onFrame` when `stepFn` is omitted).

### `createSalAudio({ sampleRate = 44100, renderSampleFn, sal, pcmFormat = "i16", maxGain = 0.85, autoUnlock = true })`

- Configures `navigator.audioSession.type = "playback"` and primes a 1-sample silent buffer for reliable iOS Safari unlock.
- `autoUnlock = true` registers passive `pointerdown`, `touchstart`, and `keydown` listeners on `window` to unlock on the first user gesture (pass `autoUnlock: false` to unlock manually).
- `playTrigger({ patch, freqHz, gainQ10, durationMs }, customRenderFn?)`: synthesizes mono PCM samples directly from any SAL DSP function `fn(sampleIdx, sampleRate, patch, freqHz, gainQ10)` and plays them (sanitizing non-finite values and clamping to `[-1, 1]`).
- `playBuffer(bytePtr, sampleCount, { pcmFormat, memory })`: plays a validated, clamped pre-rendered PCM buffer directly from WASM linear memory.
- `unlock()`, `setMuted(bool)`, `isUnlocked()`, `getContext()`, `close()`.
