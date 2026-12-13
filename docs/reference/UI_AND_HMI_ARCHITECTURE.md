<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL UI and industrial HMI architecture

Use this reference for the planned boundary between SAL screen logic and platform hosts. **Phase 0 (live)** includes projection examples for [gauge updates](../../examples/hmi_demo.sal) and [PLC interlock logic](../../examples/plc_interlock.sal). The UI runtime, host bridges, and HMI deployment controls are **Phase 3 (planned)**. [Roadmap](../ROADMAP.md)

## Screen boundary

The UI library defines a typed `UiNode` tree and a flat `DrawCmd` buffer. SAL's language, core runtime, and core proofs stay domain-agnostic. Platform hosts render the view and own input, scheduling, and device I/O. The library API uses typed nodes and styles rather than adding HTML, JSX, or CSS syntax to SAL.

| Pure function | Responsibility |
| --- | --- |
| `update(edit state: AppState, action: Action)` | Apply a typed action deterministically. |
| `tick(edit state: AppState, elapsed: Millis)` | Step stored animation values using explicit elapsed time. |
| `view(read state: AppState) returns UiNode` | Build a view from current state. |
| `renderCanvas(read state: AppState, read tags: TagFrame, edit draw: DrawBuf)` | Write immediate-mode drawing commands to a caller-provided buffer. |

Controls emit an `Action` choice value. Replay uses the same update function with recorded actions and time steps.

## UI and graphics

| Component | Planned contract |
| --- | --- |
| Layout | `Row`, `Col`, `Stack`, and `Scroll` with typed gap, padding, alignment, and growth. |
| Controls | `Box`, `Text`, `Button`, `Input`, and `Canvas`. |
| Style | Typed color, radius, spacing, border, shadow, opacity, and font size with composable presets. [Apollo assets](BRAND.md) |
| Animation | Interrupted springs preserve current value and velocity. Tweens store endpoints, elapsed time, duration, and easing. A caller can sample recorded inputs at fixed times. |
| Browser host | Map layout and controls to native DOM elements for keyboard input and accessibility. Read the WASM drawing buffer through a typed array view. Fall back from WebGPU to WebGL2 to Canvas 2D as available. |
| Mobile and desktop hosts | Project the same view through SwiftUI or Jetpack Compose. Render drawing commands through Metal, Vulkan, wgpu, or a software rasterizer. |
| React integration | Mount a WASM-backed view with `SalMount` or `SalHmiCanvas`. Keep tag-driven draws within the host and forward typed `onAction` callbacks. |

## Industrial HMI deployment

1. **Artifact.** Publish a compiled WASM screen and a static manifest enumerating readable tags and allowable `PlcCommand` variants. Sign the WASM bytes and manifest hash together with Ed25519. Verify the signed artifact before loading. Instantiate the module with explicit host imports.
2. **Display contract.** `renderHmi` reads a `TagFrame`, writes drawing commands, returns `Unit`, and has no command capability. The host supplies only the imports needed for the display. The module receives no ambient network, browser storage, or session credentials.
3. **Operator intent.** The trusted host evaluates operator input and issues a single-use `must record UserGesture`. A separate `onClick` consumes the gesture using `take` and can return `Option<PlcIntent>`. A trusted browser event is one host input signal. Authorization remains a backend decision.
4. **Command boundary.** The backend verifies the artifact and manifest, checks operator RBAC and command membership, and enforces physical safety interlocks with the PLC. The screen returns an intent for authorization.
5. **Replay.** Record tag values, `Good`/`Stale`/`Faulted` quality, timing, and relevant actions. Replay the same input stream through the pure screen core to reproduce its draw commands. Pixel fidelity also depends on the renderer and its configuration.

[Documentation hub](../README.md) · [Language specification](SPEC.md)
