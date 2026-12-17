# SAL Dogfood Report: Building Apollo Breaker 3D (`--target wasm`)

Concrete developer-experience notes and compiler findings collected while building `apollo_breaker_fb.sal` — a 960×600, 128-color pure-SAL 3D parallax software renderer + FM sound synthesizer deployed to `https://sal-lang.pages.dev/`.

> **Update (Resolved — All 6 Compiler Issues #1–#6):** Every compiler issue below has since been resolved: (#1) shared checked-`i32` helper functions, `wasm/range.rs` interval elision, and `--proofs` proof-carrying elision eliminate inline overflow-check bloat; (#2) `const_shift_count` emits zero-trap literal shifts; (#3) `--release` / `--size` are accepted on `--target wasm` (Wave 4 MIR thinning passes `--release`, `--size`, `--proofs` run on demand while plain dev WASM builds stay on the fast path); (#4) `demote_private_fns` suppresses private exports and ABI wrappers; (#5) static `rodata` and the full lazy linear-memory heap shipped (`TargetProfile::WASM` matches Native row-for-row); and (#6) `--wasm-memory-pages <1..=1024>` shipped. Note that `apollo_breaker_fb.sal` (and its **`10,065 B`** Phase 2 Stage 1 measurement with `0` bytes of heap runtime) was an external dogfood app, not a checked-in `examples/` file. See [Phase 2 web & SPA plan](../design/PHASE_2_WEB_SPA.md).

## Summary

- **Overall feel:** Surprisingly smooth and productive. Sub-2 ms `sal check` / `sal test` / `sal build --target wasm` makes iterating feel faster than scripting languages, and `edit` parameters + value semantics give memory safety with zero borrow-checker friction and zero `unsafe`.
- **Headline result:** 576,000 HD 3D pixels/frame in **10,771 bytes (10.5 KB)** of pure SAL WebAssembly running at **~774 FPS** (`1.29 ms/frame`) in Node/V8.
- **Biggest surprise:** Switching bounded pixel/palette math from `+`/`-`/`*` to `wrappingAdd`/`wrappingSub`/`wrappingMul` cut the `.wasm` binary from **24,355 bytes → 10,771 bytes (-55.8%)** and boosted throughput from **446 FPS → 774 FPS (+73%)**.

---

## Compiler & Codegen Issues Discovered

### 1. Inline checked `Int32` arithmetic bloats `--target wasm` (~40 bytes per op)
- **Where:** `crates/sal-native/src/wasm/checked.rs` (`emit_sub64_checked_arith`)
- **What happens:** Every signed `Int32` `+`, `-`, and `*` widens both operands to `i64`, allocates/uses scratch locals, compares against `i32::MIN` and `i32::MAX` (two 6-byte `i64.const`s), branches to `unreachable`, and wraps back to `i32`.
- **Impact:** In `apollo_breaker_fb.sal`, ~350 bounded pixel/palette ops emitted **~13.5 KB** of repeated inline trap bytecode (`fbPal` alone was **3,967 bytes** with **124 trap ops**!).
- **Fix ideas:**
  - Factor checked `i32` add/sub/mul into shared 3-instruction internal WASM helper functions (or opt-in `--size` / `--release` for `--target wasm`).
  - Eliminate overflow traps when operands are statically bounded (e.g., `x & 127`, loop bounds `0..960`, `fbClamp` results).

### 2. Constant shift counts emit runtime bounds checks (~20 bytes per shift)
- **Where:** `crates/sal-native/src/wasm/bits.rs` (`store_checked_count`)
- **What happens:** Literal shifts like `x >> 8` or `y << 2` still allocate a local, compare `8 >= 32`, and emit a conditional `unreachable` trap at runtime.
- **Fix:** Skip `store_checked_count` when the RHS is a compile-time constant in `0..bit_width` (and reject out-of-range literal shifts at typecheck/MIR time).

### 3. `--release` and `--size` are rejected for `--target wasm`
- **Observed error:** `error: --release and --size are only supported for --target native`
- **Impact:** There is currently no optimizing / size-focused build profile for WebAssembly (no constant folding, CSE, dead-code elimination, or LLVM/Binaryen pass).

### 4. `private` functions are still exported and ABI-wrapped in WASM
- **Where:** `crates/sal-native/src/wasm/entry.rs`
- **Observed:** Inspecting `apollo_breaker_fb.wasm`'s export section showed all 9 `private function`s (`fbClamp`, `fbRgb`, `fbHitBrick`, `fbRectB`, `fbWordB`, `fbBackdropB`, `fbPaddleB`, `fbSin`, `fbSphereB`) exported in Section 7, and `fbBackdropB` + `fbPaddleB` each received extra ~129-byte ABI wrapper functions (`fn 20`, `fn 21`) despite being `private`.
- **Fix:** Only export public functions (plus `memory` and required ABI shims), and skip generating ABI wrappers for private helpers.

### 5. No static RODATA / module-level `const` tables in WASM
- **Observed:** Small immutable lookup tables (`font: Array<Int64, 7>`, brick RGB table `rows: Array<Int32, 5>`, UI palette `ui: Array<Int64, 5>`) had to be reconstructed inside function bodies instead of living once in the WASM `data` section.
- **Impact:** Extra bytecode size + repeated stack/array initialization on every call (`fbPal`, `fbWordB`).

### 6. Fixed 1-page (64 KB) initial WASM memory with no CLI sizing flag
- **Observed:** `memory` section is emitted with initial size `1` page (64 KB), shared with the shadow stack.
- **Impact:** A single 960×600 indexed framebuffer (576 KB) couldn't fit in linear memory without manual JS `memory.grow(...)` or streaming 20 scanline bands of `Array<UInt8, 28800>`. Adding `--wasm-memory-pages <n>` (or automatic sizing from static buffers) would remove this workaround for graphics/audio/data apps.

---

## Language Ergonomics & Friction Points

1. **Wrapping math is verbose for graphics/DSP:**
   - Replacing `a * b + c` with `wrappingAdd(wrappingMul(a, b), c)` made `apollo_breaker_fb.sal` noticeably harder to read. Concise operators (e.g., `&+`, `&-`, `&*` like Swift) or scoped `wrapping do ... end` blocks — combined with automatic range-check elimination — would make tight numeric code dramatically cleaner.
2. **Heavy integer casting between `for` indices (`Int`) and `Int32`:**
   - `for x in 0..960` binds `x: Int` (`Int64`), while pixel/WASM math uses `Int32` and `arrayGet`/`arraySet` require `Int`. Tight loops required constant `x as Int32`, `0 as Int32`, and `(rowOff + x32) as Int` casts (~25–30% of numeric code volume).
3. **No single-line conditional expression (`if/else`):**
   - Because `if ... else ... end` always spans 5 formatted lines, short value selections (`if flag { a } else { b }`) rapidly consume container line budget (450-line SACE cap) and incentivize obscure branchless arithmetic tricks.
4. **No `+=` / `-=` / `*=` or `arr[i]` indexing sugar:**
   - `arrayGet(arr, i)` / `arraySet(edit arr, i, v)` and `s.frame = s.frame + 1` are clear and unambiguous, but `arr[i]` and compound assignment would make systems/graphics code much tighter and easier to scan.

---

## What Worked Exceptionally Well

- **2 ms edit-check-test-build loop:** Zero waiting; feels like a REPL with static safety.
- **Zero-GC, zero-bundler WASM output:** `sal build --target wasm` emits a clean `.wasm` + `.wasm.mjs` pair that runs straight in desktop & mobile browsers.
- **`edit` mutability without lifetimes:** Passing `edit s: FbState` and `edit fb: Array<UInt8, 28800>` across helpers felt completely natural with zero lifetime gymnastics.
- **Built-in pure tests (`test "..." effects none`):** Fast, deterministic sanity checks right alongside the engine code.
