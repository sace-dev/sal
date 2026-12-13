<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Prove and test SAL programs

SAL combines native unit tests, shrinking property tests over `law` specifications, multi-tier formal verification (Tier 0, Bitwuzla/Z3 SMT, Lean 4.36 kernel), and proof-carrying LLVM builds.

**Prerequisites:** Rust 1.96 or later from the repository root (`cargo run -p sal-cli -- ...`). Optional external tools unlock higher proof tiers and optimized builds: `bitwuzla` (`$SAL_BITWUZLA`) and `z3` (`$SAL_Z3`) for SMT, Lean `v4.36.0` (`$SAL_LEAN` or `elan`) for kernel proofs, and `clang` (`$SAL_CLANG`) for `--release` builds.

## 1. Unit tests and property-based laws (`sal test`)

Write `test "name"` blocks with `assert(cond)` / `assertEq(a, b)` for concrete cases, and `law` declarations with `requires`, `let`, `ensures`, and bounded quantifiers (`forall i in a..b => ...`, `exists j in a..b => ...`) for universal properties:

```sal
function clamp100(x: Int32) returns Int32
  effects none
  ensures result >= 0 and result <= 100
do
  if x < 0
    return 0
  end
  if x > 100
    return 100
  end
  return x
end

test "clamp boundaries"
  assertEq(clamp100(-5), 0)
  assertEq(clamp100(42), 42)
  assertEq(clamp100(250), 100)
end

law clampInRange(x: Int32)
  let y = clamp100(x)
  ensures y >= 0 and y <= 100
end
```

Run tests and laws natively on the Cranelift JIT:

```bash
cargo run -p sal-cli -- test clamp.sal
cargo run -p sal-cli -- test --filter clamp --prop-cases 5000 --prop-seed 0x5c6f0a4b1e2d3c4f clamp.sal
```

| Flag | Default | Purpose |
| --- | --- | --- |
| `--filter <substr>` | all | Run only `test` and `law` items whose qualified name contains `<substr>`. |
| `--prop-cases <n>` | `1000` | Random boundary-biased inputs per non-exhaustive `law`. |
| `--prop-seed <0xhex\|u64>` | fresh | Fix RNG seed to replay a counterexample deterministically. |
| `--exhaustive-limit <n>` | `4096` | Enumerate every input when a law's domain size is `<= n`. |
| `--no-prop-cache` | off | Skip reading/writing `.sal-cache/regressions/`. |

Expected output prints one status line per item (`PASS test`, `EXHAUSTED law`, `PASS law`, or `FAIL law`) and exits `0` iff zero selected items fail:

```text
PASS test  clamp boundaries
PASS law   clampInRange (1000 cases, 0 discarded)
laws: 0 exhausted, 1 passed, 0 failed, 0 skipped in 1.2 ms (compile 2 ms)
2 passed, 0 failed
```

When a `law` fails, `sal test` shrinks the counterexample to minimal SAL literals, prints an exact `replay:` command, and persists the failing input in `.sal-cache/regressions/` next to the source file so future runs replay regressions first:

```text
FAIL law   broken (shrunk in 16 steps, seed 0x5c6f0a4b1e2d3c4f)
    a = 100
    failure: ensures clause 1 of 1 is false
    replay: sal test --filter broken --prop-seed 0x5c6f0a4b1e2d3c4f file.sal
```

> [!IMPORTANT]
> Passing `sal test` — even `EXHAUSTED` on a small domain or thousands of sampled cases — records `tested`, never a mathematical proof. Use `sal prove` to discharge obligations formally.

## 2. Multi-tier formal proving (`sal prove`)

`sal prove` lowers pure functions and laws to `FIR` and checks every obligation site (overflow, shift, division, cast, bounds, callee `requires`, function `ensures`, and law `ensures`) in ascending cost order:
1. **Property pre-filter (~5 ms):** JIT law harnesses catch broken laws with shrunk counterexamples before solving.
2. **Tier 0 (`tier0`):** In-process interval and condition-refinement prover discharges trivial obligations in microseconds.
3. **SMT pool (`smt1` / `smt2`):** Persistent `bitwuzla` and/or `z3` workers solve remaining SMT-LIB2 obligations; every `sat` model is replayed on the `FIR` reference interpreter before refuting anything.
4. **Lean 4 kernel (`kernel`):** With `--lean`, upgrades remaining coverable obligations via the Lean 4.36 kernel.

```bash
cargo run -p sal-cli -- prove clamp.sal
cargo run -p sal-cli -- prove --solver cross --lean --jobs 4 --timeout-ms 10000 --emit-facts clamp.facts clamp.sal
```

| Flag | Default | Purpose |
| --- | --- | --- |
| `--solver auto\|rust\|bitwuzla\|z3\|cross` | `auto` | `rust`: Tier 0 + pre-filter only; `cross`: require both `bitwuzla` and `z3` for `smt2`; `auto`: use whichever are installed. |
| `--jobs <N>` | `min(cores, 8)` | Parallel SMT worker count. |
| `--timeout-ms <N>` | `10000` | Per-obligation SMT (and Lean) timeout in milliseconds. |
| `--lean` | off | Invoke Lean 4.36 to upgrade obligations to `kernel` trust. |
| `--json` | off | Emit NDJSON (one JSON line per obligation, then a `summary` line). |
| `--emit-facts <path>` | off | Write HMAC-signed `sal-proved-facts/1` for `sal build --release --proofs`. |
| `--cache-dir <dir>` / `--no-cache` | `.sal-cache` | Override or disable the authenticated proof cache. |
| `--entry <fn>` | all | Repeatable; restrict proving to functions/laws reachable from `<fn>`. |

Expected human output lists one line per obligation (`<owner>#s<site>`) plus a summary line (pass `--json` for machine-readable NDJSON):

```text
PROVED  kernel clamp100#s0  ensures clause 0
PROVED  kernel clampInRange#s0  ensures clause 0
prove: 2 obligations: 2 proved (2 kernel), 0 refuted, 0 unknown; 0 cached, 0 skipped in 410.3 ms
```

**Verdicts & exit codes:**
- `PROVED kernel` (`Kernel`) and `PROVED tier0` (`Tier0`): mathematically certified; eligible for default release check elision.
- `PROVED smt2` (`Smt2`) and `PROVED smt1` (`Smt1`): proved by two agreeing SMT solvers (`smt2`) or one (`smt1`).
- `REFUTED`: counterexample found (annotated `replayed` when reproduced on the FIR interpreter).
- `UNKNOWN`: timed out or beyond solver reach (reported as a line, **not** a fatal exit).
- **Exit status:** `0` when zero obligations are refuted and zero soundness errors occur; non-zero on any `REFUTED` obligation, soundness error, or CLI/check failure.

**Authenticated proof cache:** Decided verdicts (never `UNKNOWN`) are stored in `.sal-cache/proofs/v1/` next to the source file and MAC'd with HMAC-SHA256 under a per-user 32-byte key (`$SAL_CACHE_KEY_FILE`, else `~/.config/sal/cache.key`, created mode `0600`). Tampered or foreign cache entries fail closed and are re-verified automatically.

## 3. Lean 4.36 extraction and kernel proofs (`sal emit lean`)

Extract a module's pure `FIR` fragment to a self-contained Lean 4.36 file with the proved `SalRt` prelude and theorems under `«$SalProof»` (never emitting `sorry`, `native_decide`, or `bv_decide`):

```bash
cargo run -p sal-cli -- emit lean --prove clamp.sal -o clamp.lean
```

Expected output reports theorem count, mode, elapsed time, and the exact axioms used:

```text
proved 2 theorem(s) with lean (kernel mode) in 385 ms
axioms: Classical.choice, Quot.sound, propext
```

- `--prove` / `--prove=kernel`: runs Lean in an isolated scratch copy and fails unless every theorem type-checks using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `--prove=native`: also permits compiler-trust axioms (`Lean.ofReduceBool`, `Lean.trustCompiler`).
- `--allow-unproved`: emits automatic obligations as `def .._obligation : Prop` instead of failing (never `sorry`).
- `--entry <fn>` and `-o out.lean`: tree-shake before extraction and write the `.lean` file to disk.

**Companion manual proofs:** Attach a hand-written Lean theorem to a `law` with `proof lean A.B.thm` (or `proof tested` to keep a law test-only; `proof auto` is the default):

```sal
law customProperty(x: UInt32)
  ensures x == x
  proof lean MyProofs.Custom.property_holds
end
```

**Toolchain resolution:** `sal` looks for `$SAL_LEAN`, then `~/.elan/bin/lean +leanprover/lean4:v4.36.0`, then `lean` on `PATH`.

## 4. Proof-carrying release builds (`sal build --release --proofs`)

Use signed proof facts to eliminate proven overflow, bounds, and contract traps from LLVM `-O3` / `-Oz` native objects without changing semantics:

```bash
# 1. Prove and emit HMAC-signed facts (per-function FIR hashes + trust levels)
cargo run -p sal-cli -- prove --lean --emit-facts clamp.facts clamp.sal

# 2. Build release object eliding certified (Kernel / Tier0) checks
cargo run -p sal-cli -- build --release --proofs clamp.facts clamp.sal -o clamp.o

# Optional: also elide two-solver SMT facts (`Smt2`)
cargo run -p sal-cli -- build --release --proofs clamp.facts --elide=smt clamp.sal -o clamp.o

# 3. Inspect the exact LLVM IR with proved checks removed
cargo run -p sal-cli -- emit llvm --proofs clamp.facts clamp.sal
```

Expected build output prints the exact checks elided before the artifact summary:

```text
  proved contract checks elided: clamp100 ensures 0
  proved body checks elided: none
Built `clamp.o` (1424 bytes)
  [target: aarch64-macos (clang `...`) | check: 120 µs | SAL-MIR + LLVM -O3 compile: 45200 µs]
```

`sal build` verifies both the HMAC signature (under the per-user cache key) and each function's `FIR` content hash. Unsigned, tampered, foreign, or stale facts (after editing a function) fail closed with a warning and elide **nothing**.

## Troubleshooting

- **Missing external solvers or Lean:** Set `$SAL_BITWUZLA`, `$SAL_Z3`, `$SAL_LEAN`, or `$SAL_CLANG`, or add them to `PATH`. `sal prove --solver auto` falls back gracefully to Tier 0 when no SMT binary is installed.
- **Cache key permission error:** If `sal prove` or `sal build --proofs` refuses `~/.config/sal/cache.key` as group- or world-accessible, run `chmod 600 ~/.config/sal/cache.key` (symlinks are also refused).
- **Stale facts (`hash mismatch`, `elided: none`):** Re-run `sal prove --lean --emit-facts <facts> <path>` after editing source code so `FIR` hashes match.
- **`FAIL law ... too many discarded inputs`:** Widen or tighten parameter types (for example `UInt16` instead of an unconstrained `Int` with narrow `requires`) so random sampling hits valid inputs.
- **Skipped laws under `--entry`:** `sal prove` and `sal emit lean` print a note naming laws excluded by `--entry`; pass `--entry <lawName>` or omit `--entry` to include them.

[How SAL verifies its core](../explanation/FORMAL_VERIFICATION.md) · [Why safety drives speed](../explanation/SAFETY_DRIVES_SPEED.md) · [Proof-carrying compilation](../papers/PROOF_CARRYING_COMPILATION.md)
