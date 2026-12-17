# SAL Benchmarks

Every compile-speed and runtime number in the main [`README.md`](../README.md) is backed by open, reproducible source files in this directory so anyone can inspect the exact code for every language and verify there are zero shortcuts or free passes.

## Files

- **Runtime & single-file / Stdlib suite (`bash benchmarks/run.sh`):**
  - [`bench.sal`](bench.sal) — SAL implementation (5 kernels + contracts)
  - [`bench.c`](bench.c) — C equivalent (`clang -O3`, unchecked)
  - [`bench.rs`](bench.rs) — Rust equivalent (`rustc -O -C overflow-checks=on` for apples-to-apples overflow safety)
  - [`bench.go`](bench.go) — Go native equivalent (`//go:noinline` + atomic runtime inputs + best-of-7 harness)
  - [`bench.zig`](bench.zig) — Zig equivalent (`-OReleaseSafe` overflow+bounds safe & `-OReleaseFast`)
  - [`harness.c`](harness.c) — Shared C timing harness printing identical checksums for verification across all 5 kernels (`1800000000`, `150000095`, `100000000`, `115631686`, `950000000`)
  - [`run.sh`](run.sh) — End-to-end runner for compile speed, full Stdlib suite (`95` `.sal` files) check, output sizes, and best-of-7 runtime
- **5-language 1,000,000-line compile benchmark (`python3 benchmarks/scale_1m.py`):**
  - [`scale_1m.py`](scale_1m.py) (+ [`scale_gen_a.py`](scale_gen_a.py), [`scale_gen_b.py`](scale_gen_b.py)) — Generates the exact same 285-module, 45,600-function codebase (structs, 3-variant tagged unions/enums, exhaustive `match`/`switch`, loops, cross-module error propagation, and precondition checks) for **SAL, Rust, C, Go, and Zig**, wipes all build caches before every run, verifies defined symbol counts via `nm` (preventing lazy skipping or dead-code stripping), and reports Wall Time, Lines/sec, Peak RAM (RSS), and CPU-seconds via GNU `/usr/bin/time -v` (Linux). Supports `--langs`, `--modules`, `--fns`, and the `SAL_BIN` environment variable.

## Quick Start

```bash
# 1. Runtime + single-file + full Stdlib suite (95 .sal files) (SAL vs C vs Rust)
bash benchmarks/run.sh

# 2. Go runtime kernels (exact same 5 kernels & checksums)
go run benchmarks/bench.go

# 3. 1,000,000-line 5-language compile benchmark (Linux GNU /usr/bin/time -v; supports --langs, --modules, --fns, SAL_BIN)
python3 benchmarks/scale_1m.py --sal target/release/sal
```
