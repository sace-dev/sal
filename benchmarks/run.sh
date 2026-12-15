#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/.." && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

if [ -n "${SAL_BIN:-}" ]; then
  SAL="$SAL_BIN"
elif [ -x "$ROOT/target/release/sal" ]; then
  SAL="$ROOT/target/release/sal"
else
  echo "Building release sal binary..."
  cargo build --release -q -p sal-cli --manifest-path "$ROOT/Cargo.toml"
  SAL="$ROOT/target/release/sal"
fi

echo "=== Compile times (median of 7) ==="
python3 - "$SAL" "$DIR" "$OUT" << 'PY'
import statistics, subprocess, sys, time
sal, src, out = sys.argv[1], sys.argv[2], sys.argv[3]

def bench(label, cmd, n=7):
    times = []
    for _ in range(n):
        t0 = time.perf_counter()
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        times.append((time.perf_counter() - t0) * 1000)
    print(f"{label:34s} {statistics.median(times):7.2f} ms  (min {min(times):.2f} ms)")

bench("sal check", [sal, "check", f"{src}/bench.sal"])
bench("sal build --target wasm", [sal, "build", "--target", "wasm", f"{src}/bench.sal", "-o", f"{out}/bench.wasm"])
bench("sal build (Cranelift AOT)", [sal, "build", f"{src}/bench.sal", "-o", f"{out}/bench_cl.o"])
bench("sal build --release (LLVM -O3)", [sal, "build", "--release", f"{src}/bench.sal", "-o", f"{out}/bench_sal.o"])
bench("clang -O3 -c (C)", ["clang", "-O3", "-c", f"{src}/bench.c", "-o", f"{out}/bench_c.o"])
bench("rustc -O --crate-type=staticlib", ["rustc", "-O", "--crate-type=staticlib", f"{src}/bench.rs", "-o", f"{out}/libbench_rs.a"])
PY

echo ""
echo "=== Output sizes ==="
ls -lh "$OUT/bench.wasm" "$OUT/bench_sal.o" "$OUT/bench_cl.o" "$OUT/bench_c.o"

echo ""
clang -O3 "$DIR/harness.c" "$OUT/bench_sal.o" "$OUT/bench_c.o" "$OUT/libbench_rs.a" -o "$OUT/harness" -lpthread -ldl
"$OUT/harness"
