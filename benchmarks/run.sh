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

echo "=== Compile speed & throughput (median of 7 / 5 runs) ==="
python3 - "$SAL" "$DIR" "$ROOT" "$OUT" << 'PY'
import pathlib, statistics, subprocess, sys, time
sal, src, root, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]

def bench(label, cmd, n=7):
    times = []
    for _ in range(n):
        t0 = time.perf_counter()
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        times.append((time.perf_counter() - t0) * 1000)
    med = statistics.median(times)
    print(f"{label:46s} {med:7.2f} ms  (min {min(times):.2f} ms)")
    return med

bench_lines = len(pathlib.Path(f"{src}/bench.sal").read_text().splitlines())
bench(f"sal check ({bench_lines}L bench.sal)", [sal, "check", f"{src}/bench.sal"])
bench(f"sal build --target wasm ({bench_lines}L)", [sal, "build", "--target", "wasm", f"{src}/bench.sal", "-o", f"{out}/bench.wasm"])
bench(f"sal build Cranelift AOT ({bench_lines}L)", [sal, "build", f"{src}/bench.sal", "-o", f"{out}/bench_cl.o"])
bench(f"sal build --release LLVM -O3 ({bench_lines}L)", [sal, "build", "--release", f"{src}/bench.sal", "-o", f"{out}/bench_sal.o"])
bench(f"clang -O3 -c (C equivalent)", ["clang", "-O3", "-c", f"{src}/bench.c", "-o", f"{out}/bench_c.o"])
bench(f"rustc -O staticlib (Rust equivalent)", ["rustc", "-O", "--crate-type=staticlib", f"{src}/bench.rs", "-o", f"{out}/libbench_rs.a"])

# Scale test: 9,006-line SAL file (500 functions with units + contracts)
chunks = ["unit Cents: Int\n\nrecord Account\n  balance: Cents\n  count: Int\nend\n"]
for idx in range(500):
    chunks.append(f"""
function transfer_{idx}(edit acc: Account, amount: Cents, limit: Cents) returns Cents
  requires amount >= 0 Cents and amount <= 1000000 Cents
  requires limit >= 0 Cents and limit <= 1000000 Cents
  requires acc.balance >= 0 Cents and acc.balance <= 1000000000 Cents
  requires acc.count >= 0 and acc.count <= 100000000
  ensures acc.balance >= old(acc.balance)
do
  let capped = if amount > limit
    limit
  else
    amount
  end
  acc.balance = acc.balance + capped
  acc.count = acc.count + 1
  return acc.balance
end
""")
big = pathlib.Path(f"{out}/scale_9k.sal")
big.write_text("\n".join(chunks))
big_lines = len(big.read_text().splitlines())
t_chk = bench(f"sal check ({big_lines}L / 500 fns + contracts)", [sal, "check", str(big)], n=5)
t_wasm = bench(f"sal build --target wasm ({big_lines}L / 500 fns)", [sal, "build", "--target", "wasm", str(big), "-o", f"{out}/scale_9k.wasm"], n=3)
print(f"  -> check throughput: {big_lines / (t_chk / 1000):,.0f} lines/sec | WASM build: {big_lines / (t_wasm / 1000):,.0f} lines/sec")

stdlib_dir = pathlib.Path(f"{root}/stdlib")
if stdlib_dir.is_dir():
    stdlib_files = list(stdlib_dir.rglob("*.sal"))
    stdlib_lines = sum(len(p.read_text().splitlines()) for p in stdlib_files)
    bench(f"sal check full Stdlib ({len(stdlib_files)} files, {stdlib_lines}L)", [sal, "check", f"--stdlib={stdlib_dir}", f"{root}/examples/pqc_vault.sal"], n=5)
PY

echo ""
echo "=== Output sizes (59-line bench.sal vs bench.c) ==="
ls -lh "$OUT/bench.wasm" "$OUT/bench_sal.o" "$OUT/bench_cl.o" "$OUT/bench_c.o"

echo ""
clang -O3 "$DIR/harness.c" "$OUT/bench_sal.o" "$OUT/bench_c.o" "$OUT/libbench_rs.a" -o "$OUT/harness" -lpthread -ldl
"$OUT/harness"
