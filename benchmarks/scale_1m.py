#!/usr/bin/env python3
"""
Apples-to-apples 1,000,000-line (285 modules, 45,600 functions) compile benchmark
comparing SAL, Go, Zig, Rust, and Clang with cold caches, verified symbols (nm),
and /usr/bin/time -v Wall Time, Peak RAM (RSS), and CPU-seconds.
"""

import argparse
import os
import re
import subprocess
import tempfile
import time

from scale_gen_a import bench_c, bench_rust, bench_sal
from scale_gen_b import bench_go, bench_zig


def measure(label, cmd, lines, env=None, cwd=None, timeout=60):
    e = os.environ.copy()
    if env:
        e.update(env)
    use_time = os.path.exists("/usr/bin/time")
    full_cmd = ["/usr/bin/time", "-v", *cmd] if use_time else list(cmd)
    t0 = time.perf_counter()
    try:
        p = subprocess.run(full_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=e, cwd=cwd, timeout=timeout)
    except subprocess.TimeoutExpired:
        print(f"{label:42s} | TIMEOUT (>{timeout}s)")
        return None
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        print(f"FAIL {label}: rc={p.returncode}\n{p.stderr[:400]}")
        return None
    rss_m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", p.stderr)
    usr_m = re.search(r"User time \(seconds\):\s*([0-9.]+)", p.stderr)
    sys_m = re.search(r"System time \(seconds\):\s*([0-9.]+)", p.stderr)
    rss_mb = int(rss_m.group(1)) / 1024.0 if rss_m else 0.0
    cpu_s = (float(usr_m.group(1)) if usr_m else 0.0) + (float(sys_m.group(1)) if sys_m else 0.0)
    if use_time:
        print(f"{label:42s} | {dt:6.2f} s | {lines/dt:10,.0f} L/s | {rss_mb:6.0f} MB RAM | {cpu_s:5.1f} CPU-s ({cpu_s/dt:4.1f}x)")
    else:
        print(f"{label:42s} | {dt:6.2f} s | {lines/dt:10,.0f} L/s")
    return dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sal", default=os.environ.get("SAL_BIN", "target/release/sal"))
    ap.add_argument("--langs", default="sal,rust,c,go,zig")
    ap.add_argument("--modules", type=int, default=285)
    ap.add_argument("--fns", type=int, default=160)
    args = ap.parse_args()
    langs = [x.strip().lower() for x in args.langs.split(",") if x.strip()]
    with tempfile.TemporaryDirectory(prefix="sal_scale_1m_") as tmp:
        if "sal" in langs:
            bench_sal(tmp, args.sal, args.modules, args.fns, measure)
        if "rust" in langs:
            bench_rust(tmp, args.modules, args.fns, measure)
        if "c" in langs:
            bench_c(tmp, args.modules, args.fns, measure)
        if "go" in langs:
            bench_go(tmp, args.modules, args.fns, measure)
        if "zig" in langs:
            bench_zig(tmp, args.modules, args.fns, measure)


if __name__ == "__main__":
    main()
