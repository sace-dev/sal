"""SAL, Rust, and C 1M-line repository generators for benchmarks/scale_1m.py."""

import os
import shutil
import subprocess


def bench_sal(tmp, sal_bin, mods, fns, measure):
    d = os.path.join(tmp, "sal_1m")
    os.makedirs(d)
    files, lines = [], 0
    for m in range(mods):
        buf = [f"use r{m-1} as prev\n\n"] if m > 0 else []
        buf.append(f"namespace r{m}\n\nrecord State{m}\n  acc: Int\n  tag: Int\nend\n\nchoice Status{m}\n  Active(val: Int)\n  Pending(val: Int)\n  Halted\nend\n\n")
        for k in range(fns):
            base = f"try prev::eval_{m-1}_{k}(x, mode)" if (m > 0 and k % 5 == 0) else f"(x * {(k%5)+2} + {m + k})"
            buf.append(
                f"function eval_{m}_{k}(x: Int, mode: Int) returns Result<Int, Int>\n  requires x >= 0\ndo\n"
                f"  var st = State{m}(acc: {base}, tag: mode)\n"
                f"  let status = if st.tag == 0\n    Status{m}::Active(val: st.acc)\n  else\n    Status{m}::Pending(val: x + {k})\n  end\n"
                f"  var total = match status\n    case Status{m}::Active(v)\n      v\n    case Status{m}::Pending(v)\n      v + 1\n    case Status{m}::Halted\n      0\n  end\n"
                f"  for i in 0..3\n    total = total + i\n  end\n  return Ok(total)\nend\n\n"
            )
        buf.append("end\n")
        txt = "".join(buf)
        lines += txt.count("\n")
        p = os.path.join(d, f"r{m:03d}.sal")
        open(p, "w").write(txt)
        files.append(p)
    print(f"\n=== SAL ({lines:,} lines, {mods} modules, {mods*fns:,} fns) ===")
    measure("SAL check", [sal_bin, "check", *files], lines)
    measure("SAL build --target wasm", [sal_bin, "build", "--target", "wasm", "-o", f"{tmp}/sal.wasm", *files], lines)
    measure("SAL build (Cranelift dev)", [sal_bin, "build", "-o", f"{tmp}/sal_dev.o", *files], lines)
    measure("SAL build --release (LLVM -O3)", [sal_bin, "build", "--release", "-o", f"{tmp}/sal_rel.o", *files], lines)
    if shutil.which("nm") and os.path.exists(f"{tmp}/sal_dev.o"):
        nm = subprocess.run(["nm", "-g", "--defined-only", f"{tmp}/sal_dev.o"], stdout=subprocess.PIPE, text=True, check=True)
        print(f"  Verified SAL dev .o defined text symbols: {sum(1 for ln in nm.stdout.splitlines() if ' T ' in ln):,}")


def bench_rust(tmp, mods, fns, measure):
    if not shutil.which("rustc"):
        print("\n=== Rust: skipped (rustc not found) ===")
        return
    d = os.path.join(tmp, "rs_1m")
    os.makedirs(d)
    lines, lib_rs = 0, []
    for m in range(mods):
        lib_rs.append(f"pub mod r{m};\n")
        buf = [f"use crate::r{m-1} as prev;\n\n"] if m > 0 else []
        buf.append(f"pub struct State{m} {{ pub acc: i64, pub tag: i64 }}\npub enum Status{m} {{ Active(i64), Pending(i64), Halted }}\n\n")
        for k in range(fns):
            base = f"prev::eval_{m-1}_{k}(x, mode)?" if (m > 0 and k % 5 == 0) else f"(x.wrapping_mul({(k%5)+2}).wrapping_add({m + k}))"
            buf.append(
                f"#[inline(never)]\npub fn eval_{m}_{k}(x: i64, mode: i64) -> Result<i64, i64> {{\n"
                f"    if x < 0 {{ return Err(-1); }}\n    let st = State{m} {{ acc: {base}, tag: mode }};\n"
                f"    let status = if st.tag == 0 {{ Status{m}::Active(st.acc) }} else {{ Status{m}::Pending(x.wrapping_add({k})) }};\n"
                f"    let mut total = match status {{ Status{m}::Active(v) => v, Status{m}::Pending(v) => v.wrapping_add(1), Status{m}::Halted => 0 }};\n"
                f"    for i in 0..3_i64 {{ total = total.wrapping_add(i); }}\n    Ok(total)\n}}\n\n"
            )
        txt = "".join(buf)
        lines += txt.count("\n")
        open(os.path.join(d, f"r{m}.rs"), "w").write(txt)
    open(os.path.join(d, "lib.rs"), "w").write("".join(lib_rs))
    lines += len(lib_rs)
    print(f"\n=== Rust ({lines:,} lines, {mods} modules, {mods*fns:,} fns) ===")
    measure("Rust (rustc --emit=metadata)", ["rustc", "--crate-type=lib", "--emit=metadata", f"{d}/lib.rs", "-o", f"{tmp}/lib.rmeta"], lines)
    measure("Rust (rustc -O release)", ["rustc", "--crate-type=lib", "-O", f"{d}/lib.rs", "-o", f"{tmp}/lib.rlib"], lines)


def bench_c(tmp, mods, fns, measure):
    if not shutil.which("clang"):
        print("\n=== C: skipped (clang not found) ===")
        return
    d = os.path.join(tmp, "c_1m")
    os.makedirs(d)
    lines = 0
    for m in range(mods):
        h_buf = [f"#pragma once\n#include <stdint.h>\ntypedef struct {{ int64_t val; int err; }} Res{m};\n"]
        c_buf = [f"#include \"r{m}.h\"\n"] + ([f"#include \"r{m-1}.h\"\n"] if m > 0 else [])
        c_buf.append(f"typedef struct {{ int64_t acc; int64_t tag; }} State{m};\ntypedef struct {{ int kind; int64_t val; }} Status{m};\n\n")
        for k in range(fns):
            h_buf.append(f"Res{m} eval_{m}_{k}(int64_t x, int64_t mode);\n")
            base = f"Res{m-1} pr = eval_{m-1}_{k}(x, mode); if (pr.err) {{ Res{m} r = {{0, pr.err}}; return r; }} int64_t b = pr.val;" if (m > 0 and k % 5 == 0) else f"int64_t b = x * {(k%5)+2} + {m + k};"
            c_buf.append(
                f"Res{m} eval_{m}_{k}(int64_t x, int64_t mode) {{\n    if (x < 0) {{ Res{m} r = {{0, -1}}; return r; }}\n    {base}\n"
                f"    State{m} st = {{ b, mode }};\n    Status{m} status = (st.tag == 0) ? (Status{m}){{0, st.acc}} : (Status{m}){{1, x + {k}}};\n"
                f"    int64_t total = 0; switch (status.kind) {{ case 0: total = status.val; break; case 1: total = status.val + 1; break; default: total = 0; break; }}\n"
                f"    for (int64_t i = 0; i < 3; i++) {{ total += i; }}\n    Res{m} ok = {{ total, 0 }}; return ok;\n}}\n\n"
            )
        ht, ct = "".join(h_buf), "".join(c_buf)
        lines += ht.count("\n") + ct.count("\n")
        open(os.path.join(d, f"r{m}.h"), "w").write(ht)
        open(os.path.join(d, f"r{m}.c"), "w").write(ct)
    procs = os.cpu_count() or 8
    print(f"\n=== C ({lines:,} lines, {mods} .c+.h, {mods*fns:,} fns) ===")
    measure(f"C ({procs}-core clang -O3)", ["bash", "-c", f"ls {d}/*.c | xargs -P {procs} -I {{}} clang -O3 -c {{}} -o {{}}.o"], lines)
