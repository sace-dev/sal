"""Go and Zig 1M-line repository generators for benchmarks/scale_1m.py."""

import os
import shutil


def gen_go_repo(dirname, mods, fns, chain):
    os.makedirs(dirname)
    open(os.path.join(dirname, "go.mod"), "w").write("module bench1m\n\ngo 1.24\n")
    lines = 0
    for m in range(mods):
        pd = os.path.join(dirname, f"r{m}")
        os.makedirs(pd)
        dep = (m - 1) if chain else (m % 16 if m >= 16 else -1)
        buf = [f"package r{m}\n\nimport \"errors\"\n"] + ([f"import prev \"bench1m/r{dep}\"\n"] if dep >= 0 else [])
        buf.append(f"\nvar errNeg{m} = errors.New(\"neg\")\ntype State{m} struct {{ acc int64; tag int64 }}\ntype Status{m} struct {{ kind int; val int64 }}\n\n")
        for k in range(fns):
            base = f"b, err := prev.Eval_{dep}_{k}(x, mode)\n\tif err != nil {{ return 0, err }}" if (dep >= 0 and k % 5 == 0) else f"b := x*{(k%5)+2} + {m+k}"
            buf.append(
                f"func Eval_{m}_{k}(x int64, mode int64) (int64, error) {{\n\tif x < 0 {{ return 0, errNeg{m} }}\n\t{base}\n"
                f"\tst := State{m}{{acc: b, tag: mode}}\n\tvar status Status{m}\n"
                f"\tif st.tag == 0 {{ status = Status{m}{{kind: 0, val: st.acc}} }} else {{ status = Status{m}{{kind: 1, val: x + {k}}} }}\n"
                f"\tvar total int64; switch status.kind {{ case 0: total = status.val; case 1: total = status.val + 1; default: total = 0 }}\n"
                f"\tfor i := int64(0); i < 3; i++ {{ total += i }}\n\treturn total, nil\n}}\n\n"
            )
        txt = "".join(buf)
        lines += txt.count("\n")
        open(os.path.join(pd, f"r{m}.go"), "w").write(txt)
    return lines


def bench_go(tmp, mods, fns, measure):
    go_bin = shutil.which("go")
    if not go_bin:
        print("\n=== Go: skipped (go not found) ===")
        return
    d_chain, d_wide = os.path.join(tmp, "go_chain"), os.path.join(tmp, "go_wide")
    l_chain, l_wide = gen_go_repo(d_chain, mods, fns, True), gen_go_repo(d_wide, mods, fns, False)
    print(f"\n=== Go ({l_chain:,} lines, {mods} pkgs, {mods*fns:,} fns, cold GOCACHE) ===")
    gc1, gc2 = os.path.join(tmp, "gc1"), os.path.join(tmp, "gc2")
    os.makedirs(gc1)
    os.makedirs(gc2)
    measure("Go (same 285-pkg chain)", [go_bin, "build", "./..."], l_chain, env={"GOCACHE": gc1}, cwd=d_chain)
    measure("Go (flattened wide DAG)", [go_bin, "build", "./..."], l_wide, env={"GOCACHE": gc2}, cwd=d_wide)


def bench_zig(tmp, mods, fns, measure):
    zig_bin = shutil.which("zig")
    if not zig_bin:
        print("\n=== Zig: skipped (zig not found) ===")
        return
    d = os.path.join(tmp, "zig_1m")
    os.makedirs(d)
    lines, root_buf = 0, ["const Fn = *const fn (i64, i64) anyerror!i64;\n"]
    for m in range(mods):
        root_buf.append(f"const r{m} = @import(\"r{m}.zig\");\n")
        buf = ["const EvalError = error{Neg};\n"] + ([f"const prev = @import(\"r{m-1}.zig\");\n"] if m > 0 else [])
        buf.append(f"const State{m} = struct {{ acc: i64, tag: i64 }};\nconst Status{m} = union(enum) {{ active: i64, pending: i64, halted }};\n\n")
        for k in range(fns):
            base = f"try prev.eval_{m-1}_{k}(x, mode)" if (m > 0 and k % 5 == 0) else f"(x *% {(k%5)+2} +% {m + k})"
            buf.append(
                f"pub noinline fn eval_{m}_{k}(x: i64, mode: i64) EvalError!i64 {{\n    if (x < 0) return error.Neg;\n"
                f"    const st = State{m}{{ .acc = {base}, .tag = mode }};\n"
                f"    const status: Status{m} = if (st.tag == 0) .{{ .active = st.acc }} else .{{ .pending = x +% {k} }};\n"
                f"    var total: i64 = switch (status) {{ .active => |v| v, .pending => |v| v +% 1, .halted => 0 }};\n"
                f"    var i: i64 = 0; while (i < 3) : (i += 1) {{ total +%= i; }}\n    return total;\n}}\n\n"
            )
        txt = "".join(buf)
        lines += txt.count("\n")
        open(os.path.join(d, f"r{m}.zig"), "w").write(txt)
    root_buf.append(f"const table = [{mods}][{fns}]Fn{{\n")
    for m in range(mods):
        root_buf.append("    .{ " + ", ".join(f"&r{m}.eval_{m}_{k}" for k in range(fns)) + " },\n")
    root_buf.append("};\nexport fn dispatch(m: usize, k: usize, x: i64, mode: i64) i64 { return table[m][k](x, mode) catch -1; }\n")
    rtxt = "".join(root_buf)
    lines += rtxt.count("\n")
    open(os.path.join(d, "root.zig"), "w").write(rtxt)
    print(f"\n=== Zig ({lines:,} lines, {mods} modules, {mods*fns:,} fns, cold cache) ===")
    for i, (tag, extra) in enumerate([
        ("Zig check (-ODebug -fno-emit-bin)", ["-ODebug", "-fno-emit-bin"]),
        ("Zig WASM (-ODebug -fno-llvm)", ["-target", "wasm32-freestanding", "-ODebug", "-fno-llvm", f"-femit-bin={tmp}/zig.wasm"]),
        ("Zig x86-64 (-ODebug self-hosted)", ["-ODebug", f"-femit-bin={tmp}/zig_dev.o"]),
        ("Zig release (-OReleaseSafe LLVM)", ["-OReleaseSafe", f"-femit-bin={tmp}/zig_rel.o"]),
    ]):
        zc = os.path.join(tmp, f"zc_{i}")
        os.makedirs(zc)
        measure(tag, [zig_bin, "build-obj", f"{d}/root.zig", *extra], lines, env={"ZIG_GLOBAL_CACHE_DIR": zc, "ZIG_LOCAL_CACHE_DIR": zc}, timeout=45)
