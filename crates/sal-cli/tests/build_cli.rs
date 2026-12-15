use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static CLI_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct CliTempDir(PathBuf);

impl Drop for CliTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn new_cli_temp_dir(tag: &str) -> CliTempDir {
    let n = CLI_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "sal_cli_build_{}_{}_{}",
        tag,
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    CliTempDir(dir)
}

#[test]
fn cli_builds_native_object_and_wasm_bundle() {
    let sal_bin = env!("CARGO_BIN_EXE_sal");
    let bank_sal = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/bank.sal");
    let tmp = new_cli_temp_dir("both");

    let native_out = tmp.0.join("bank.o");
    let native_run = Command::new(sal_bin)
        .args(["build", "--target", "native"])
        .arg(&bank_sal)
        .arg("-o")
        .arg(&native_out)
        .output()
        .expect("run sal build --target native");
    assert!(
        native_run.status.success(),
        "sal build native failed: {}",
        String::from_utf8_lossy(&native_run.stderr)
    );
    let native_bytes = fs::read(&native_out).expect("read bank.o");
    assert!(native_bytes.len() >= 16);
    let native_stdout = String::from_utf8_lossy(&native_run.stdout);
    assert!(native_stdout.contains("transferDemo"));
    assert!(native_stdout.contains("fibonacci"));

    let wasm_out = tmp.0.join("bank.wasm");
    let wasm_run = Command::new(sal_bin)
        .args(["build", "--target", "wasm"])
        .arg(&bank_sal)
        .arg("-o")
        .arg(&wasm_out)
        .output()
        .expect("run sal build --target wasm");
    assert!(
        wasm_run.status.success(),
        "sal build wasm failed: {}",
        String::from_utf8_lossy(&wasm_run.stderr)
    );
    let wasm_bytes = fs::read(&wasm_out).expect("read bank.wasm");
    assert!(wasm_bytes.starts_with(b"\0asm\x01\0\0\0"));
    let mjs_path = PathBuf::from(format!("{}.mjs", wasm_out.display()));
    let mjs_src = fs::read_to_string(&mjs_path).expect("read bank.wasm.mjs");
    assert!(mjs_src.contains("export async function instantiateSal"));
}

#[test]
fn cli_emit_c_header_and_fault_modes_and_hooks() {
    let sal_bin = env!("CARGO_BIN_EXE_sal");
    let bank_sal = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/bank.sal");

    let hdr = Command::new(sal_bin)
        .args(["emit", "c", "--header", "--fault=flag"])
        .arg(&bank_sal)
        .output()
        .expect("run sal emit c --header --fault=flag");
    assert!(hdr.status.success(), "stderr: {}", String::from_utf8_lossy(&hdr.stderr));
    let hdr_out = String::from_utf8_lossy(&hdr.stdout);
    assert!(hdr_out.contains("#pragma once"), "{hdr_out}");
    assert!(hdr_out.contains("extern int sal_fault;"), "{hdr_out}");
    assert!(hdr_out.contains("int64_t applyTransfer("), "{hdr_out}");
    assert!(!hdr_out.contains("sal_add_i64"), "{hdr_out}");

    let flag_c = Command::new(sal_bin)
        .args(["emit", "c", "--fault=flag"])
        .arg(&bank_sal)
        .output()
        .expect("run sal emit c --fault=flag");
    assert!(flag_c.status.success(), "stderr: {}", String::from_utf8_lossy(&flag_c.stderr));
    let flag_out = String::from_utf8_lossy(&flag_c.stdout);
    assert!(flag_out.contains("int sal_fault = 0;"), "{flag_out}");
    assert!(!flag_out.contains("abort()"), "{flag_out}");

    let abort_c = Command::new(sal_bin)
        .args(["emit", "c", "--fault=abort"])
        .arg(&bank_sal)
        .output()
        .expect("run sal emit c --fault=abort");
    assert!(abort_c.status.success(), "stderr: {}", String::from_utf8_lossy(&abort_c.stderr));
    assert!(String::from_utf8_lossy(&abort_c.stdout).contains("abort()"));

    let bad_target = Command::new(sal_bin)
        .args(["emit", "rust", "--header"])
        .arg(&bank_sal)
        .output()
        .expect("run sal emit rust --header");
    assert!(!bad_target.status.success(), "--header must fail on non-c target");

    let tmp = new_cli_temp_dir("hooks");
    let reach_sal = tmp.0.join("reach.sal");
    fs::write(
        &reach_sal,
        "extern function missingHost(x: Int) returns Int effects [ffi]\n\
         function deadHelper(x: Int) returns Int\n  effects [ffi]\ndo\n  return missingHost(x)\nend\n\
         function liveMain(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n",
    )
    .expect("write reach.sal");
    let run_ok = Command::new(sal_bin)
        .args(["run"])
        .arg(&reach_sal)
        .args(["liveMain", "41"])
        .output()
        .expect("run sal run liveMain");
    assert!(
        run_ok.status.success(),
        "sal run should compile reachable entry only: {}",
        String::from_utf8_lossy(&run_ok.stderr)
    );
    assert!(String::from_utf8_lossy(&run_ok.stdout).contains("liveMain([41]) = 42"));

    let alloc_sal = tmp.0.join("alloc.sal");
    fs::write(
        &alloc_sal,
        "function listDemo() returns Int\n  effects [alloc]\ndo\n  let xs = listNew()\n  let ys = listPush(xs, 10)\n  return listLength(xs)\nend\n",
    )
    .expect("write alloc.sal");
    let alloc_obj = tmp.0.join("alloc.o");
    let build_alloc = Command::new(sal_bin)
        .args(["build", "--target", "native"])
        .arg(&alloc_sal)
        .arg("-o")
        .arg(&alloc_obj)
        .output()
        .expect("run sal build alloc");
    assert!(
        build_alloc.status.success(),
        "sal build alloc failed: {}",
        String::from_utf8_lossy(&build_alloc.stderr)
    );
    assert!(
        tmp.0.join("libsal_rt.a").exists(),
        "sal build --target native for [alloc] must emit libsal_rt.a beside .o"
    );
}

fn run_sal(args: &[&str], paths: &[&std::path::Path]) -> std::process::Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
    cmd.args(args);
    for path in paths {
        cmd.arg(path);
    }
    cmd.output().expect("run sal")
}

#[test]
fn cli_release_size_entry_builds_and_emit_llvm() {
    let tmp = new_cli_temp_dir("llvm");
    let reach_sal = tmp.0.join("reach.sal");
    fs::write(
        &reach_sal,
        "extern function missingHost(x: Int) returns Int effects [ffi]\n\
         function deadHelper(x: Int) returns Int effects [ffi] do return missingHost(x) end\n\
         function helper(x: Int) returns Int do return x * 2 end\n\
         function liveMain(x: Int) returns Int do return helper(x) + 1 end\n",
    )
    .expect("write reach.sal");

    let shaken = run_sal(&["emit", "llvm", "--entry", "liveMain"], &[&reach_sal]);
    assert!(shaken.status.success(), "{}", String::from_utf8_lossy(&shaken.stderr));
    let shaken_ir = String::from_utf8_lossy(&shaken.stdout);
    assert!(shaken_ir.contains("define i64 @\"liveMain\"") && shaken_ir.contains("@\"helper\""), "{shaken_ir}");
    assert!(!shaken_ir.contains("deadHelper") && !shaken_ir.contains("missingHost"), "{shaken_ir}");
    let size_ir = run_sal(&["emit", "llvm", "--size"], &[&reach_sal]);
    let size_ir = String::from_utf8_lossy(&size_ir.stdout);
    assert!(size_ir.contains("minsize") && size_ir.contains("@\"deadHelper\""), "{size_ir}");
    assert!(!run_sal(&["emit", "llvm", "--entry", "nope"], &[&reach_sal]).status.success());

    let dev_obj = tmp.0.join("dev.o");
    let dev = run_sal(&["build", "--target", "native", "--entry=liveMain"], &[&reach_sal, std::path::Path::new("-o"), &dev_obj]);
    assert!(dev.status.success(), "Cranelift --entry build: {}", String::from_utf8_lossy(&dev.stderr));
    let dev_out = String::from_utf8_lossy(&dev.stdout);
    assert!(dev_out.contains("AOT compile") && dev_out.contains("liveMain") && !dev_out.contains("deadHelper"), "{dev_out}");
    let wasm_release = run_sal(&["build", "--target", "wasm", "--release"], &[&reach_sal, std::path::Path::new("-o"), &tmp.0.join("x.wasm")]);
    assert!(!wasm_release.status.success(), "--release must be rejected for wasm");

    if sal_codegen::llvm::find_clang().is_none() {
        eprintln!("skipping clang-backed `sal build --release` checks: no clang found");
        return;
    }
    for (flag, opt) in [("--release", "-O3"), ("--size", "-Oz")] {
        let obj = tmp.0.join(format!("rel{opt}.o"));
        let rel = run_sal(&["build", flag, "--entry", "liveMain"], &[&reach_sal, std::path::Path::new("-o"), &obj]);
        assert!(rel.status.success(), "sal build {flag}: {}", String::from_utf8_lossy(&rel.stderr));
        let rel_out = String::from_utf8_lossy(&rel.stdout);
        assert!(rel_out.contains(&format!("LLVM {opt}")), "{rel_out}");
        assert!(rel_out.lines().any(|l| l.trim() == "exports (C-ABI): liveMain"), "only `--entry` roots are exported:\n{rel_out}");
        assert!(fs::read(&obj).expect("read release object").len() >= 16);
    }
    let bank_sal = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/bank.sal");
    let bank = run_sal(&["build", "--release"], &[&bank_sal, std::path::Path::new("-o"), &tmp.0.join("bank.o")]);
    assert!(bank.status.success(), "release bank.sal: {}", String::from_utf8_lossy(&bank.stderr));
    assert!(String::from_utf8_lossy(&bank.stdout).contains("transferDemo"));

    let rt_dir = new_cli_temp_dir("llvm_rt");
    let alloc_sal = rt_dir.0.join("alloc.sal");
    fs::write(
        &alloc_sal,
        "function listDemo() returns Int\n  effects [alloc]\ndo\n  let xs = listNew()\n  let _ = listPush(xs, 10)\n  return listLength(xs)\nend\n",
    )
    .expect("write alloc.sal");
    let alloc = run_sal(&["build", "--size"], &[&alloc_sal, std::path::Path::new("-o"), &rt_dir.0.join("alloc.o")]);
    assert!(alloc.status.success(), "release alloc: {}", String::from_utf8_lossy(&alloc.stderr));
    assert!(rt_dir.0.join("libsal_rt.a").exists(), "release [alloc] object must stage libsal_rt.a");
}

#[test]
fn cli_emit_source_targets_support_entry_tree_shaking() {
    let tmp = new_cli_temp_dir("emit_entry");
    let mixed_sal = tmp.0.join("mixed_tier.sal");
    fs::write(
        &mixed_sal,
        "function core32Step(x: Int32) returns Int32\n  effects none\ndo\n  return x + 1\nend\n\
         function core32Kernel(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n  return core32Step(a) + b\nend\n\
         function core32Alt(x: Int32) returns Int32\n  effects none\ndo\n  return x * 2\nend\n\
         function decimalPrice(x: Decimal) returns Decimal\n  effects none\ndo\n  let tax: Decimal = 0.05\n  return x + tax\nend\n\
         function formatLabel() returns Int\n  effects [alloc]\ndo\n  let joined = stringConcat(\"core\", \"32\")\n  return stringLength(joined)\nend\n",
    )
    .expect("write mixed_tier.sal");

    let wgsl = run_sal(&["emit", "wgsl", "--entry", "core32Kernel"], &[&mixed_sal]);
    assert!(wgsl.status.success(), "wgsl --entry failed: {}", String::from_utf8_lossy(&wgsl.stderr));
    let wgsl_out = String::from_utf8_lossy(&wgsl.stdout);
    assert!(wgsl_out.contains("fn core32Kernel(") && wgsl_out.contains("fn core32Step("), "{wgsl_out}");
    assert!(
        !wgsl_out.contains("decimalPrice") && !wgsl_out.contains("formatLabel") && !wgsl_out.contains("core32Alt"),
        "{wgsl_out}"
    );

    let c_hdr = run_sal(&["emit", "c", "--header", "--fault=flag", "--entry", "core32Kernel"], &[&mixed_sal]);
    assert!(c_hdr.status.success(), "c --header --fault=flag --entry failed: {}", String::from_utf8_lossy(&c_hdr.stderr));
    let c_hdr_out = String::from_utf8_lossy(&c_hdr.stdout);
    assert!(
        c_hdr_out.contains("#pragma once")
            && c_hdr_out.contains("extern int sal_fault;")
            && c_hdr_out.contains("int32_t core32Kernel(")
            && c_hdr_out.contains("int32_t core32Step("),
        "{c_hdr_out}"
    );
    assert!(!c_hdr_out.contains("decimalPrice") && !c_hdr_out.contains("formatLabel"), "{c_hdr_out}");

    let c_flag = run_sal(&["emit", "c", "--fault=flag", "--entry=core32Kernel"], &[&mixed_sal]);
    assert!(c_flag.status.success(), "c --fault=flag --entry= failed: {}", String::from_utf8_lossy(&c_flag.stderr));
    let c_flag_out = String::from_utf8_lossy(&c_flag.stdout);
    assert!(c_flag_out.contains("int sal_fault = 0;") && c_flag_out.contains("core32Kernel"), "{c_flag_out}");
    assert!(!c_flag_out.contains("decimalPrice") && !c_flag_out.contains("formatLabel"), "{c_flag_out}");

    let st = run_sal(&["emit", "st", "--entry", "core32Kernel"], &[&mixed_sal]);
    assert!(st.status.success(), "st --entry failed: {}", String::from_utf8_lossy(&st.stderr));
    let st_out = String::from_utf8_lossy(&st.stdout);
    assert!(st_out.contains("core32Kernel") && st_out.contains("core32Step"), "{st_out}");
    assert!(!st_out.contains("decimalPrice") && !st_out.contains("formatLabel"), "{st_out}");

    for target in ["rust", "swift", "kotlin", "js"] {
        let out = run_sal(
            &["emit", target, "--entry", "core32Kernel", "--entry=core32Alt"],
            &[&mixed_sal],
        );
        assert!(out.status.success(), "{target} --entry failed: {}", String::from_utf8_lossy(&out.stderr));
        let src = String::from_utf8_lossy(&out.stdout);
        assert!(
            src.contains("core32Kernel") && src.contains("core32Step") && src.contains("core32Alt"),
            "{target}:\n{src}"
        );
        assert!(
            !src.contains("decimalPrice") && !src.contains("formatLabel"),
            "{target} leaked unreachable functions:\n{src}"
        );
    }

    let missing = run_sal(&["emit", "c", "--entry", "doesNotExist"], &[&mixed_sal]);
    assert!(!missing.status.success(), "unknown --entry must fail");
    let missing_err = String::from_utf8_lossy(&missing.stderr);
    assert!(missing_err.contains("doesNotExist"), "expected clear error naming missing entry, got: {missing_err}");
}

/// Global symbols defined in `obj` (`nm -g`, Mach-O leading `_` stripped); `None` without `nm`.
fn cli_defined_globals(obj: &std::path::Path) -> Option<Vec<String>> {
    let out = Command::new("nm").arg("-g").arg(obj).output().ok().filter(|o| o.status.success())?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let mut names: Vec<String> = text
        .lines()
        .filter_map(|l| match l.split_whitespace().collect::<Vec<_>>().as_slice() {
            [_, kind, name] if *kind != "U" => Some(name.strip_prefix('_').unwrap_or(name).to_string()),
            _ => None,
        })
        .collect();
    names.sort();
    Some(names)
}

#[test]
fn cli_release_entry_internalizes_non_entry_helpers() {
    if sal_codegen::llvm::find_clang().is_none() {
        eprintln!("skipping `sal build --release --entry` internalization: no clang found");
        return;
    }
    let tmp = new_cli_temp_dir("internal");
    let src = tmp.0.join("helpers.sal");
    fs::write(
        &src,
        "function scale(x: Int) returns Int do return x * 3 end\n\
         function bump(x: Int) returns Int do return x + 1 end\n\
         function liveMain(x: Int) returns Int do return scale(x) + bump(x) + bump(x + 2) end\n\
         function otherRoot(x: Int) returns Int do return bump(x) end\n",
    )
    .expect("write helpers.sal");
    let ir = run_sal(&["emit", "llvm", "--entry", "liveMain"], &[&src]);
    let ir = String::from_utf8_lossy(&ir.stdout);
    assert!(ir.contains("define internal i64 @\"scale\"") && ir.contains("define internal i64 @\"bump\""), "{ir}");
    for (flag, tag) in [("--release", "o3"), ("--size", "oz")] {
        let obj = tmp.0.join(format!("helpers_{tag}.o"));
        let built = run_sal(&["build", flag, "--entry", "liveMain"], &[&src, std::path::Path::new("-o"), &obj]);
        assert!(built.status.success(), "sal build {flag}: {}", String::from_utf8_lossy(&built.stderr));
        let stdout = String::from_utf8_lossy(&built.stdout);
        assert!(stdout.lines().any(|l| l.trim() == "exports (C-ABI): liveMain"), "{stdout}");
        let Some(globals) = cli_defined_globals(&obj) else {
            eprintln!("skipping symbol-table check: no `nm`");
            continue;
        };
        assert_eq!(globals, ["liveMain"], "{flag}: helpers must not be exported");
    }
    let both = tmp.0.join("both.o");
    let built = run_sal(&["build", "--release", "--entry", "liveMain", "--entry=otherRoot"], &[&src, std::path::Path::new("-o"), &both]);
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    assert!(String::from_utf8_lossy(&built.stdout).contains("exports (C-ABI): liveMain, otherRoot"));
    if let Some(globals) = cli_defined_globals(&both) {
        assert_eq!(globals, ["liveMain", "otherRoot"]);
    }
}

#[test]
fn aggregate_slice_header_links_to_release_object() {
    let tmp = new_cli_temp_dir("aggregate_views");
    let src = tmp.0.join("views.sal");
    fs::write(&src, r"
record Row
  flag: Bool
  code: UInt16
  amount: UInt64
  small: Option<UInt8>
end
function pick(xs: Slice<Option<UInt64>>, i: Int) returns UInt64
  return unwrapOr(sliceGet(xs, i), 17)
end
function rowAt(xs: Slice<Row>, i: Int) returns Row
  return sliceGet(xs, i)
end
function readRow(xs: Slice<Row>) returns UInt64
  let row = sliceGet(xs, sliceLength(xs) - 1)
  if row.flag and row.code == 513 and unwrapOr(row.small, 0) == 42
    return row.amount
  end
  return 0
end
").expect("write views");
    let header = run_sal(&["emit", "c", "--header"], &[&src]);
    assert!(header.status.success(), "{}", String::from_utf8_lossy(&header.stderr));
    fs::write(tmp.0.join("views.h"), &header.stdout).expect("header");
    if sal_codegen::llvm::find_clang().is_none() { return; }
    let obj = tmp.0.join("views.o");
    let build = run_sal(&["build", "--release"], &[&src, std::path::Path::new("-o"), &obj]);
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    fs::write(tmp.0.join("caller.c"), r#"
#include "views.h"
#include <stddef.h>
typedef __sal_opt_UInt64 Opt;
typedef sal_slice___sal_opt_UInt64 Options;
typedef sal_slice_Row Rows;
_Static_assert(sizeof(Options) == 24 && offsetof(Options, ptr) == 0 &&
               offsetof(Options, len) == 8 && offsetof(Options, list) == 16, "options");
_Static_assert(sizeof(Rows) == 24 && offsetof(Rows, ptr) == 0 &&
               offsetof(Rows, len) == 8 && offsetof(Rows, list) == 16, "rows");
_Static_assert(sizeof(Opt) == 16 && offsetof(Opt, tag) == 0 && sizeof(((Opt*)0)->tag) == 1 &&
               offsetof(Opt, data.__sal_opt_UInt64__Some.value) == 8, "wide option");
_Static_assert(sizeof(__sal_opt_UInt8) == 2 &&
               offsetof(__sal_opt_UInt8, data.__sal_opt_UInt8__Some.value) == 1, "small option");
_Static_assert(sizeof(Row) == 24 && offsetof(Row, flag) == 0 && offsetof(Row, code) == 2 &&
               offsetof(Row, amount) == 8 && offsetof(Row, small) == 16, "row");
int main(void) {
    Opt os[2] = {0};
    os[1].tag = 1;
    os[1].data.__sal_opt_UInt64__Some.value = UINT64_MAX;
    Options opts = { os, 2, 0 };
    if (pick(&opts, 0) != 17 || pick(&opts, 1) != UINT64_MAX) return 1;
    Row rs[2] = {0}, out = {0};
    rs[1].flag = true;
    rs[1].code = 513;
    rs[1].amount = UINT64_MAX - 1;
    rs[1].small.tag = 1;
    rs[1].small.data.__sal_opt_UInt8__Some.value = 42;
    Rows rows = { rs, 2, 0 };
    rowAt(&rows, 1, &out);
    return readRow(&rows) != rs[1].amount || out.amount != rs[1].amount || out.code != 513;
}
"#).expect("write caller");
    let exe = tmp.0.join("caller");
    let link = Command::new("cc").current_dir(&tmp.0)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "caller.c", "views.o", "-o"])
        .arg(&exe).output().expect("cc");
    assert!(link.status.success(), "{}\n{}", String::from_utf8_lossy(&header.stdout), String::from_utf8_lossy(&link.stderr));
    assert!(Command::new(exe).status().expect("run C caller").success());
}
