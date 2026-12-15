//! SAL 1.1.4 red-team P0-2: a direct-ownership entry point (`*_unique` / `*_drop_direct`) that
//! meets `rc != 1` sets the sticky runtime trap and returns `0`. Cranelift AOT and LLVM must check
//! that flag right after the call and abort, instead of silently returning a wrong value (`11`
//! instead of `21` here) and poisoning the next unrelated checked call. The analysis never emits
//! such a call (`own_pass` tests), so the MIR is forced the way an unsound pass would emit it.

mod common;

use common::{TempDir, check_sal};
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirStmt, lower_module_to_mir};
use sal_native::LlvmOptLevel;
use sal_native::aot::{build_runtime_staticlib, compile_mir_object, link_c_harness_with_libs};
use sal_native::llvm::{compile_mir_llvm_object, find_clang};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// `xs` and its clone `ys` share one `rc == 2` buffer when `listPush(xs, 2)` runs.
const SRC: &str = r"
function twice() returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  let ys = listClone(xs)
  listPush(xs, 2)
  let r = listLength(xs) * 10 + listLength(ys)
  listDrop(ys)
  listDrop(xs)
  return r
end
";

const C_MAIN: &str = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t twice(void);\n\
int main(void) {\n  printf(\"%lld\\n\", (long long)twice());\n  return 0;\n}\n";

fn lowered() -> MirModule {
    lower_module_to_mir(&check_sal(SRC), None).expect("lower")
}

/// `SRC` with both top-level `listPush` calls forced onto `sal_rt_list_push_unique`: the first
/// runs at `rc == 1`, the second at `rc == 2` (after `listClone`).
fn forced_unique() -> MirModule {
    let mut mir = lowered();
    let pushes = mir.functions.iter_mut().flat_map(|f| f.body.iter_mut()).filter_map(|stmt| match stmt {
        MirStmt::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) if symbol == "sal_rt_list_push" => Some(symbol),
        _ => None,
    });
    let mut forced = 0;
    for symbol in pushes {
        *symbol = "sal_rt_list_push_unique".to_string();
        forced += 1;
    }
    assert_eq!(forced, 2, "both pushes are top-level statements");
    mir
}

fn run(exe: &Path) -> Output {
    Command::new(exe).output().expect("run native harness")
}

#[test]
fn rc_two_unique_push_aborts_on_cranelift_aot_and_llvm() {
    if find_clang().is_none() {
        eprintln!("skipping native execution: no clang found");
        return;
    }
    let dir = TempDir::new("p114_direct_own_trap");
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
    let link = |label: &str, object: &[u8]| -> PathBuf {
        let (obj, exe) = (dir.path().join(format!("{label}.o")), dir.path().join(label));
        fs::write(&obj, object).expect("write object");
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, C_MAIN, &exe).unwrap_or_else(|e| panic!("link {label}: {e}"));
        exe
    };
    // Control: the copy-on-write MIR splits the shared buffer and prints the right answer.
    let plain = link("plain", &compile_mir_object(&lowered()).expect("AOT object").object_bytes);
    let out = run(&plain);
    assert!(out.status.success(), "control run failed: {:?}", out.status);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "21");

    let mir = forced_unique();
    let mut exes = vec![("Cranelift AOT", link("aot", &compile_mir_object(&mir).expect("AOT object").object_bytes))];
    for (label, opt) in [("LLVM O3", LlvmOptLevel::O3), ("LLVM Oz", LlvmOptLevel::Oz)] {
        let art = compile_mir_llvm_object(&mir, opt).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert!(art.ir.contains("@\"sal_rt_list_push_unique\"("), "{label} IR calls the forced twin");
        exes.push((label, link(label.replace(' ', "_").as_str(), &art.object_bytes)));
    }
    for (label, exe) in exes {
        let out = run(&exe);
        let stdout = String::from_utf8_lossy(&out.stdout);
        eprintln!("{label}: {:?} stdout={stdout:?}", out.status);
        assert!(!out.status.success(), "{label}: an `rc == 2` `_unique` push must abort, got {:?} printing {stdout:?}", out.status);
        assert!(stdout.trim().is_empty(), "{label}: printed a result after the trap: {stdout:?}");
    }
}
