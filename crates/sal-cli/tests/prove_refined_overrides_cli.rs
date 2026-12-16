//! End-to-end `sal prove` CLI tests for refined bounded integers (`Item::TypeAlias`)
//! and multi-body `target(...)` overrides (`FnDecl::target_overrides`) via `sal prove`.

use sal_prove::smt::pool::{SolverKind, detect_solver};
use std::path::PathBuf;
use std::process::Command;

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_prove_p2_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

#[test]
fn sal_prove_proves_refined_ints_and_valid_target_overrides() {
    let src = "\
type UInt24 = UInt32 where self <= 16777215
type Port = UInt16 where self >= 1 and self <= 65535

function addU24(a: UInt24, b: UInt24) returns UInt32
  ensures result <= 33554430
  return a + b
end

function nextPort(p: Port) returns Port
  requires p < 65535
default
  return p + 1
target(c)
  return 1 + p
target(rust)
  let step: UInt16 = 1
  return p + step
end
";
    let dir = scratch("valid");
    let file = dir.join("valid.sal");
    std::fs::write(&file, src).expect("write valid.sal");

    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["prove", "--no-cache", "--json"])
        .arg(&file)
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .output()
        .expect("run sal prove");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "valid refined + target overrides should succeed!\nstdout:\n{stdout}\nstderr:\n{stderr}");
    assert!(stdout.contains("\"owner\":\"addU24\""), "missing addU24 obligations:\n{stdout}");
    assert!(stdout.contains("\"owner\":\"nextPort\""), "missing default nextPort obligations:\n{stdout}");
    assert!(stdout.contains("\"owner\":\"nextPort#target_c\""), "missing target(c) obligations:\n{stdout}");
    assert!(stdout.contains("\"owner\":\"nextPort#target_rust\""), "missing target(rust) obligations:\n{stdout}");
    assert!(stdout.contains("\"refuted\":0"), "expected zero refuted obligations:\n{stdout}");
    if detect_solver(SolverKind::Z3).is_some() {
        assert!(stdout.contains("\"unknown\":0"), "expected Z3 to prove all obligations:\n{stdout}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sal_prove_rejects_buggy_target_override_violating_refined_contract() {
    if detect_solver(SolverKind::Z3).is_none() {
        return;
    }
    let src = "\
type Port = UInt16 where self >= 1 and self <= 65535

function nextPort(p: Port) returns Port
  requires p < 65535
default
  return p + 1
target(c)
  return 1 + p
target(wgsl)
  return p - 1
end
";
    let dir = scratch("buggy");
    let file = dir.join("buggy.sal");
    std::fs::write(&file, src).expect("write buggy.sal");

    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["prove", "--no-cache", "--json"])
        .arg(&file)
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .output()
        .expect("run sal prove");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "buggy target(wgsl) override MUST cause sal prove to fail!\nstdout:\n{stdout}\nstderr:\n{stderr}");
    assert!(
        stdout.lines().any(|l| l.contains("\"owner\":\"nextPort#target_wgsl\"") && l.contains("\"status\":\"refuted\"")),
        "expected nextPort#target_wgsl to be refuted:\n{stdout}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn h4_emit_c_resolves_target_before_shaking_and_keeps_override_ufcs() {
    let src = "\
function defaultOnlyHelper(x: UInt32) returns UInt32
  return x + 99
end

function cHelper(x: UInt32) returns UInt32
  return x + 7
end

function entryFn(x: UInt32) returns UInt32
default
  return defaultOnlyHelper(x)
target(c)
  return x.cHelper()
end
";
    // H4a: retain_reachable_items keeps UFCS callees inside `target_overrides` even before resolution.
    let module = sal_core::parse_module(src).expect("parse");
    sal_core::check_module(&module).expect("check");
    let shaken = sal_codegen::mir::retain_reachable_items(&module, &["entryFn"]).expect("retain");
    assert!(
        shaken.items.iter().any(|i| i.name() == "cHelper"),
        "H4: retain_reachable_items must walk UFCS calls inside target_overrides"
    );

    // H4b: `sal emit c --entry entryFn` resolves target(c) BEFORE shaking, dropping dead defaultOnlyHelper.
    let dir = scratch("h4_emit_c");
    let file = dir.join("h4.sal");
    std::fs::write(&file, src).expect("write h4.sal");
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["emit", "c", "--entry", "entryFn"])
        .arg(&file)
        .output()
        .expect("run sal emit c");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "sal emit c failed:
stdout:
{stdout}
stderr:
{stderr}");
    assert!(stdout.contains("cHelper"), "expected cHelper in emitted C:
{stdout}");
    assert!(
        !stdout.contains("defaultOnlyHelper"),
        "H4: dead default-only helper must be tree-shaken out for target(c):
{stdout}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn m1_cli_emit_llvm_proofs_elides_target_native_override_contracts() {
    if detect_solver(SolverKind::Z3).is_none() {
        return;
    }
    let src = "\
function bumpNative(x: Int) returns Int
  effects none
  requires x >= 0 and x <= 100
  ensures result >= x
default
  return x + 1
target(native)
  return x + 2
end
";
    let dir = scratch("m1_llvm");
    let file = dir.join("m1.sal");
    let facts_file = dir.join("m1.facts");
    let key_file = dir.join("cache.key");
    std::fs::write(&file, src).expect("write m1.sal");

    let prove = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["prove", "--no-cache", "--emit-facts"])
        .arg(&facts_file)
        .arg(&file)
        .env("SAL_CACHE_KEY_FILE", &key_file)
        .output()
        .expect("run sal prove");
    assert!(
        prove.status.success(),
        "sal prove failed:
stdout:
{}
stderr:
{}",
        String::from_utf8_lossy(&prove.stdout),
        String::from_utf8_lossy(&prove.stderr)
    );

    let emit = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["emit", "llvm", "--elide=smt", "--proofs"])
        .arg(&facts_file)
        .arg(&file)
        .env("SAL_CACHE_KEY_FILE", &key_file)
        .output()
        .expect("run sal emit llvm");
    let stderr = String::from_utf8_lossy(&emit.stderr);
    assert!(emit.status.success(), "sal emit llvm failed:
stderr:
{stderr}");
    assert!(
        stderr.contains("bumpNative ensures 0"),
        "M1: expected `bumpNative ensures 0` elided in `sal emit llvm --proofs`:
stderr:
{stderr}"
    );
    assert!(
        !stderr.contains("FIR hash mismatch"),
        "M1: unexpected FIR hash mismatch:
stderr:
{stderr}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}
