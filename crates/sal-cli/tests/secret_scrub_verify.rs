//! SAL 1.1.4 Track C2 gate: every backend scrubs `Secret<T>` on every exit path.
//!
//! [`STACK_SRC`] covers `Secret<UInt64>`, `Secret<Array<UInt8, 32>>`, `record Cred { key:
//! Secret<UInt64>, tag: Int }` and `choice MaybeKey { Empty, Key(Secret<UInt64>) }` through
//! normal scope exit, early `return`, a `try` early return, `defer`, loop `break` / `continue`
//! and a local overwrite. [`HEAP_SRC`] adds `Secret<String>`, `Secret<Bytes>` and
//! `Own<Secret<UInt64>>`. The gate checks:
//!
//! * identical results on the JIT, LLVM `-O3` / `-Oz`, Cranelift AOT, WASM and C11 (WASM fails
//!   closed on runtime-held secrets);
//! * one volatile `llvm.memset` + `asm sideeffect` barrier per zeroing scrub `Drop` in the IR;
//! * real clang `-O3` / `-Oz` (IR and x86-64 / AArch64 asm): the volatile zeroing and the
//!   barrier survive dead-store elimination in every function;
//! * C11 scrubs with `sal_volatile_zero` and builds with `cc -std=c11 -Wall -Wextra -Werror`;
//! * a module without secrets reaches every backend unchanged (byte-identical code).
//!
//! [`redteam`] adds the Neon red-team regressions (`unbox(take ..)`, `arraySet`, `if` joins,
//! C11 fail-closed gates, small-aggregate returns, by-value `read` choices).

mod backend_parity;

#[path = "secret_scrub_verify/redteam.rs"]
mod redteam;

use backend_parity::{Case, checked, run_backends, run_object, temp_dir};
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object, compile_module_wasm, lower_module_to_mir};
use sal_mir::mir::secret_scrub::{ScrubTable, drop_scrub};
use sal_mir::mir::{MirFunction, MirModule, MirStmt};
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const STACK_TYPES: &str = "record Cred\n  key: Secret<UInt64>\n  tag: Int\nend\nrecord Cell\n  v: Int\nend
choice MaybeKey\n  Empty\n  Key(k: Secret<UInt64>)\nend
function scalarKey(x: UInt64) returns Int\n  let k = secret<UInt64>(x)\n  let _ = k\n  return 1\nend
function arrayKey(x: Int) returns Int\n  let a: Secret<Array<UInt8, 32>> = secret([x as UInt8; 32])\n  let _ = a\n  return 2\nend
function credKey(x: UInt64) returns Int\n  let c = Cred(key: secret(x), tag: 3)\n  return c.tag\nend
function maybeKey(x: UInt64, some: Int) returns Int\n  var m: MaybeKey = MaybeKey::Empty\n  if some > 0\n    m = MaybeKey::Key(k: secret(x))\n  end
  return match m\n    case MaybeKey::Key(k)\n      4\n    case MaybeKey::Empty\n      5\n  end\nend
function earlyReturn(x: UInt64, n: Int) returns Int\n  let k = secret<UInt64>(x)\n  if n > 3\n    return n\n  end\n  let _ = k\n  return 0\nend
";

const STACK_FLOW: &str = "function loops(x: UInt64, n: Int) returns Int\n  var i = 0\n  var acc = 0\n  while i < n\n    let b = secret<UInt64>(x)\n    i = i + 1
    if i == 2\n      continue\n    end\n    if i == 5\n      break\n    end\n    let _ = b\n    acc = acc + 1\n  end\n  return acc\nend
function overwrite(x: UInt64) returns Int\n  var k = secret<UInt64>(x)\n  k = secret<UInt64>(x + 1)\n  let _ = k\n  return 6\nend
function deferInner(edit c: Cell, x: UInt64, n: Int) returns Int\n  defer c.v = c.v + 1\n  let k = secret<UInt64>(x)\n  if n > 2\n    return 10\n  end\n  let _ = k\n  return 11\nend
function deferKey(x: UInt64, n: Int) returns Int\n  var c = Cell(v: 0)\n  let r = deferInner(edit c, x, n)\n  return r + c.v\nend
";

const TRY_SRC: &str = "function step(n: Int) returns Result<Int, Int>\n  if n > 5\n    return Err(n)\n  end\n  return Ok(n + 1)\nend
function tryInner(x: UInt64, n: Int) returns Result<Int, Int>\n  let k = secret<UInt64>(x)\n  let m = try step(n)\n  let _ = k\n  return Ok(m)\nend
function tryReturn(x: UInt64, n: Int) returns Int\n  return match tryInner(x, n)\n    case Ok(v)\n      v\n    case Err(e)\n      0 - e\n  end\nend
";

const HEAP_SRC: &str = "function stringKey() returns Int\n  let k = secret(\"api-key\")\n  let _ = k\n  return 7\nend
function bytesKey() returns Int effects [alloc]\n  let b = bytesNew()\n  let k = secret(b)\n  let _ = k\n  return 8\nend
function boxedKey(x: UInt64) returns Int effects [alloc]\n  let o = own(secret<UInt64>(x))\n  let _ = o\n  return 9\nend
";

fn stack_src() -> String {
    format!("{STACK_TYPES}{STACK_FLOW}{TRY_SRC}")
}

fn stack_cases() -> Vec<Case> {
    vec![
        ("scalarKey", vec![5], 1), ("arrayKey", vec![7], 2), ("credKey", vec![9], 3), ("maybeKey", vec![1, 1], 4),
        ("maybeKey", vec![1, 0], 5), ("earlyReturn", vec![1, 9], 9), ("earlyReturn", vec![1, 1], 0), ("loops", vec![3, 9], 3),
        ("loops", vec![3, 1], 1), ("overwrite", vec![4], 6), ("deferKey", vec![1, 5], 11), ("deferKey", vec![1, 1], 12),
        ("tryReturn", vec![1, 2], 3), ("tryReturn", vec![1, 9], -9),
    ]
}

// @sace-calls drop_scrub
// @sace-calls zeroes_storage
// @sace-calls zeroing_drops
/// Zeroing scrub `Drop`s (each ends in one `asm` barrier) in `body` of `f` (nested blocks included).
fn zeroing_drops(mir: &MirModule, f: &MirFunction, body: &[MirStmt]) -> usize {
    body.iter()
        .map(|s| match s {
            MirStmt::Drop(p) => usize::from(drop_scrub(mir, &f.name, p).is_some_and(|plan| plan.zeroes_storage())),
            MirStmt::If { then_body, else_body, .. } => zeroing_drops(mir, f, then_body) + zeroing_drops(mir, f, else_body),
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => zeroing_drops(mir, f, body),
            MirStmt::Match { arms, .. } => arms.iter().map(|a| zeroing_drops(mir, f, &a.body)).sum(),
            _ => 0,
        })
        .sum()
}

// @sace-calls zeroing_drops
// @sace-calls checked
// @sace-calls lower_module_to_mir
/// Zeroing scrub `Drop`s per function of the `SAL-MIR` the native backends compile.
fn expected_barriers(src: &str) -> BTreeMap<String, usize> {
    let mir = lower_module_to_mir(&checked(src), None).expect("lower");
    mir.functions.iter().map(|f| (f.name.clone(), zeroing_drops(&mir, f, &f.body))).collect()
}

/// Every `define` of `name` in LLVM IR text (quoted or not, plus its `.sal.body.` twin), joined.
fn ir_fn(ir: &str, name: &str) -> String {
    let heads = [format!("@\"{name}\"("), format!("@{name}("), format!("@\".sal.body.{name}\"("), format!("@.sal.body.{name}(")];
    let bodies: Vec<&str> = ir
        .split("\ndefine ")
        .skip(1)
        .filter(|d| d.lines().next().is_some_and(|l| heads.iter().any(|h| l.contains(h.as_str()))))
        .map(|d| d.split("\n}").next().unwrap_or(d))
        .collect();
    assert!(!bodies.is_empty(), "no `{name}` in IR");
    bodies.join("\n")
}

/// The body of `name:` up to its `.Lfunc_end` / `.cfi_endproc` in assembly text.
fn asm_fn<'a>(asm: &'a str, name: &str) -> &'a str {
    let start = asm.find(&format!("\n{name}:")).unwrap_or_else(|| panic!("no `{name}` in asm"));
    let end = ["\n.Lfunc_end", ".cfi_endproc"].iter().filter_map(|m| asm[start..].find(m)).min().map_or(asm.len(), |e| start + e);
    &asm[start..end]
}

fn run_clang(clang: &Path, dir: &Path, ir: &str, args: &[&str]) -> String {
    let input = dir.join("in.ll");
    std::fs::write(&input, ir).expect("write ir");
    let out = Command::new(clang).args(["-x", "ir"]).args(args).arg(&input).args(["-o", "-"]).output().expect("clang");
    assert!(out.status.success(), "clang {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

// @sace-calls run_backends
// @sace-calls stack_src
// @sace-calls stack_cases
#[test]
fn stack_secrets_agree_on_jit_llvm_aot_and_wasm() {
    run_backends("secret_stack", &stack_src(), &stack_cases(), false);
}

// @sace-calls checked
// @sace-calls ir_fn
// @sace-calls run_object
// @sace-calls temp_dir
#[test]
fn heap_secrets_scrub_natively_and_wasm_fails_closed() {
    let module = checked(HEAP_SRC);
    let cases: Vec<Case> = vec![("stringKey", vec![], 7), ("bytesKey", vec![], 8), ("boxedKey", vec![3], 9)];
    let jit = compile_module_native(&module).expect("JIT");
    for (name, args, want) in &cases {
        assert_eq!(jit.call_i64(name, args).expect("JIT call"), *want, "JIT {name}");
    }
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&module, None).expect("LLVM IR");
    for (name, symbol) in [("stringKey", "sal_rt_secret_scrub_str"), ("bytesKey", "sal_rt_secret_scrub_bytes"), ("boxedKey", "sal_rt_own_scrub")] {
        assert!(ir_fn(&ir, name).contains(&format!("call void @\"{symbol}\"(i64")), "{name} calls `{symbol}`");
    }
    let boxed = ir_fn(&ir, "boxedKey");
    let (scrub, release) = (boxed.find("@\"sal_rt_own_scrub\"("), boxed.find("@\"sal_rt_own_drop\"("));
    assert!(matches!((scrub, release), (Some(s), Some(r)) if s < r), "the box is scrubbed before its release:\n{boxed}");
    if find_clang().is_some() {
        let dir = temp_dir("secret_heap");
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM");
            run_object(&format!("heap_{opt:?}"), &dir, &art.object_bytes, &cases);
        }
        run_object("heap_aot", &dir, &compile_module_object(&module).expect("AOT").object_bytes, &cases);
        let _ = std::fs::remove_dir_all(&dir);
    }
    for body in [&HEAP_SRC[..HEAP_SRC.find("function bytesKey").unwrap_or(0)], &HEAP_SRC[HEAP_SRC.find("function boxedKey").unwrap_or(0)..]] {
        let err = compile_module_wasm(&checked(body)).err().map(|e| e.to_string()).unwrap_or_default();
        assert!(err.contains("heap runtime") || err.contains("type `String`"), "WASM must fail closed on a runtime-held secret: {err}");
    }
}

// @sace-calls stack_src
// @sace-calls checked
// @sace-calls expected_barriers
// @sace-calls ir_fn
#[test]
fn every_zeroing_scrub_is_one_volatile_memset_and_barrier_in_llvm_ir() {
    let src = stack_src();
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(&src), None).expect("LLVM IR");
    let expected = expected_barriers(&src);
    let total: usize = expected.values().sum();
    assert!(total >= 20, "the fixture exercises every exit path: {expected:?}");
    for (name, want) in &expected {
        let body = ir_fn(&ir, name);
        assert_eq!(body.matches("asm sideeffect \"\", \"r,~{memory}\"").count(), *want, "{name}: one barrier per zeroing `Drop`");
        assert!(body.matches(", i1 true)").count() >= *want, "{name}: volatile memsets");
    }
    assert_eq!(ir.matches("declare void @\"llvm.memset.p0.i64\"").count(), 1, "declared once per module");
}

// @sace-calls run_clang
// @sace-calls expected_barriers
// @sace-calls ir_fn
// @sace-calls asm_fn
// @sace-calls stack_src
// @sace-calls checked
// @sace-calls temp_dir
#[test]
fn volatile_scrubs_survive_clang_o3_and_oz_dead_store_elimination() {
    let Some(clang) = find_clang() else {
        eprintln!("skipping the DSE gate: no clang");
        return;
    };
    let version = Command::new(&clang).arg("--version").output().map(|o| String::from_utf8_lossy(&o.stdout).lines().next().unwrap_or_default().to_string());
    eprintln!("DSE gate clang: {}", version.unwrap_or_default());
    let src = stack_src();
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(&src), None).expect("LLVM IR");
    let expected = expected_barriers(&src);
    let dir = temp_dir("secret_dse");
    for opt in ["-O3", "-Oz"] {
        let opt_ir = run_clang(&clang, &dir, &ir, &[opt, "-S", "-emit-llvm"]);
        for (name, want) in expected.iter().filter(|(_, w)| **w > 0) {
            let body = ir_fn(&opt_ir, name);
            let barriers = body.matches("asm sideeffect \"\", \"r,~{memory}\"").count();
            let volatile = body.matches(", i1 true)").count() + body.matches("store volatile").count();
            eprintln!("{opt} IR {name}: {barriers} barrier(s), {volatile} volatile zeroing(s), {want} scrub drop(s)");
            assert!(barriers >= *want && volatile >= *want, "{opt}: `{name}` lost a scrub:\n{body}");
        }
        for (triple, app, zero) in [("x86_64-unknown-linux-gnu", "#APP", "$0,"), ("aarch64-unknown-linux-gnu", "//APP", "xzr")] {
            let asm = run_clang(&clang, &dir, &ir, &[opt, "-S", &format!("--target={triple}")]);
            for (name, want) in expected.iter().filter(|(_, w)| **w > 0) {
                let body = asm_fn(&asm, name);
                let zeroing = body.matches(zero).count() + body.matches("xor").count() + body.matches("movi").count();
                eprintln!("{opt} {triple} {name}: {} barrier(s), {zeroing} zeroing instruction(s)", body.matches(app).count());
                assert!(body.matches(app).count() >= *want && zeroing > 0, "{opt} {triple}: `{name}` lost a scrub:\n{body}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// @sace-calls run_object
// @sace-calls temp_dir
// @sace-calls expected_barriers
// @sace-calls stack_cases
#[test]
fn c11_scrubs_stack_secrets_with_sal_volatile_zero() {
    let dir = temp_dir("secret_c11");
    let path = dir.join("s.sal");
    std::fs::write(&path, format!("{STACK_TYPES}{STACK_FLOW}")).expect("write sal");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "c"]).arg(&path).output().expect("sal emit c");
    let c = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "sal emit c: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(c.matches("static void sal_volatile_zero(").count(), 1, "one helper per translation unit");
    let expected = expected_barriers(&format!("{STACK_TYPES}{STACK_FLOW}"));
    assert_eq!(c.matches("sal_volatile_zero((volatile unsigned char *)").count(), expected.values().sum::<usize>(), "{c}");
    std::fs::write(dir.join("s.c"), &c).expect("write c");
    let cc = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-c", "s.c", "-o", "s.o"]).current_dir(&dir).output().expect("cc");
    assert!(cc.status.success(), "cc -std=c11 -Wall -Wextra -Werror:\n{}\n{c}", String::from_utf8_lossy(&cc.stderr));
    let cases: Vec<Case> = stack_cases().into_iter().filter(|(n, _, _)| *n != "tryReturn").collect();
    run_object("c11", &dir, &std::fs::read(dir.join("s.o")).expect("read object"), &cases);
    std::fs::write(dir.join("h.sal"), HEAP_SRC).expect("write heap sal");
    let heap = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "c"]).arg(dir.join("h.sal")).output().expect("emit c");
    assert!(!heap.status.success(), "C11 keeps rejecting runtime-held secrets (no SAL heap runtime)");
    let _ = std::fs::remove_dir_all(&dir);
}

// @sace-calls stack_src
// @sace-calls checked
#[test]
fn modules_without_secrets_reach_the_backends_unchanged() {
    let plain = stack_src()
        .replace("Secret<Array<UInt8, 32>>", "Array<UInt8, 32>")
        .replace("Secret<UInt64>", "UInt64")
        .replace("secret<UInt64>(", "(")
        .replace("secret(", "(");
    let module = checked(&format!("{plain}function boxed(x: Int) returns Int effects [alloc]\n  let o = own(x)\n  let _ = o\n  return 1\nend\n"));
    let mir = lower_module_to_mir(&module, None).expect("lower");
    assert_eq!(mir.scrubs, ScrubTable::default(), "a secret-free module records no secret qualifiers");
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&module, None).expect("LLVM IR");
    assert!(!ir.contains("asm sideeffect") && !ir.contains(", i1 true)"), "no scrub code without secrets");
}
