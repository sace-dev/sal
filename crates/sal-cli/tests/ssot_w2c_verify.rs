//! SSOT wave 2C: native post-ownership MIR is verified again (`verify_mir_native`), a record
//! destructuring move (`let B(o) = take b`) moves its `Own` boxes instead of deep-cloning them
//! (no `sal_rt_own_clone` in an `effects none` function), and a user function named
//! `__sal_rt_*` is refused as a native export by both object backends.

use sal_codegen::lower_module_to_mir;
use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_mir::mir::own_pass::{RELEASE_SYMBOL, apply_direct_ownership, insert_scope_releases};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt, verify_mir, verify_mir_native};
use sal_mir::rt_manifest::{RtGroup, rt_symbol};
use std::path::PathBuf;
use std::process::{Command, Output};

fn checked(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{src}"));
    module
}

/// The MIR `jit::driver::native_mir` builds: lowered, then direct ownership and scope releases.
fn native(module: &Module) -> MirModule {
    let mut mir = lower_module_to_mir(module, None).unwrap_or_else(|e| panic!("lower: {e}"));
    apply_direct_ownership(&mut mir).unwrap_or_else(|e| panic!("ownership: {e}"));
    insert_scope_releases(&mut mir);
    mir
}

/// Every expression of `stmts` (statement operands and their sub-expressions, nested blocks).
fn exprs<'m>(stmts: &'m [MirStmt], out: &mut Vec<&'m MirExpr>) {
    fn expr<'m>(e: &'m MirExpr, out: &mut Vec<&'m MirExpr>) {
        out.push(e);
        match &e.kind {
            MirExprKind::Field { base: x, .. } | MirExprKind::Cast(x) | MirExprKind::Unary { operand: x, .. }
            | MirExprKind::OwnNew(x) | MirExprKind::DeepClone(x) | MirExprKind::Unbox { boxed: x, .. } => expr(x, out),
            MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. }
            | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } => [a, b].into_iter().for_each(|x| expr(x, out)),
            MirExprKind::BitCount(_, x) => expr(x, out),
            MirExprKind::Call { args, .. } => args.iter().for_each(|a| if let MirArg::Value(x) = a { expr(x, out) }),
            MirExprKind::Runtime { args, .. } | MirExprKind::View { args, .. } | MirExprKind::ArrayLit(args) => args.iter().for_each(|x| expr(x, out)),
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, x)| expr(x, out)),
            _ => {}
        }
    }
    for stmt in stmts {
        match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) | MirStmt::TrapIf { cond: e, .. } => expr(e, out),
            MirStmt::If { cond, then_body, else_body } => {
                expr(cond, out);
                exprs(then_body, out);
                exprs(else_body, out);
            }
            MirStmt::While { cond, body } => {
                expr(cond, out);
                exprs(body, out);
            }
            MirStmt::ForRange { body, .. } => exprs(body, out),
            MirStmt::Match { scrutinee, arms } => {
                expr(scrutinee, out);
                arms.iter().for_each(|a| exprs(&a.body, out));
            }
            _ => {}
        }
    }
}

/// Runtime symbols called anywhere in `mir`.
fn runtime_symbols(mir: &MirModule) -> Vec<String> {
    let mut all = Vec::new();
    mir.functions.iter().for_each(|f| exprs(&f.body, &mut all));
    all.iter().filter_map(|e| match &e.kind { MirExprKind::Runtime { symbol, .. } => Some(symbol.clone()), _ => None }).collect()
}

/// Number of `DeepClone`s in function `name` of `mir`.
fn deep_clones(mir: &MirModule, name: &str) -> usize {
    let f = mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no `{name}`"));
    let mut all = Vec::new();
    exprs(&f.body, &mut all);
    all.iter().filter(|e| matches!(e.kind, MirExprKind::DeepClone(_))).count()
}

fn sal(dir: &std::path::Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).output().unwrap_or_else(|e| panic!("run sal: {e}"))
}

/// A fresh scratch directory holding `file` with `src`.
fn scratch(tag: &str, file: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_ssot_w2c_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("mkdir: {e}"));
    std::fs::write(dir.join(file), src).unwrap_or_else(|e| panic!("write: {e}"));
    dir
}

const CONTAINERS: &str = "\
function grow(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, n)
  listPush(xs, n + 1)
  let s = stringConcat(\"a\", \"b\")
  return listLength(xs) + stringLength(s)
end
function mkKey(x: Int) returns Secret<Array<UInt8, 32>> effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, x)
  return secret([x as UInt8; 32])
end
";

#[test]
fn native_post_ownership_mir_passes_verify_mir_native() {
    let mir = native(&checked(CONTAINERS));
    let symbols = runtime_symbols(&mir);
    assert!(symbols.iter().any(|s| s == RELEASE_SYMBOL), "scope releases inserted: {symbols:?}");
    assert!(symbols.iter().any(|s| rt_symbol(s).is_some_and(|r| r.group == RtGroup::DirectOwn)), "a direct-ownership twin: {symbols:?}");
    verify_mir_native(&mir).unwrap_or_else(|e| panic!("verify_mir_native: {e}"));
    // The base stage only knows `BUILTIN_SPECS` symbols: native MIR needs its own stage.
    let base = verify_mir(&mir).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(base.contains("unknown runtime builtin"), "{base}");
    // An unknown runtime symbol is still refused natively.
    let mut bogus = mir.clone();
    let mut renamed = false;
    for f in &mut bogus.functions {
        for stmt in &mut f.body {
            if let MirStmt::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) = stmt
                && symbol == RELEASE_SYMBOL
            {
                *symbol = "sal_rt_handle_release_bogus".to_string();
                renamed = true;
            }
        }
    }
    assert!(renamed, "a top-level release to rename");
    let err = verify_mir_native(&bogus).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(err.contains("sal_rt_handle_release_bogus"), "{err}");
}

#[test]
fn a_parked_secret_return_is_a_registered_secret_local() {
    let mir = native(&checked(CONTAINERS));
    let f = mir.functions.iter().find(|f| f.name == "mkKey").unwrap_or_else(|| panic!("no `mkKey`"));
    let rv = f.body.iter().find_map(|s| match s {
        MirStmt::Let { name, .. } if name.starts_with("$rv") => Some(name.clone()),
        _ => None,
    });
    let rv = rv.unwrap_or_else(|| panic!("the secret result is parked ahead of its releases: {:#?}", f.body));
    assert!(mir.scrubs.place_qual("mkKey", &rv, &[]).has_secret(), "`{rv}` takes the result's `Secret` qualifiers");
    assert!(matches!(f.body.last(), Some(MirStmt::Return(Some(MirExpr { kind: MirExprKind::Local(n), .. }))) if *n == rv));
    verify_mir_native(&mir).unwrap_or_else(|e| panic!("verify_mir_native: {e}"));
}

const DESTRUCTURE: &str = "\
must record B
  o: Own<Int>
end
record Inner
  o: Own<Int>
  w: Int
end
record Outer
  inner: Inner
  n: Int
end
function takeOut(take b: B) returns Own<Int>
  let B(o) = take b
  return o
end
function get(take b: B) returns Int
  let B(o) = take b
  return unbox(o)
end
function nested(take x: Outer) returns Int
  let Outer(inner: Inner(o, w: _), n) = take x
  return unbox(o) + n
end
function ignored(take x: Inner) returns Int
  let Inner(o: _, w) = take x
  return w
end
function run() returns Int effects [alloc]
  let b = B(o: own(40))
  let x = Outer(inner: Inner(o: own(1), w: 5), n: 1)
  let y = Inner(o: own(9), w: 0)
  return get(take b) + nested(take x) + ignored(take y)
end
";

#[test]
fn a_destructuring_take_moves_own_boxes_in_a_pure_function() {
    let module = checked(DESTRUCTURE);
    let mir = lower_module_to_mir(&module, None).unwrap_or_else(|e| panic!("lower: {e}"));
    for name in ["takeOut", "get", "nested", "ignored"] {
        let f = mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no `{name}`"));
        assert!(f.pure, "`{name}` is `effects none`");
        assert_eq!(deep_clones(&mir, name), 0, "`{name}` moves, never clones:\n{:#?}", f.body);
    }
    verify_mir_native(&native(&module)).unwrap_or_else(|e| panic!("verify_mir_native: {e}"));
    let dir = scratch("destructure", "d.sal", DESTRUCTURE);
    let out = sal(&dir, &["emit", "llvm", "d.sal"]);
    let ir = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && ir.contains("define"), "sal emit llvm: {}", String::from_utf8_lossy(&out.stderr));
    assert!(!ir.contains("sal_rt_own_clone"), "no deep clone in the emitted IR:\n{ir}");
    let run = sal(&dir, &["run", "d.sal", "run"]);
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(run.status.success() && stdout.contains("run([]) = 42"), "sal run: {stdout}\n{}", String::from_utf8_lossy(&run.stderr));
    let _ = std::fs::remove_dir_all(&dir);
}

const EVIL: &str = "function __sal_rt_evil(x: Int) returns Int\n  return x + 1\nend\n";

#[test]
fn a_user_sal_rt_function_is_never_exported_by_either_object_backend() {
    let module = checked(EVIL);
    let aot = sal_codegen::aot::compile_module_object_for_entries(&module, None).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(aot.contains("reserved C symbol `__sal_rt_evil`"), "Cranelift AOT: {aot}");
    let opts = sal_codegen::LlvmBuildOptions::default();
    let llvm = sal_codegen::llvm::emit_module_llvm_ir_with(&module, &opts).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(llvm.contains("reserved C symbol `__sal_rt_evil`"), "LLVM: {llvm}");
    let dir = scratch("evil", "evil.sal", EVIL);
    for release in [false, true] {
        let mut args = vec!["build", "--target", "native"];
        if release {
            args.push("--release");
        }
        args.extend(["evil.sal", "-o", "evil.o"]);
        let out = sal(&dir, &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains("__sal_rt_evil") && stderr.contains("reserved"), "release={release}: {stderr}");
        assert!(!dir.join("evil.o").exists(), "release={release}: no object written");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
