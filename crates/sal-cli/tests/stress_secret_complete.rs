//! Stress Wave 3 `Secret<T>` regressions (P0-09, P0-10, P1-17).
//!
//! * [`TEMPS_SRC`] (P0-09): every compiler-synthesized copy of a secret is scrubbed: nested call
//!   results (`consume(seal(mkKey(x)))`), field projections of a fresh value (`seal(k).gen`),
//!   `match` / `try` payload extraction, `return Ok(Vault(key: k))` staging, `defer` return
//!   copies, the `own(secret(..))` staging buffer, `var` reassignment (`$new`) and
//!   `Secret<String>` call arguments. `SAL-MIR` keeps every secret-bearing `$` temporary in a
//!   local dropped (scrubbed) on every exit, and a C dead-stack probe scans the stack the
//!   callee just released for the key bytes after LLVM `-O3` / `-Oz` and Cranelift AOT builds.
//! * [`SLOT_SRC`] (P0-10): `arraySet` of `Slot::Revoked` over `Slot::Active(k)` volatile-zeroes
//!   the old 32-byte key in the array slot (checked in clang `-O3` / `-Oz` IR and in the live
//!   array memory of an `edit` buffer owned by the C harness).
//! * [`ARR_SRC`] (P1-17): `[secret(x); 2]` and `[secret(a), secret(b)]` lower on every backend
//!   and the array is scrubbed as a whole.

mod backend_parity;

use backend_parity::{Case, checked, run_backends, temp_dir};
use sal_codegen::aot::link_c_harness;
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object, lower_module_to_mir};
use sal_mir::mir::secret_scrub::{drop_scrub, scrub_plan};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

const KEY_TYPES: &str = "record Sealed\n  gen: Secret<Array<UInt8, 32>>\n  pad: Int\nend\nrecord Vault\n  key: Secret<Array<UInt8, 32>>\nend
record Cell\n  v: Int\nend\nchoice Slot\n  Revoked\n  Active(k: Secret<Array<UInt8, 32>>)\nend
function mkKey(x: Int) returns Secret<Array<UInt8, 32>>\n  return secret([x as UInt8; 32])\nend
function seal(k: Secret<Array<UInt8, 32>>) returns Sealed\n  return Sealed(gen: k, pad: 1)\nend
function consume(s: Sealed) returns Int\n  return s.pad + 1\nend
";

const TEMPS_SRC: &str = "function nestedCall(x: Int) returns Int\n  return consume(seal(mkKey(x)))\nend
function fieldProj(x: Int) returns Int\n  let g = seal(mkKey(x)).gen\n  let _ = g\n  return 2\nend
function pick(x: Int, s: Int) returns Option<Secret<Array<UInt8, 32>>>\n  if s > 0\n    return Some(mkKey(x))\n  end\n  return None\nend
function matchPayload(x: Int, s: Int) returns Int\n  return match pick(x, s)\n    case Some(k)\n      3\n    case None\n      4\n  end\nend
function tryKey(x: Int, s: Int) returns Result<Secret<Array<UInt8, 32>>, Int>\n  if s > 0\n    return Ok(mkKey(x))\n  end\n  return Err(s)\nend
function tryUse(x: Int, s: Int) returns Result<Int, Int>\n  let v = try tryKey(x, s)\n  let _ = v\n  return Ok(5)\nend
function tryCase(x: Int, s: Int) returns Int\n  return match tryUse(x, s)\n    case Ok(v)\n      v\n    case Err(e)\n      0 - e\n  end\nend
function vaultOf(x: Int) returns Result<Vault, Int>\n  let k = mkKey(x)\n  return Ok(Vault(key: k))\nend
function vaultCase(x: Int) returns Int\n  return match vaultOf(x)\n    case Ok(v)\n      6\n    case Err(e)\n      e\n  end\nend
function deferKey(edit c: Cell, x: Int) returns Secret<Array<UInt8, 32>>\n  defer c.v = c.v + 1\n  let k = mkKey(x)\n  return k\nend
function deferCase(x: Int) returns Int\n  var c = Cell(v: 0)\n  let k = deferKey(edit c, x)\n  let _ = k\n  return 7 + c.v\nend
function reassign(x: Int) returns Int\n  var k = mkKey(x)\n  k = mkKey(x + 1)\n  let _ = k\n  return 10\nend
";

const OWN_SRC: &str = "function ownKey(x: Int) returns Int effects [alloc]\n  let o = own(mkKey(x))\n  let k = unbox(take o)\n  let _ = k\n  return 9\nend
function ownLit(x: Int) returns Int effects [alloc]\n  let o = own(secret([x as UInt8; 32]))\n  let k = unbox(take o)\n  let _ = k\n  return 8\nend
";

const STR_SRC: &str = "function strLen(s: Secret<String>) returns Int\n  return 11\nend\nfunction strArg() returns Int\n  return strLen(secret(\"hunter2-key\"))\nend\n";

const SLOT_SRC: &str = "function install(edit s: Array<Slot, 2>, x: Int) returns Int\n  arraySet(edit s, 0, Slot::Active(k: mkKey(x)))\n  return 12\nend
function revoke(edit s: Array<Slot, 2>) returns Int\n  arraySet(edit s, 0, Slot::Revoked)\n  return 13\nend
function slotCycle(x: Int) returns Int\n  var s: Array<Slot, 2> = [Slot::Revoked, Slot::Revoked]\n  let a = install(edit s, x)\n  let r = revoke(edit s)\n  return a + r\nend
function slotVar(x: Int) returns Int\n  var t = Slot::Active(k: mkKey(x))\n  t = Slot::Revoked\n  return match t\n    case Slot::Revoked\n      14\n    case Slot::Active(k)\n      15\n  end\nend
";

const ARR_SRC: &str = "function arrRepeat(x: Int) returns Int\n  let ks: Array<Secret<UInt64>, 2> = [secret(x as UInt64); 2]\n  let _ = ks\n  return 16\nend
function arrLit(a: Int, b: Int) returns Int\n  let ks: Array<Secret<UInt64>, 2> = [secret(a as UInt64), secret(b as UInt64)]\n  let _ = ks\n  return 17\nend
function arrBare(a: Int) returns Int\n  let ks = [secret(a as UInt64), secret((a + 1) as UInt64)]\n  let _ = ks\n  return 18\nend
function arrKeys(a: Int) returns Int\n  let ks: Array<Secret<Array<UInt8, 32>>, 2> = [mkKey(a), mkKey(a + 1)]\n  let _ = ks\n  return 19\nend
";

/// The key byte every probe passes (`x = 167`, so `mkKey(x)` is 32 x `0xA7`).
const KEY: i64 = 0xA7;

fn src(parts: &[&str]) -> String {
    parts.concat()
}

// @sace-calls walk_stmts
/// Every statement of `body`, nested blocks included, in order.
fn walk_stmts<'m>(body: &'m [MirStmt], out: &mut Vec<&'m MirStmt>) {
    for s in body {
        out.push(s);
        match s {
            MirStmt::If { then_body, else_body, .. } => {
                walk_stmts(then_body, out);
                walk_stmts(else_body, out);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => walk_stmts(body, out),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| walk_stmts(&a.body, out)),
            _ => {}
        }
    }
}

/// `true` if `e` builds a fresh aggregate (a call result, constructor or literal) in place.
fn fresh_aggregate(e: &MirExpr) -> bool {
    e.ty.is_aggregate() && matches!(e.kind, MirExprKind::Call { .. } | MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_))
}

// @sace-calls fresh_aggregate
// @sace-calls scrub_plan
// @sace-calls operand_leaks
/// Fresh secret aggregates read in place (a by-pointer call argument, a field base, a match
/// scrutinee) inside `e`: a backend would stage each in an unscrubbed stack temporary.
fn operand_leaks(mir: &MirModule, f: &MirFunction, e: &MirExpr, out: &mut Vec<String>) {
    let secret = |v: &MirExpr| fresh_aggregate(v) && scrub_plan(mir, &v.ty, &sal_mir::mir::secret_scrub::mir_expr_qual(mir, &f.name, v)).is_some();
    match &e.kind {
        MirExprKind::Call { callee, args } => {
            for a in args {
                if let MirArg::Value(v) = a {
                    if secret(v) {
                        out.push(format!("{}: argument of `{callee}`: {:?}", f.name, v.kind));
                    }
                    operand_leaks(mir, f, v, out);
                }
            }
        }
        MirExprKind::Field { base, field } => {
            if secret(base) {
                out.push(format!("{}: base of `.{field}`", f.name));
            }
            operand_leaks(mir, f, base, out);
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, v)| operand_leaks(mir, f, v, out)),
        MirExprKind::ArrayLit(elems) => elems.iter().for_each(|v| operand_leaks(mir, f, v, out)),
        _ => {}
    }
}

// @sace-calls walk_stmts
// @sace-calls operand_leaks
// @sace-calls fresh_aggregate
// @sace-calls scrub_plan
// @sace-calls drop_scrub
/// Every place a secret copy escapes scrubbing in `SAL-MIR`: a `$` temporary holding secret
/// stack bytes that no `Drop` scrubs (unless returned), or a fresh secret aggregate operand.
fn mir_leaks(mir: &MirModule) -> Vec<String> {
    let mut out = Vec::new();
    for f in &mir.functions {
        let mut stmts = Vec::new();
        walk_stmts(&f.body, &mut stmts);
        let dropped = |n: &str| stmts.iter().any(|s| matches!(s, MirStmt::Drop(p) if p.local == n && p.fields.is_empty() && drop_scrub(mir, &f.name, p).is_some()));
        let returned = |n: &str| stmts.iter().any(|s| matches!(s, MirStmt::Return(Some(MirExpr { kind: MirExprKind::Local(r), .. })) if r == n));
        for s in &stmts {
            let (name, ty, value) = match s {
                MirStmt::Let { name, ty, value } => (name, ty, value),
                MirStmt::Expr(e) if fresh_aggregate(e) && scrub_plan(mir, &e.ty, &sal_mir::mir::secret_scrub::mir_expr_qual(mir, &f.name, e)).is_some() => {
                    out.push(format!("{}: discarded secret result {:?}", f.name, e.kind));
                    continue;
                }
                MirStmt::Expr(e) | MirStmt::Return(Some(e)) | MirStmt::Assign { value: e, .. } => {
                    operand_leaks(mir, f, e, &mut out);
                    continue;
                }
                MirStmt::Match { scrutinee, .. } => {
                    operand_leaks(mir, f, scrutinee, &mut out);
                    continue;
                }
                _ => continue,
            };
            operand_leaks(mir, f, value, &mut out);
            let qual = mir.scrubs.place_qual(&f.name, name, &[]);
            let value_qual = sal_mir::mir::secret_scrub::mir_expr_qual(mir, &f.name, value);
            let secret = scrub_plan(mir, ty, qual).or_else(|| scrub_plan(mir, ty, &value_qual)).is_some();
            if name.starts_with('$') && secret && !mir.needs_drop(ty) && !dropped(name) && !returned(name) {
                out.push(format!("{}: `{name}` ({ty:?}) is never scrubbed", f.name));
            }
        }
    }
    out
}

/// A C `main` that runs each `(label, call)` from a fresh, zeroed stack and prints
/// `label result stack_run slots_run`: the longest run of `KEY` bytes left in the stack the
/// call released and in the static `slots` buffer `edit` probes write.
fn probe_harness(externs: &[&str], probes: &[(&str, &str)]) -> String {
    let mut c = String::from("#include <stdint.h>\n#include <stdio.h>\nunsigned char slots[256];\n");
    for e in externs {
        let _ = writeln!(c, "extern int64_t {e};");
    }
    c.push_str("__attribute__((noinline)) static void prefault(void) {\n  volatile unsigned char big[65536];\n  for (int i = 0; i < 65536; i++) big[i] = 0;\n}\n");
    let _ = write!(c, "static int run_of(const volatile unsigned char *p, long n) {{\n  int run = 0, best = 0;\n  for (long i = 0; i < n; i++) {{\n    if (p[i] == {KEY}) {{ run++; if (run > best) best = run; }} else run = 0;\n  }}\n  return best;\n}}\n");
    c.push_str("__attribute__((noinline)) static int scan(void) {\n  volatile unsigned char here = 0;\n  return run_of(&here - 49152, 49152);\n}\n");
    for (i, (_, call)) in probes.iter().enumerate() {
        let _ = writeln!(c, "__attribute__((noinline)) static int64_t call_{i}(void) {{\n  volatile unsigned char pad[4096];\n  pad[0] = 0;\n  return {call};\n}}");
    }
    c.push_str("int main(void) {\n");
    for (i, (label, _)) in probes.iter().enumerate() {
        let _ = writeln!(c, "  {{ prefault(); long long r = (long long)call_{i}(); int s = scan(); printf(\"{label} %lld %d %d\\n\", r, s, run_of(slots, 256)); }}");
    }
    c.push_str("  return 0;\n}\n");
    c
}

/// Links `object` with [`probe_harness`] and returns `(label, result, stack_run, slots_run)` rows.
fn run_probe(label: &str, dir: &Path, object: &[u8], harness: &str) -> Vec<(String, i64, i64, i64)> {
    let (obj, exe) = (dir.join(format!("{label}.o")), dir.join(label));
    std::fs::write(&obj, object).expect("write object");
    link_c_harness(&obj, harness, &exe).unwrap_or_else(|e| panic!("{label}: link: {e}"));
    let out = Command::new(&exe).output().expect("run probe");
    assert!(out.status.success(), "{label}: probe failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.lines()
        .map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            let num = |i: usize| w.get(i).and_then(|v| v.parse().ok()).unwrap_or(-1);
            (w.first().copied().unwrap_or_default().to_string(), num(1), num(2), num(3))
        })
        .collect()
}

// @sace-calls run_probe
// @sace-calls temp_dir
/// Every probe row of `src` on LLVM `-O3`, LLVM `-Oz` and Cranelift AOT objects (LLVM rows only
/// with clang), labelled `backend:probe`.
fn probe_backends(tag: &str, src: &str, externs: &[&str], probes: &[(&str, &str)]) -> Vec<(String, i64, i64, i64)> {
    let module = checked(src);
    let harness = probe_harness(externs, probes);
    let dir = temp_dir(tag);
    let mut rows = Vec::new();
    let tagged = |backend: &str, r: Vec<(String, i64, i64, i64)>| r.into_iter().map(|(l, a, b, c)| (format!("{backend}:{l}"), a, b, c)).collect::<Vec<_>>();
    if find_clang().is_some() {
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM object");
            rows.extend(tagged(&format!("{opt:?}"), run_probe(&format!("{tag}_{opt:?}"), &dir, &art.object_bytes, &harness)));
        }
    }
    let aot = compile_module_object(&module).expect("AOT object");
    rows.extend(tagged("aot", run_probe(&format!("{tag}_aot"), &dir, &aot.object_bytes, &harness)));
    let _ = std::fs::remove_dir_all(&dir);
    for row in &rows {
        eprintln!("{tag} probe {row:?}");
    }
    rows
}

// @sace-calls src
// @sace-calls mir_leaks
// @sace-calls run_backends
// @sace-calls probe_backends
#[test]
fn p0_09_every_compiler_temporary_of_a_secret_is_scrubbed() {
    let text = src(&[KEY_TYPES, TEMPS_SRC, OWN_SRC]);
    let mir = lower_module_to_mir(&checked(&text), None).expect("lower");
    let leaks = mir_leaks(&mir);
    let cases: Vec<Case> = vec![
        ("nestedCall", vec![KEY], 2), ("fieldProj", vec![KEY], 2), ("matchPayload", vec![KEY, 1], 3), ("matchPayload", vec![KEY, 0], 4),
        ("tryCase", vec![KEY, 1], 5), ("tryCase", vec![KEY, 0], 0), ("vaultCase", vec![KEY], 6), ("deferCase", vec![KEY], 8),
        ("reassign", vec![KEY], 10), ("ownKey", vec![KEY], 9), ("ownLit", vec![KEY], 8),
    ];
    let jit = compile_module_native(&checked(&text)).expect("JIT");
    for (name, args, want) in &cases {
        assert_eq!(jit.call_i64(name, args).expect("JIT call"), *want, "JIT {name}{args:?}");
    }
    run_backends("secret_temps", &src(&[KEY_TYPES, TEMPS_SRC]), &cases[..9], false);
    let externs = ["nestedCall(int64_t)", "fieldProj(int64_t)", "matchPayload(int64_t, int64_t)", "tryCase(int64_t, int64_t)", "vaultCase(int64_t)", "deferCase(int64_t)", "reassign(int64_t)", "ownKey(int64_t)", "ownLit(int64_t)"];
    let probes = [
        ("nestedCall", "nestedCall(167)"), ("fieldProj", "fieldProj(167)"), ("matchPayload", "matchPayload(167, 1)"), ("tryCase", "tryCase(167, 1)"),
        ("vaultCase", "vaultCase(167)"), ("deferCase", "deferCase(167)"), ("reassign", "reassign(166)"), ("ownKey", "ownKey(167)"), ("ownLit", "ownLit(167)"),
    ];
    let rows = probe_backends("secret_temps_probe", &text, &externs, &probes);
    let dirty: Vec<_> = rows.iter().filter(|(_, _, stack, _)| *stack >= 4).collect();
    assert!(leaks.is_empty() && dirty.is_empty(), "secret copies left behind:\nMIR: {leaks:#?}\ndead stack: {dirty:#?}");
}

// @sace-calls src
// @sace-calls mir_leaks
#[test]
fn p0_09_secret_string_arguments_are_scrubbed_by_the_caller() {
    let text = src(&[STR_SRC]);
    let mir = lower_module_to_mir(&checked(&text), None).expect("lower");
    let f = mir.functions.iter().find(|f| f.name == "strArg").expect("strArg");
    let mut stmts = Vec::new();
    walk_stmts(&f.body, &mut stmts);
    let scrubs = stmts.iter().filter(|s| matches!(s, MirStmt::Drop(p) if format!("{:?}", drop_scrub(&mir, &f.name, p)).contains("sal_rt_secret_scrub_str"))).count();
    assert!(scrubs >= 1, "the `secret(\"..\")` argument is scrubbed after the call: {:#?}", f.body);
    assert!(mir_leaks(&mir).is_empty(), "{:?}", mir_leaks(&mir));
    let jit = compile_module_native(&checked(&text)).expect("JIT");
    assert_eq!(jit.call_i64("strArg", &[]).expect("JIT"), 11);
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(&text), None).expect("LLVM IR");
    let body = ir.split("\ndefine ").find(|d| d.lines().next().is_some_and(|l| l.contains("strArg\"(") || l.contains("@strArg("))).unwrap_or_default();
    assert!(body.contains("@\"sal_rt_secret_scrub_str\"("), "LLVM scrubs the argument buffer:\n{body}");
}

// @sace-calls src
// @sace-calls run_backends
// @sace-calls probe_backends
// @sace-calls ir_body
#[test]
fn p0_10_array_set_over_a_secret_choice_zeroes_the_old_key_in_place() {
    let text = src(&[KEY_TYPES, SLOT_SRC]);
    run_backends("secret_slots", &text, &[("slotCycle", vec![KEY], 25), ("slotVar", vec![KEY], 14)], false);
    let externs = ["install(unsigned char *, int64_t)", "revoke(unsigned char *)", "slotCycle(int64_t)", "slotVar(int64_t)"];
    let probes = [("install", "install(slots, 167)"), ("revoke", "revoke(slots)"), ("slotCycle", "slotCycle(167)"), ("slotVar", "slotVar(167)")];
    let rows = probe_backends("secret_slots_probe", &text, &externs, &probes);
    for (label, result, stack, slots) in &rows {
        assert!(*stack < 4, "{label}: {stack} key bytes left in the released stack");
        if label.ends_with(":install") {
            assert!(*result == 12 && *slots >= 32, "{label}: the key is installed in the caller's array ({slots})");
        }
        if label.ends_with(":revoke") {
            assert!(*result == 13 && *slots < 4, "{label}: `Revoked` leaves {slots} bytes of the old key in the array slot");
        }
    }
    let Some(clang) = find_clang() else { return };
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(&text), None).expect("LLVM IR");
    let dir = temp_dir("secret_slots_dse");
    for opt in ["-O3", "-Oz"] {
        std::fs::write(dir.join("in.ll"), &ir).expect("write ir");
        let out = Command::new(&clang).args(["-x", "ir", opt, "-S", "-emit-llvm"]).arg(dir.join("in.ll")).args(["-o", "-"]).output().expect("clang");
        assert!(out.status.success(), "clang {opt}: {}", String::from_utf8_lossy(&out.stderr));
        let opt_ir = String::from_utf8_lossy(&out.stdout);
        let body = ir_body(&opt_ir, "revoke");
        let zeroing = body.matches(", i1 true)").count() + body.matches("store volatile").count();
        let barriers = body.matches("asm sideeffect \"\", \"r,~{memory}\"").count();
        eprintln!("{opt} revoke: {zeroing} volatile zeroing(s), {barriers} barrier(s)");
        assert!(zeroing >= 1 && barriers >= 1, "{opt}: `revoke` volatile-zeroes the overwritten slot:\n{body}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Every `define` of `name` (or its `.sal.body.` twin) in LLVM IR text, joined.
fn ir_body(ir: &str, name: &str) -> String {
    let heads = [format!("@\"{name}\"("), format!("@{name}("), format!("@\".sal.body.{name}\"("), format!("@.sal.body.{name}(")];
    let defs = ir.split("\ndefine ").skip(1).filter(|d| d.lines().next().is_some_and(|l| heads.iter().any(|h| l.contains(h.as_str()))));
    defs.map(|d| d.split("\n}").next().unwrap_or(d)).collect::<Vec<_>>().join("\n")
}

// @sace-calls src
// @sace-calls run_backends
// @sace-calls probe_backends
// @sace-calls mir_leaks
#[test]
fn p1_17_secret_array_literals_lower_and_scrub_on_every_backend() {
    let text = src(&[KEY_TYPES, ARR_SRC]);
    let mir = lower_module_to_mir(&checked(&text), None).expect("`[secret(x); 2]` / `[secret(a), secret(b)]` lower");
    for (name, bytes) in [("arrRepeat", "bytes: 16"), ("arrLit", "bytes: 16"), ("arrBare", "bytes: 16"), ("arrKeys", "bytes: 64")] {
        let f = mir.functions.iter().find(|f| f.name == name).expect("function");
        let mut stmts = Vec::new();
        walk_stmts(&f.body, &mut stmts);
        let scrubs: Vec<String> = stmts.iter().filter_map(|s| match s {
            MirStmt::Drop(p) if p.local.starts_with("ks") => Some(format!("{:?}", drop_scrub(&mir, &f.name, p))),
            _ => None,
        }).collect();
        assert!(!scrubs.is_empty() && scrubs.iter().all(|s| s.contains(bytes)), "{name}: the secret array is zeroed whole ({bytes}): {scrubs:?}");
    }
    assert!(mir_leaks(&mir).is_empty(), "{:?}", mir_leaks(&mir));
    let cases: Vec<Case> = vec![("arrRepeat", vec![5], 16), ("arrLit", vec![5, 6], 17), ("arrBare", vec![5], 18), ("arrKeys", vec![KEY], 19)];
    run_backends("secret_arrays", &text, &cases, false);
    let rows = probe_backends("secret_arrays_probe", &text, &["arrKeys(int64_t)"], &[("arrKeys", "arrKeys(167)")]);
    assert!(rows.iter().all(|(_, r, stack, _)| *r == 19 && *stack < 4), "{rows:?}");
}

const REVOKE_SRC: &str = "function setRevoked(edit s: Slot) returns Int\n  s = Slot::Revoked\n  return 1\nend\n";

// @sace-calls src
// @sace-calls run_probe
// @sace-calls temp_dir
/// Neon C P1-1: `s = Slot::Revoked` (a payload-less variant of a payload-carrying choice) never
/// copies dead stack into the payload of `s`. The C harness fills the stack below it with
/// `KEY` bytes, then assigns `Revoked` over a zeroed `Slot`: no `KEY` byte may reach it (LLVM
/// `-O3` / `-Oz` and Cranelift AOT).
#[test]
fn p1_1_short_variant_assignment_never_copies_dead_stack() {
    let module = checked(&src(&[KEY_TYPES, REVOKE_SRC]));
    let harness = format!(
        "#include <stdint.h>\n#include <stdio.h>\nunsigned char slot[64];\nextern int64_t setRevoked(unsigned char *);\n\
         __attribute__((noinline)) static void dirty(void) {{\n  volatile unsigned char big[16384];\n  for (int i = 0; i < 16384; i++) big[i] = {KEY};\n}}\n\
         int main(void) {{\n  dirty();\n  long long r = (long long)setRevoked(slot);\n  int n = 0;\n  for (int i = 0; i < 64; i++) n += slot[i] == {KEY};\n  \
         printf(\"setRevoked %lld 0 %d\\n\", r, n);\n  return 0;\n}}\n"
    );
    let dir = temp_dir("secret_revoke_dirty");
    let mut objects = vec![("aot".to_string(), compile_module_object(&module).expect("AOT object").object_bytes)];
    if find_clang().is_some() {
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM object");
            objects.push((format!("{opt:?}"), art.object_bytes));
        }
    }
    for (backend, bytes) in &objects {
        let rows = run_probe(&format!("revoke_{backend}"), &dir, bytes, &harness);
        eprintln!("{backend}: {rows:?}");
        assert!(rows.iter().any(|(l, r, _, n)| l == "setRevoked" && *r == 1 && *n == 0), "{backend}: `Revoked` copied dead stack into the slot: {rows:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
