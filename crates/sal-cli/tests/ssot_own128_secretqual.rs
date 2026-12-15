//! SSOT Wave 1C regressions: 128-bit `Own` payloads (L3), read-only constant `Secret` arrays
//! (L2), the unified `SecretQual` projections / `expr_qual` (L5) and the failed-`ensures` scrub
//! of a `Secret<T>` result (L11d).
//!
//! * L3: `MirModule::word_count` is the payload size in whole words, so an `Own<Int128>` /
//!   `Own<UInt128>` / `Own<Secret<Int128>>` box holds two words (low, high) and round-trips on
//!   the Cranelift JIT, the Cranelift AOT object and LLVM `-O3` / `-Oz` objects.
//! * L2: `let k: Secret<Array<Int, 4>> = ..; return k` is never hoisted to `.rodata` (its return
//!   scrub writes to it): it runs at `-O3` / `-Oz` and leaves no key byte on the dead stack.
//! * L5: an element of an outer-`Secret` array (also through a field of a `Secret` record) is
//!   secret, so `arraySet` volatile-zeroes the overwritten slot at `-O3` / `-Oz`; `own([a, b])`
//!   of secrets marks its box with `sal_rt_own_scrub`.
//! * L11d: a failing `ensures` drops (scrubs) the `Secret<T>` `result` before its trap.

mod backend_parity;

use backend_parity::{Case, checked, run_object, temp_dir};
use sal_codegen::aot::link_c_harness;
use sal_codegen::llvm::{emit_mir_llvm_ir, find_clang};
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object, lower_module_to_mir};
use sal_core::numeric::IntWidth;
use sal_mir::mir::secret_scrub::{SecretQual, drop_scrub, elem_scrub, is_secret_local, secret_box_payload};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPlace, MirStmt, MirType};
use std::process::Command;

const OWN_WIDE_SRC: &str = "function ownWide(x: Int) returns Int effects [alloc]
  let w: Int128 = (x as Int128) * 4294967296 * 4294967296 + 7
  let o = own(w)
  let back = unbox(take o)
  let hi = back / 4294967296 / 4294967296
  return (hi as Int) * 1000 + ((back - hi * 4294967296 * 4294967296) as Int)
end
function ownNeg(x: Int) returns Int effects [alloc]
  let o = own(x as Int128)
  let v = unbox(take o)
  return v as Int
end
function ownUWide(x: Int) returns Int effects [alloc]
  let w: UInt128 = (x as UInt128) * 4294967296 * 4294967296 + 9
  let o = own(w)
  let back = unbox(o)
  let hi = back / 4294967296 / 4294967296
  return (hi as Int) * 1000 + ((back - hi * 4294967296 * 4294967296) as Int)
end
function ownSecretWide(x: Int) returns Int effects [alloc]
  let s = secret<Int128>((x as Int128) * 4294967296 * 4294967296 + 11)
  let o = own(s)
  let k = unbox(take o)
  let _ = k
  return 21
end
function ownSecretDrop(x: Int) returns Int effects [alloc]
  let o = own(secret<Int128>(x as Int128))
  let _ = o
  return 22
end
";

/// `0xA7A7_A7A7_A7A7_A7A7`: the key word the dead-stack probe looks for.
const KEY_SRC: &str = "function constKey() returns Secret<Array<Int, 4>>
  let k: Secret<Array<Int, 4>> = secret([-6365935209750747225, -6365935209750747225, -6365935209750747225, -6365935209750747225])
  return k
end
function useConstKey(x: Int) returns Int
  let k = constKey()
  let _ = k
  return x + 1
end
function sealedConst(x: Int) returns Secret<Array<Int, 4>>
  ensures x > 0
  return secret([-6365935209750747225, -6365935209750747225, -6365935209750747225, -6365935209750747225])
end
function useSealedConst(x: Int) returns Int
  let k = sealedConst(x)
  let _ = k
  return x + 2
end
";

const SLOT_SRC: &str = "choice Slot
  Revoked
  Active(k: Array<UInt8, 32>)
end
record Holder
  slots: Array<Slot, 4>
end
function revoke(edit s: Array<Slot, 4>) returns Int
  arraySet(edit s, 0, Slot::Revoked)
  return 13
end
function revokeHeld(edit h: Holder) returns Int
  arraySet(edit h.slots, 0, Slot::Revoked)
  return 14
end
";

const PAIR_SRC: &str = "function sink(take o: Own<Array<Secret<Int>, 2>>) returns Int effects [alloc]
  let _ = o
  return 31
end
function ownPair(a: Secret<Int>, b: Secret<Int>) returns Int effects [alloc]
  return sink(take own([a, b]))
end
function ownPairLet(a: Secret<Int>, b: Secret<Int>) returns Int effects [alloc]
  let o = own([a, b])
  return sink(take o)
end
function ownPairBare(a: Int, b: Int) returns Int effects [alloc]
  let o = own([secret(a), secret(b)])
  let _ = o
  return 32
end
";

const ENSURES_SRC: &str = "function sealed(x: Int) returns Secret<Array<Int, 4>>
  ensures x > 0
  return secret([x, x, x, x])
end
function sealedUse(x: Int) returns Int
  let k = sealed(x)
  let _ = k
  return 41
end
";

// @sace-calls run_object
// @sace-calls temp_dir
/// Every case on the Cranelift JIT, then (with clang) on LLVM `-O3` / `-Oz` and Cranelift AOT objects.
fn run_native(label: &str, src: &str, cases: &[Case]) {
    let module = checked(src);
    let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("{label}: JIT: {e}"));
    for (name, args, want) in cases {
        assert_eq!(jit.call_i64(name, args).unwrap_or_else(|e| panic!("{label}: JIT {name}: {e}")), *want, "{label}: JIT {name}{args:?}");
    }
    if find_clang().is_none() {
        eprintln!("{label}: skipping LLVM / AOT objects (no clang)");
        return;
    }
    let dir = temp_dir(label);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        run_object(&format!("llvm_{opt:?}"), &dir, &art.object_bytes, cases);
    }
    let aot = compile_module_object(&module).unwrap_or_else(|e| panic!("{label}: AOT: {e}"));
    run_object("aot", &dir, &aot.object_bytes, cases);
    let _ = std::fs::remove_dir_all(&dir);
}

/// Every `define` of `name` in LLVM IR text, joined.
fn ir_body(ir: &str, name: &str) -> String {
    let heads = [format!("@\"{name}\"("), format!("@{name}("), format!("@\".sal.body.{name}\"("), format!("@.sal.body.{name}(")];
    let defs = ir.split("\ndefine ").skip(1).filter(|d| d.lines().next().is_some_and(|l| heads.iter().any(|h| l.contains(h.as_str()))));
    defs.map(|d| d.split("\n}").next().unwrap_or(d)).collect::<Vec<_>>().join("\n")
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

// @sace-calls own_news
/// The payload of every `own(..)` inside `e`.
fn own_news<'m>(e: &'m MirExpr, out: &mut Vec<&'m MirExpr>) {
    match &e.kind {
        MirExprKind::OwnNew(inner) => {
            out.push(inner);
            own_news(inner, out);
        }
        MirExprKind::Call { args, .. } => args.iter().for_each(|a| if let MirArg::Value(v) = a { own_news(v, out) }),
        MirExprKind::Unbox { boxed: inner, .. } | MirExprKind::DeepClone(inner) | MirExprKind::Field { base: inner, .. } => own_news(inner, out),
        MirExprKind::ArrayLit(elems) => elems.iter().for_each(|v| own_news(v, out)),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, v)| own_news(v, out)),
        _ => {}
    }
}

fn function<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no function `{name}`"))
}

// @sace-calls run_native
// @sace-calls function
// @sace-calls ir_body
#[test]
fn l3_own_int128_and_uint128_round_trip_on_every_native_backend() {
    let mir = lower_module_to_mir(&checked(OWN_WIDE_SRC), None).expect("lower");
    for w in [IntWidth::Int128, IntWidth::UInt128] {
        assert_eq!(mir.word_count(&MirType::Int(w)), 2, "{w:?} is two box words");
        assert!(!MirType::Int(w).fits_word64(), "{w:?} is not one runtime word");
    }
    assert_eq!(mir.word_count(&MirType::Int(IntWidth::Int64)), 1);
    assert_eq!(mir.word_count(&MirType::Bool), 1);
    assert!(MirType::Int(IntWidth::UInt64).fits_word64() && MirType::Float32.fits_word64());
    let cases: Vec<Case> = vec![
        ("ownWide", vec![3], 3007), ("ownWide", vec![0], 7), ("ownNeg", vec![-5], -5), ("ownNeg", vec![i64::MIN], i64::MIN),
        ("ownUWide", vec![4], 4009), ("ownSecretWide", vec![2], 21), ("ownSecretDrop", vec![-9], 22),
    ];
    run_native("ssot_own128", OWN_WIDE_SRC, &cases);
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(OWN_WIDE_SRC), None).expect("LLVM IR");
    for name in ["ownSecretWide", "ownSecretDrop"] {
        let body = ir_body(&ir, name);
        assert!(body.contains("sal_rt_own_scrub"), "{name}: the `Own<Secret<Int128>>` box is marked secret:\n{body}");
        assert!(body.matches("sal_rt_own_set_word").count() >= 2, "{name}: both payload words are stored:\n{body}");
    }
}

/// A C `main` that runs `useConstKey(5)` and `useSealedConst(5)`, each from a fresh, zeroed
/// stack, and prints each result and the longest run of `0xA7` key bytes left in the stack the
/// call released.
const CONST_KEY_PROBE: &str = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t useConstKey(int64_t);\nextern int64_t useSealedConst(int64_t);
__attribute__((noinline)) static void prefault(void) {\n  volatile unsigned char big[65536];\n  for (int i = 0; i < 65536; i++) big[i] = 0;\n}
__attribute__((noinline)) static int64_t call0(void) {\n  volatile unsigned char pad[4096];\n  pad[0] = 0;\n  return useConstKey(5);\n}
__attribute__((noinline)) static int64_t call1(void) {\n  volatile unsigned char pad[4096];\n  pad[0] = 0;\n  return useSealedConst(5);\n}
__attribute__((noinline)) static int scan(void) {\n  volatile unsigned char here = 0;\n  const volatile unsigned char *p = &here - 49152;\n  int run = 0, best = 0;
  for (long i = 0; i < 49152; i++) {\n    if (p[i] == 0xA7) { run++; if (run > best) best = run; } else run = 0;\n  }\n  return best;\n}
int main(void) {\n  prefault();\n  long long r0 = (long long)call0();\n  int s0 = scan();\n  prefault();\n  long long r1 = (long long)call1();\n  int s1 = scan();
  printf(\"%lld %d %lld %d\\n\", r0, s0, r1, s1);\n  return 0;\n}\n";

// @sace-calls run_native
// @sace-calls function
// @sace-calls ir_body
// @sace-calls temp_dir
#[test]
fn l2_returned_constant_secret_array_is_never_hoisted_to_rodata() {
    let module = checked(KEY_SRC);
    let mir = lower_module_to_mir(&module, None).expect("lower");
    let f = function(&mir, "constKey");
    assert!(is_secret_local(&mir, f, "k"), "the returned `k` is a secret local: {:#?}", f.body);
    let f = function(&mir, "sealedConst");
    let result = f.body.iter().find_map(|s| match s {
        MirStmt::Let { name, .. } if name.starts_with("result") => Some(name.clone()),
        _ => None,
    });
    assert!(result.is_some_and(|r| is_secret_local(&mir, f, &r)), "the `ensures` `result` is a secret local: {:#?}", f.body);
    run_native("ssot_const_key", KEY_SRC, &[("useConstKey", vec![5], 6), ("useSealedConst", vec![5], 7)]);
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&module, None).expect("LLVM IR");
    for name in ["constKey", "sealedConst"] {
        let body = ir_body(&ir, name);
        let rodata_scrub = body.lines().any(|l| l.contains("llvm.memset") && l.contains("@.sal.const."));
        assert!(body.contains("i1 true)") && !rodata_scrub, "{name}: a secret array is scrubbed in writable storage, never in `.rodata`:\n{body}");
    }
    if find_clang().is_none() {
        return;
    }
    let dir = temp_dir("ssot_const_key_probe");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM object");
        let (obj, exe) = (dir.join(format!("{opt:?}.o")), dir.join(format!("{opt:?}")));
        std::fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness(&obj, CONST_KEY_PROBE, &exe).unwrap_or_else(|e| panic!("{opt:?}: link: {e}"));
        let out = Command::new(&exe).output().expect("run probe");
        assert!(out.status.success(), "{opt:?}: `return k` of a constant secret array crashed: {:?} {}", out.status, String::from_utf8_lossy(&out.stderr));
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let w: Vec<i64> = text.split_whitespace().filter_map(|v| v.parse().ok()).collect();
        eprintln!("{opt:?} const key probe: {text}");
        assert!(w.len() == 4 && w[0] == 6 && w[2] == 7 && w[1] < 4 && w[3] < 4, "{opt:?}: results / dead-stack key runs: {text}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The `arraySet` place of `f` (its first).
fn array_set_place(f: &MirFunction) -> MirPlace {
    let mut stmts = Vec::new();
    walk_stmts(&f.body, &mut stmts);
    stmts.iter().find_map(|s| match s {
        MirStmt::ArraySet { place, .. } => Some(place.clone()),
        _ => None,
    }).unwrap_or_else(|| panic!("`{}` has no `arraySet`: {:#?}", f.name, f.body))
}

/// Record local `local` of `func` as `Secret<..>` (what a mono-erased `Secret<Array<Slot, 4>>`
/// or `Secret<Holder>` binding carries; the checker rejects naming them in `arraySet`).
fn mark_secret(mir: &mut MirModule, func: &str, local: &str) {
    let places = mir.scrubs.fns.entry(func.to_string()).or_default().places.entry(local.to_string()).or_default();
    places.insert(Vec::new(), SecretQual::Secret(Box::default()));
}

// @sace-calls function
// @sace-calls array_set_place
// @sace-calls mark_secret
// @sace-calls ir_body
// @sace-calls temp_dir
#[test]
fn l5_array_set_into_an_outer_secret_array_zeroes_the_old_slot() {
    let mut mir = lower_module_to_mir(&checked(SLOT_SRC), None).expect("lower");
    for name in ["revoke", "revokeHeld"] {
        let place = array_set_place(function(&mir, name));
        assert!(elem_scrub(&mir, function(&mir, name), &place).is_none(), "{name}: a plain `Slot` slot is not scrubbed");
        mark_secret(&mut mir, name, &place.local);
        let plan = elem_scrub(&mir, function(&mir, name), &place);
        assert!(plan.as_ref().is_some_and(|p| p.zeroes_storage()), "{name}: an element of a `Secret` array is secret ({place:?}): {plan:?}");
    }
    let Some(clang) = find_clang() else { return };
    let ir = emit_mir_llvm_ir(&mir, LlvmOptLevel::O3).expect("LLVM IR");
    let dir = temp_dir("ssot_secret_slots_dse");
    for opt in ["-O3", "-Oz"] {
        std::fs::write(dir.join("in.ll"), &ir).expect("write ir");
        let out = Command::new(&clang).args(["-x", "ir", opt, "-S", "-emit-llvm"]).arg(dir.join("in.ll")).args(["-o", "-"]).output().expect("clang");
        assert!(out.status.success(), "clang {opt}: {}", String::from_utf8_lossy(&out.stderr));
        let opt_ir = String::from_utf8_lossy(&out.stdout);
        for name in ["revoke", "revokeHeld"] {
            let body = ir_body(&opt_ir, name);
            let zeroing = body.matches(", i1 true)").count() + body.matches("store volatile").count();
            assert!(zeroing >= 1, "{opt}: `{name}` volatile-zeroes the overwritten secret slot:\n{body}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// @sace-calls run_native
// @sace-calls function
// @sace-calls walk_stmts
// @sace-calls own_news
// @sace-calls ir_body
#[test]
fn l5_own_of_a_secret_array_literal_marks_the_box_secret() {
    let module = checked(PAIR_SRC);
    let mir = lower_module_to_mir(&module, None).expect("lower");
    for name in ["ownPair", "ownPairLet", "ownPairBare"] {
        let f = function(&mir, name);
        let mut stmts = Vec::new();
        walk_stmts(&f.body, &mut stmts);
        let mut payloads = Vec::new();
        for s in &stmts {
            match s {
                MirStmt::Let { value: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) | MirStmt::Assign { value: e, .. } => own_news(e, &mut payloads),
                _ => {}
            }
        }
        assert!(!payloads.is_empty(), "{name}: has an `own(..)`: {:#?}", f.body);
        assert!(payloads.iter().all(|p| secret_box_payload(&mir, name, p)), "{name}: `own([a, b])` of secrets allocates a secret box: {payloads:#?}");
    }
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&module, None).expect("LLVM IR");
    for name in ["ownPair", "ownPairLet", "ownPairBare"] {
        let body = ir_body(&ir, name);
        assert!(body.contains("sal_rt_own_scrub"), "{name}: the box is marked with `sal_rt_own_scrub`:\n{body}");
    }
    run_native("ssot_own_pair", PAIR_SRC, &[("ownPair", vec![1, 2], 31), ("ownPairLet", vec![3, 4], 31), ("ownPairBare", vec![5, 6], 32)]);
}

// @sace-calls run_native
// @sace-calls function
// @sace-calls walk_stmts
#[test]
fn l11d_failed_ensures_scrubs_a_secret_result_before_the_trap() {
    let mir = lower_module_to_mir(&checked(ENSURES_SRC), None).expect("lower");
    let f = function(&mir, "sealed");
    let mut stmts = Vec::new();
    walk_stmts(&f.body, &mut stmts);
    let failing: Vec<&Vec<MirStmt>> = stmts.iter().filter_map(|s| match s {
        MirStmt::If { then_body, .. } if matches!(then_body.last(), Some(MirStmt::TrapIf { .. })) => Some(then_body),
        _ => None,
    }).collect();
    assert!(!failing.is_empty(), "`ensures` lowers to a guarded trap: {:#?}", f.body);
    for body in failing {
        let scrubbed = body.iter().any(|s| matches!(s, MirStmt::Drop(p) if p.local.starts_with("result") && drop_scrub(&mir, &f.name, p).is_some()));
        assert!(scrubbed, "a failing `ensures` scrubs the `Secret<T>` result before trapping: {body:#?}");
    }
    run_native("ssot_ensures_secret", ENSURES_SRC, &[("sealedUse", vec![3], 41)]);
}
