//! `sal emit lean`: golden shapes, the output lint (no `sorry` / `partial` / `unsafe` /
//! `native_decide` / `bv_decide` / `do` / `pure`), unproved-obligation mode, and — when a Lean
//! 4.36 toolchain is installed — that the extracted file checks and every theorem is proved
//! with the standard axioms only.

use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_core::numeric::IntWidth;
use sal_emit::{LeanEmitOptions, LeanEmitted, emit_lean, emit_lean_from_module};
use sal_mir::fir::{FirExpr, FirPrim};
use std::path::PathBuf;
use std::process::Command;

/// Provable kernel: every obligation is discharged by `sal_ok`.
const KERNEL: &str = "record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\
choice FieldPolicy\n  Open\n  Sensitive\n  Capability(slot: UInt32)\n  Secret\nend\n\
record FieldBits\n  disclosed: Bool\n  revealable: Bool\n  sealed: Bool\nend\n\
choice PolicyFold\n  Strictest(policy: FieldPolicy)\n  Conflicted\nend\n\
choice Feed\n  Admit(policy: FieldPolicy)\n  Refuse\nend\n\
function revealBit() returns UInt16\n  return 2\nend\n\
function rightsUnion(a: Rights, b: Rights) returns Rights\n  return Rights(builtin: a.builtin | b.builtin, custom: a.custom | b.custom)\nend\n\
function holdsBuiltin(rights: Rights, bit: UInt16) returns Bool\n  return bit < 16 and ((rights.builtin >> bit) & 1) == 1\nend\n\
function holdsCustom(rights: Rights, slot: UInt32) returns Bool\n  return slot < 64 and ((rights.custom >> (slot as UInt64)) & 1) == 1\nend\n\
function fieldBits(policy: FieldPolicy, rights: Rights) returns FieldBits\n\
  ensures (not result.revealable) or (result.disclosed and not result.sealed)\n\
  ensures (not result.sealed) or result.disclosed\n\
  return match policy\n    case Open\n      FieldBits(disclosed: true, revealable: false, sealed: false)\n\
    case Sensitive\n      FieldBits(disclosed: holdsBuiltin(rights, 1), revealable: false, sealed: false)\n\
    case Capability(slot)\n      FieldBits(disclosed: holdsCustom(rights, slot), revealable: false, sealed: false)\n\
    case Secret\n      let mayReveal = holdsBuiltin(rights, revealBit())\n      FieldBits(disclosed: true, revealable: mayReveal, sealed: not mayReveal)\n  end\nend\n\
function charge(budget: UInt64, charged: UInt64, cost: UInt64) returns Option<UInt64>\n  requires charged <= budget\n\
  if cost <= budget - charged\n    return Some(charged + cost)\n  else\n    return None\n  end\nend\n\
function stricter(left: PolicyFold, right: FieldPolicy) returns PolicyFold\n  return match left\n    case Conflicted\n      Conflicted\n\
    case Strictest(held)\n      match right\n        case Secret\n          Strictest(policy: Secret)\n        case Open\n          left\n\
        case Sensitive\n          match held\n            case Secret\n              Strictest(policy: Secret)\n            case Capability(slot)\n              Conflicted\n            else\n              Strictest(policy: Sensitive)\n          end\n\
        case Capability(nextSlot)\n          match held\n            case Secret\n              Strictest(policy: Secret)\n            case Sensitive\n              Conflicted\n\
            case Capability(heldSlot)\n              if heldSlot == nextSlot\n                left\n              else\n                Conflicted\n              end\n\
            case Open\n              Strictest(policy: Capability(slot: nextSlot))\n          end\n      end\n  end\nend\n\
function feed(fold: PolicyFold) returns Feed\n  return match fold\n    case Conflicted\n      Refuse\n    case Strictest(policy)\n\
      match policy\n        case Secret\n          Refuse\n        else\n          Admit(policy: policy)\n      end\n  end\nend\n\
law unionCommutes(a: Rights, b: Rights)\n  ensures rightsUnion(a, b) == rightsUnion(b, a)\nend\n\
law foldPermutes(f: PolicyFold, a: FieldPolicy, b: FieldPolicy)\n  ensures feed(stricter(stricter(f, a), b)) == feed(stricter(stricter(f, b), a))\nend\n\
law slotBound(r: Rights, slot: UInt32)\n  ensures holdsCustom(r, slot) implies slot < 64\n  proof tested\nend\n";

/// Every `FIR` construct the extraction handles; obligations stay unproved.
const FEATURES: &str = "record Acc\n  total: Int32\n  count: Int\nend\n\
choice Shape\n  Dot\n  Line(len: Int16)\nend\n\
function sumTo(n: Int32) returns Int32\n  var acc: Int32 = 0\n  for i in 0..(n as Int)\n    acc = acc + (i as Int32)\n  end\n  return acc\nend\n\
function mix(a: Int16, b: Int16) returns Int16\n  return a / b + a % b - (-a) * 2\nend\n\
function bits(x: UInt32, k: UInt32) returns UInt32\n  return ((x << k) ^ (x >> 3)) & ~x\nend\n\
function narrowTo(x: Int) returns UInt8\n  return x as UInt8\nend\n\
function classify(x: Int) returns Int\n  return match x\n    case 0\n      10\n    case 1\n      20\n    else\n      30\n  end\nend\n\
function pick(i: Int) returns Int\n  let xs = [5, 6, 7, 8]\n  return sliceGet(asSlice(xs), i)\nend\n\
function total(xs: Slice<Int>) returns Int\n  var acc: Int = 0\n  for i in 0..sliceLength(xs)\n    acc = acc + sliceGet(xs, i)\n  end\n  return acc\nend\n\
function safeDiv(a: Int, b: Int) returns Result<Int, Int>\n  if b == 0\n    return Err(a)\n  end\n  return Ok(a / b)\nend\n\
function size(s: Shape) returns Int\n  return match s\n    case Dot\n      0\n    case Line(len)\n      len as Int\n  end\nend\n\
function bump(edit acc: Acc, d: Int32) returns Int\n  acc = Acc(total: acc.total + d, count: acc.count + 1)\n  return acc.count\nend\n\
function useBump(x: Int32) returns Int\n  var a = Acc(total: 0, count: 0)\n  let n = bump(edit a, x)\n  return n + (a.total as Int)\nend\n";

fn checked(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = check_module(&module) {
        panic!("check failed: {:?}", e.diagnostics.iter().map(|d| d.message.clone()).collect::<Vec<_>>());
    }
    module
}

fn emit(src: &str, allow_unproved: bool) -> LeanEmitted {
    let opts = LeanEmitOptions { namespace: "T".into(), source: "test.sal".into(), allow_unproved, axiom_check: true, ..LeanEmitOptions::default() };
    emit_lean_from_module(&checked(src), None, &opts).unwrap_or_else(|e| panic!("emit lean failed: {e}"))
}

/// The module-specific part of an emitted file (after the inlined `SalRt` prelude).
fn generated(out: &LeanEmitted) -> &str {
    out.source.split_once("namespace T\n").map_or("", |(_, rest)| rest)
}

#[test]
fn lean_emit_golden_shapes() {
    let out = emit(KERNEL, false);
    let g = generated(&out);
    for needle in [
        "structure Rights where\n  builtin : UInt16\n  custom : UInt64\n  deriving Repr, DecidableEq, BEq\n",
        "instance : Inhabited _root_.T.Rights := ⟨_root_.T.Rights.mk (0 : UInt16) (0 : UInt64)⟩",
        "inductive FieldPolicy where\n  | Open\n  | Sensitive\n  | Capability (slot : UInt32)\n  | Secret\n",
        "def rightsUnion (a : _root_.T.Rights) (b : _root_.T.Rights) : Except SalRt.SalFault _root_.T.Rights :=",
        "def charge.requires_0 (budget : UInt64) (charged : UInt64) (cost : UInt64) : Except SalRt.SalFault Bool :=",
        "def fieldBits.ensures_1 ",
        "theorem «$SalProof».holdsCustom.noFault (rights : _root_.T.Rights) (slot : UInt32) :\n    ∀ «$e», _root_.T.holdsCustom rights slot ≠ .error «$e» := by",
        "theorem «$SalProof».charge.noFault (budget : UInt64) (charged : UInt64) (cost : UInt64) («$hreq_0» : _root_.T.charge.requires_0 budget charged cost = .ok true)",
        "theorem «$SalProof».fieldBits.ensures_0_holds ",
        "theorem «$SalProof».unionCommutes (a : _root_.T.Rights) (b : _root_.T.Rights) :\n    _root_.T.unionCommutes.ensures_0 a b = .ok true := by",
        "-- law `slotBound` is `proof tested`: checked by `sal test`\ndef «$SalProof».slotBound_obligation : Prop :=",
        "#print axioms T.«$SalProof».foldPermutes",
    ] {
        assert!(g.contains(needle), "missing `{needle}` in:\n{g}");
    }
    assert!(out.source.starts_with("-- Generated by `sal emit lean` from `test.sal`."));
    assert!(out.theorems.contains(&"«$SalProof».foldPermutes".to_string()), "{:?}", out.theorems);
    assert_eq!(out.obligations, vec!["«$SalProof».slotBound_obligation".to_string()]);
}

#[test]
fn lean_emit_lint_forbids_untrusted_constructs() {
    for (src, allow) in [(KERNEL, false), (FEATURES, true)] {
        let out = emit(src, allow);
        let g = generated(&out);
        for banned in ["sorry", "partial ", "unsafe", "native_decide", "bv_decide", "Id.run", "pure ", ":= do", " do\n", "admit"] {
            assert!(!g.contains(banned), "emitted Lean contains `{banned}`:\n{g}");
        }
        assert!(!out.source.lines().any(|l| l.starts_with("import ")), "the file must check with bare `lean`");
    }
}

#[test]
fn lean_emit_allow_unproved_emits_props_not_theorems() {
    let out = emit(FEATURES, true);
    assert!(out.theorems.is_empty(), "{:?}", out.theorems);
    for needle in ["«$SalProof».sumTo.noFault_obligation", "«$SalProof».mix.noFault_obligation", "«$SalProof».safeDiv.noFault_obligation"] {
        assert!(out.obligations.iter().any(|o| o == needle), "missing {needle} in {:?}", out.obligations);
    }
    let g = generated(&out);
    for needle in ["SalRt.forRange (SalRt.tripCount", "SalRt.cvtI64U8", "SalRt.SalResult.err", "SalRt.arrayGetD", "def bump (acc : _root_.T.Acc) (d : Int32) : Except SalRt.SalFault (Int64 × _root_.T.Acc) :="] {
        assert!(g.contains(needle), "missing `{needle}` in:\n{g}");
    }
}

/// `lean` pinned to v4.36 (`SAL_LEAN` overrides), or `None` when no toolchain is installed.
fn lean_command() -> Option<Command> {
    if let Ok(path) = std::env::var("SAL_LEAN") {
        return Some(Command::new(path));
    }
    let elan = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan/bin/lean"))?;
    if !elan.exists() {
        return None;
    }
    let mut cmd = Command::new(elan);
    cmd.arg("+leanprover/lean4:v4.36.0");
    Some(cmd)
}

fn lean_check(name: &str, out: &LeanEmitted) -> Option<String> {
    if let Ok(dump) = std::env::var("SAL_LEAN_EMIT_DUMP") {
        let _ = std::fs::write(PathBuf::from(dump).join(format!("{name}.lean")), &out.source);
    }
    let mut cmd = lean_command()?;
    let dir = std::env::temp_dir().join(format!("sal_lean_emit_{}_{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join(format!("{name}.lean"));
    std::fs::write(&file, &out.source).expect("write lean");
    let run = cmd.arg(&file).output().expect("run lean");
    let text = format!("{}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    assert!(run.status.success(), "lean rejected {}:\n{text}", file.display());
    let _ = std::fs::remove_dir_all(&dir);
    Some(text)
}

#[test]
fn lean_emit_kernel_checks_and_proves_with_std_axioms() {
    let out = emit(KERNEL, false);
    let Some(text) = lean_check("kernel", &out) else {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    };
    assert!(!text.contains("error"), "{text}");
    for t in &out.theorems {
        let line = text.lines().find(|l| l.starts_with(&format!("'T.{t}'"))).unwrap_or_else(|| panic!("no axioms line for {t}:\n{text}"));
        let ok = line.contains("does not depend on any axioms")
            || line.split_once('[').is_some_and(|(_, axs)| {
                axs.trim_end_matches(']').split(", ").all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a.trim()))
            });
        assert!(ok, "non-standard axioms: {line}");
    }
}

#[test]
fn lean_emit_features_type_check() {
    let out = emit(FEATURES, true);
    if lean_check("features", &out).is_none() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
    }
}

/// RT1 P2: prefix-operator operands of applications (`cvt (-x)`, `cvt (~~~a)`, `R.mk (!c) (-x)`)
/// and `UInt32` / `Int32` array indices (widened to the `Int64` `SalRt.arrayGetD` takes).
const PREFIX_OPS: &str = "record R\n  a: Bool\n  b: Int\nend\n\
function negWiden(x: Int8) returns Int\n  return (-x) as Int\nend\n\
function notWiden(a: UInt8) returns Int\n  return (~a) as Int\nend\n\
function mk(c: Bool, x: Int) returns R\n  return R(a: not c, b: -x)\nend\n\
function idxU(k: Int) returns Int\n  let xs = [5, 6, 7, 8]\n  let i: UInt32 = 2\n  return arrayGet(xs, i) + k\nend\n\
function idxI(k: Int) returns Int\n  let xs = [5, 6, 7, 8]\n  let i: Int32 = 1\n  return arrayGet(xs, i) + k\nend\n";

#[test]
fn lean_emit_prefix_ops_and_narrow_indices_type_check() {
    let out = emit(PREFIX_OPS, true);
    let g = generated(&out);
    for needle in ["SalRt.cvtI8I64 (-x)", "SalRt.cvtU8I64 (~~~a)", "_root_.T.R.mk (!c) (-x)", "SalRt.arrayGetD «$v1» (SalRt.cvtU32I64 «$v2»)", "SalRt.arrayGetD «$v1» (SalRt.cvtI32I64 «$v2»)"] {
        assert!(g.contains(needle), "missing `{needle}` in:\n{g}");
    }
    if lean_check("prefix_ops", &out).is_none() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
    }
}

/// Track 3 P2: `as Decimal` of compound integer operands. Source `if` / `match` / call operands
/// reach `DecFromInt` let-bound, but a raw `FIR` `if` operand (whose width `lean_type_of` cannot
/// see) must still take its width from `DecFromInt(w)` itself.
const DEC_CASTS: &str = "function pickDec(c: Bool, a: Int32, b: Int32) returns Decimal\n  return (if c\n    a\n  else\n    b\n  end) as Decimal\nend\n\
function halfDec(x: UInt16) returns Decimal\n  return half(x) as Decimal\nend\n\
function half(x: UInt16) returns UInt16\n  return x / 2\nend\n\
function toDec(c: Bool, a: Int32, b: Int32) returns Decimal\n  return a as Decimal\nend\n";

#[test]
fn lean_emit_decimal_casts_of_compound_operands_type_check() {
    let mut fir = sal_mir::fir::lower_module_to_fir(&checked(DEC_CASTS), None).expect("fir");
    let f = fir.functions.iter_mut().find(|f| f.name == "toDec").expect("toDec");
    let [c, a, b] = [0, 1, 2].map(|i| FirExpr::Var(f.params[i].bind.var));
    let ite = FirExpr::Ite { cond: Box::new(c), then_e: Box::new(a), else_e: Box::new(b) };
    f.body = FirExpr::Prim { op: FirPrim::DecFromInt(IntWidth::Int32), args: vec![ite] };
    let opts = LeanEmitOptions { namespace: "T".into(), source: "test.sal".into(), allow_unproved: true, ..LeanEmitOptions::default() };
    let out = emit_lean(&fir, &opts).unwrap_or_else(|e| panic!("emit lean failed: {e}"));
    let g = generated(&out);
    for needle in ["SalRt.decOfInt (SalRt.valI32 «$v", "SalRt.decOfInt (SalRt.valU16 «$v", "SalRt.decOfInt (SalRt.valI32 (if "] {
        assert!(g.contains(needle), "missing `{needle}` in:\n{g}");
    }
    if lean_check("dec_casts", &out).is_none() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
    }
}
