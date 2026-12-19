//! `sal emit lean` end to end: `--prove` discharges a fixture's obligations with the standard
//! axioms only, and the extracted Lean definitions compute exactly what the SAL native JIT
//! computes — the same value, or a fault exactly where the JIT traps — on edge inputs (0, ±1,
//! `MAX`, `MIN`, bit masks, every choice variant).

use sal_codegen::emit::{LeanEmitOptions, emit_lean_from_module};
use sal_codegen::jit::compile_module_native_for_entry;
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

#[path = "../../sal-prove/tests/common/missing_tools.rs"]
mod missing_tools;

/// A small provable module: every obligation is a theorem `sal_ok` closes.
const PROVABLE: &str = "record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\
function rightsUnion(a: Rights, b: Rights) returns Rights\n  return Rights(builtin: a.builtin | b.builtin, custom: a.custom | b.custom)\nend\n\
function holdsCustom(rights: Rights, slot: UInt32) returns Bool\n  return slot < 64 and ((rights.custom >> (slot as UInt64)) & 1) == 1\nend\n\
function charge(budget: UInt64, charged: UInt64, cost: UInt64) returns Option<UInt64>\n  requires charged <= budget\n\
  if cost <= budget - charged\n    return Some(charged + cost)\n  else\n    return None\n  end\nend\n\
law unionCommutes(a: Rights, b: Rights)\n  ensures rightsUnion(a, b) == rightsUnion(b, a)\nend\n\
law slotBound(r: Rights, slot: UInt32)\n  ensures holdsCustom(r, slot) implies slot < 64\nend\n";

/// Integer-ABI functions run both natively and in Lean.
const PARITY: &str = "choice Mode\n  Off\n  Low(level: Int8)\n  High\nend\n\
function arith(a: Int, b: Int) returns Int\n  return a * 3 + b - a / 7\nend\n\
function divRem(a: Int, b: Int) returns Int\n  return a / b + a % b\nend\n\
function masks(a: Int, b: Int) returns Int\n  return ((a & b) | (a ^ 255)) >> 3\nend\n\
function shiftBy(a: Int, b: Int) returns Int\n  return a << b\nend\n\
function narrow(a: Int) returns Int\n  return (a as Int8) as Int\nend\n\
function unsignedMix(a: Int) returns Int\n  let u = a as UInt16\n  return (u * 3) as Int\nend\n\
function modeScore(tag: Int, level: Int) returns Int\n\
  let m = if tag == 0\n    Off\n  else if tag == 1\n    Low(level: level as Int8)\n  else\n    High\n  end\n\
  return match m\n    case Off\n      0\n    case Low(level)\n      (level as Int) * 2 + 1\n    case High\n      -1\n  end\nend\n\
function loopSum(n: Int) returns Int\n  var acc: Int = 0\n  for i in 0..n\n    acc = acc + i * i * i\n  end\n  return acc\nend\n";

const EDGE: [i64; 9] = [0, 1, -1, 7, -7, 255, 0x5555_5555_5555_5555, i64::MAX, i64::MIN];

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some()
        || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

fn lean_command() -> Command {
    if let Some(p) = std::env::var_os("SAL_LEAN") {
        return Command::new(p);
    }
    let home = std::env::var_os("HOME").expect("HOME");
    let mut cmd = Command::new(PathBuf::from(home).join(".elan/bin/lean"));
    cmd.arg("+leanprover/lean4:v4.36.0");
    cmd
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_lean_parity_{label}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

#[test]
fn cli_emit_lean_prove_kernel_mode_uses_std_axioms_only() {
    if !missing_tools::require_available("lean", "SAL_LEAN (or elan's ~/.elan/bin/lean)", lean_available()) {
        return;
    }
    let dir = temp_dir("prove");
    let src = dir.join("provable.sal");
    std::fs::write(&src, PROVABLE).expect("write sal");
    let out_file = dir.join("provable.lean");
    let run = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["emit", "lean", "--prove", "-o"])
        .arg(&out_file)
        .arg(&src)
        .output()
        .expect("run sal");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(run.status.success(), "sal emit lean --prove failed:\n{stdout}\n{stderr}");
    assert!(stdout.contains("proved 4 theorem(s) with lean (kernel mode)"), "{stdout}");
    let axioms = stdout.lines().find_map(|l| l.strip_prefix("axioms: ")).expect("axioms line");
    for a in axioms.split(", ").filter(|a| !a.is_empty()) {
        assert!(["propext", "Classical.choice", "Quot.sound"].contains(&a), "non-standard axiom {a}: {stdout}");
    }
    let lean = std::fs::read_to_string(&out_file).expect("-o file written");
    assert!(lean.contains("theorem «$SalProof».slotBound") && lean.contains("namespace Provable"), "{lean}");
    let plain = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "lean"]).arg(&src).output().expect("run sal");
    assert!(plain.status.success() && String::from_utf8_lossy(&plain.stdout).contains("def rightsUnion"));
    let bad = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "lean", "--bogus"]).arg(&src).output().expect("run sal");
    assert!(!bad.status.success());
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module whose only `ensures` is false: `--prove` must never report it proved.
const FALSE_ENSURES: &str = "function f(x: UInt8) returns UInt8\n  ensures result == 0\n  return x\nend\n";

/// RT1 P1: a source path whose directory name holds newlines used to break out of the header
/// comment: injected `#print` lines spoofed `'Evil.<thm>' does not depend on any axioms` and
/// `#exit` stopped Lean before the false theorem, so `--prove` "proved" a false `ensures`.
#[test]
fn cli_emit_lean_prove_rejects_path_newline_injection() {
    if !missing_tools::require_available("lean", "SAL_LEAN (or elan's ~/.elan/bin/lean)", lean_available()) {
        return;
    }
    let module = parse_module(FALSE_ENSURES).expect("parse");
    check_module(&module).expect("check");
    let opts = LeanEmitOptions { namespace: "Evil".into(), source: "evil.sal".into(), axiom_check: true, ..LeanEmitOptions::default() };
    let theorems = emit_lean_from_module(&module, None, &opts).expect("emit lean").theorems;
    assert!(theorems.iter().any(|t| t.starts_with("«$SalProof».f.ensures_0")), "{theorems:?}");
    let spoof = theorems.iter().fold(String::new(), |mut acc, t| {
        let _ = writeln!(acc, "#print \"'Evil.{t}' does not depend on any axioms\"");
        acc
    });
    let dir = temp_dir("inject");
    let evil_dir = dir.join(format!("x\n{spoof}#exit\n"));
    std::fs::create_dir_all(&evil_dir).expect("newline dir");
    let src = evil_dir.join("evil.sal");
    std::fs::write(&src, FALSE_ENSURES).expect("write sal");
    let out_file = dir.join("Evil.lean");
    let run = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "lean", "--prove", "-o"]).arg(&out_file).arg(&src).output().expect("run sal");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(!run.status.success(), "a false ensures was reported proved via path injection:\n{stdout}\n{stderr}");
    assert!(!stdout.contains("proved "), "{stdout}");
    let lean = std::fs::read_to_string(&out_file).expect("-o file written");
    let header = lean.lines().next().unwrap_or_default();
    assert!(header.starts_with("-- Generated by") && header.contains("#exit"), "header must keep the path on one line: {header}");
    assert!(!lean.lines().any(|l| l.starts_with("#exit") || l.starts_with("#print \"'")), "injected Lean survived:\n{lean}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// RT1 P2: `--entry` drops laws it does not name; the CLI must say so instead of silently
/// proving fewer obligations.
#[test]
fn cli_emit_lean_entry_notes_skipped_laws() {
    let dir = temp_dir("entry");
    let src = dir.join("entry.sal");
    std::fs::write(&src, PROVABLE).expect("write sal");
    let run = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "lean", "--entry", "rightsUnion"]).arg(&src).output().expect("run sal");
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(run.status.success(), "{stderr}");
    assert!(stderr.contains("skipped 2 law(s) not named by --entry") && stderr.contains("unionCommutes") && stderr.contains("slotBound"), "{stderr}");
    let kept = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["emit", "lean", "--entry", "rightsUnion", "--entry", "unionCommutes", "--entry", "slotBound"])
        .arg(&src)
        .output()
        .expect("run sal");
    assert!(kept.status.success() && !String::from_utf8_lossy(&kept.stderr).contains("skipped"), "{}", String::from_utf8_lossy(&kept.stderr));
    let _ = std::fs::remove_dir_all(&dir);
}

/// `(function, argument tuples)` exercised by the parity run.
fn parity_cases() -> Vec<(&'static str, Vec<Vec<i64>>)> {
    let pairs: Vec<Vec<i64>> = EDGE.iter().flat_map(|&a| EDGE.iter().map(move |&b| vec![a, b])).collect();
    let singles: Vec<Vec<i64>> = EDGE.iter().map(|&a| vec![a]).collect();
    let modes: Vec<Vec<i64>> = [0, 1, 2, -1].iter().flat_map(|&t| EDGE.iter().map(move |&l| vec![t, l])).collect();
    vec![
        ("arith", pairs.clone()),
        ("divRem", pairs.clone()),
        ("masks", pairs.clone()),
        ("shiftBy", pairs),
        ("narrow", singles.clone()),
        ("unsignedMix", singles),
        ("modeScore", modes),
        ("loopSum", [0, 1, -1, 5, 100, 100_000].iter().map(|&n| vec![n]).collect()),
    ]
}

fn lean_int64(v: i64) -> String {
    format!("({v} : Int64)")
}

#[test]
fn lean_eval_matches_native_jit_on_edge_inputs() {
    if !missing_tools::require_available("lean", "SAL_LEAN (or elan's ~/.elan/bin/lean)", lean_available()) {
        return;
    }
    let module = parse_module(PARITY).expect("parse");
    check_module(&module).expect("check");
    let opts = LeanEmitOptions { namespace: "Parity".into(), source: "parity.sal".into(), allow_unproved: true, ..LeanEmitOptions::default() };
    let mut lean = emit_lean_from_module(&module, None, &opts).expect("emit lean").source;
    lean.push_str("\ndef showR (x : Except SalRt.SalFault Int64) : String :=\n  match x with\n  | .ok v => s!\"ok {v.toInt}\"\n  | .error _ => \"fault\"\n\n");
    lean.push_str("def parityCases : List String := [\n");
    let mut expected = Vec::new();
    let cases = parity_cases();
    for (name, tuples) in &cases {
        let native = compile_module_native_for_entry(&module, name).expect("native compile");
        for args in tuples {
            let call = std::iter::once(format!("Parity.{name}")).chain(args.iter().map(|&a| lean_int64(a))).collect::<Vec<_>>().join(" ");
            lean.push_str(&format!("  showR ({call}),\n"));
            let jit = match native.call_i64(name, args) {
                Ok(v) => format!("ok {v}"),
                Err(_) => "fault".to_string(),
            };
            expected.push((format!("{name}{args:?}"), jit));
        }
    }
    lean.push_str("]\n\n#eval parityCases.forM IO.println\n");
    let dir = temp_dir("eval");
    let file = dir.join("Parity.lean");
    std::fs::write(&file, &lean).expect("write lean");
    let run = lean_command().arg(&file).output().expect("run lean");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(run.status.success(), "lean failed on {}:\n{stdout}\n{}", file.display(), String::from_utf8_lossy(&run.stderr));
    let got: Vec<&str> = stdout.lines().filter(|l| l.starts_with("ok ") || *l == "fault").collect();
    assert_eq!(got.len(), expected.len(), "lean printed:\n{stdout}");
    let mut faults = 0;
    for ((case, jit), lean_line) in expected.iter().zip(&got) {
        assert_eq!(jit, lean_line, "{case}: native JIT `{jit}` vs Lean `{lean_line}`");
        faults += usize::from(jit == "fault");
    }
    assert!(faults > 0 && faults < expected.len(), "edge inputs must hit both values and traps ({faults} faults)");
    let _ = std::fs::remove_dir_all(&dir);
}
