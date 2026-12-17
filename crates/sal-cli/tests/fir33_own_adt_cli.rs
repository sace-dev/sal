//! `FIR` 3.3 end to end through the real `sal` CLI (Wave 5A-3): SAL source programs over
//! copy-on-write `Own<T>` recursive ADTs (a persistent search tree `PTree` and a compiler AST pass
//! over `Expr`), written in direct self-recursive style, go SAL -> `FIR` 3.3 -> Lean 4.36:
//! `sal emit lean` extracts `inductive`s with `termination_by structural` defs and `induction`
//! proofs, `sal prove --lean` certifies their contracts `PROVED kernel` (standard axioms only),
//! plain `sal prove` fails closed (`UNKNOWN`: recursion needs Lean, never an SMT proof, even from
//! a lying solver that answers `unsat` to every query and so "proves" a false control), planted
//! bugs (a `constFold` that drops `Neg`, an off-by-one `treeSize` bound) are never certified, and
//! signed `--emit-facts` drive `sal run --proofs` / `sal build --target wasm --proofs` to results
//! identical to plain `sal run` (stale facts elide nothing).
//!
//! `treeSize` uses checked `+`, so only its `ensures` is kernel-proved: its overflow sites stay
//! honestly `UNKNOWN` (the count is unbounded). `eval` wraps, so it has no fault sites at all.

#![cfg(unix)]

mod common;

use common::{TempDir, lean_available, node_available};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

const PTREE: &str = r"choice PTree
  Leaf
  Node(left: Own<PTree>, key: Int, val: Int, right: Own<PTree>)
end
function treeSize(t: PTree) returns Int
  ensures result >= 0
  return match t
    case Leaf
      0
    case Node(left, key, val, right)
      1 + treeSize(unbox(left)) + treeSize(unbox(right))
  end
end
function treeContains(t: PTree, k: Int) returns Bool
  return match t
    case Leaf
      false
    case Node(left, key, val, right)
      if k == key
        true
      else
        if k < key
          treeContains(unbox(left), k)
        else
          treeContains(unbox(right), k)
        end
      end
  end
end
function treeInsert(t: PTree, k: Int, v: Int) returns PTree effects [alloc]
  ensures treeContains(result, k)
  return match t
    case Leaf
      Node(left: own(Leaf), key: k, val: v, right: own(Leaf))
    case Node(left, key, val, right)
      if k == key
        Node(left: left, key: key, val: v, right: right)
      else
        if k < key
          Node(left: own(treeInsert(unbox(left), k, v)), key: key, val: val, right: right)
        else
          Node(left: left, key: key, val: val, right: own(treeInsert(unbox(right), k, v)))
        end
      end
  end
end
function demo(n: Int) returns Int effects [alloc]
  let t0 = treeInsert(Leaf, 5, 50)
  let t1 = treeInsert(t0, 2, 20)
  let t2 = treeInsert(t1, 8, 80)
  let t3 = treeInsert(t2, n, 1)
  let t4 = treeInsert(t3, 5, 55)
  var s = treeSize(t4)
  if treeContains(t4, n)
    s = s + 100
  end
  if treeContains(t4, 7)
    s = s + 1000
  end
  return s
end
";

const EXPR: &str = r"choice Expr
  Lit(n: Int)
  Neg(inner: Own<Expr>)
  Add(lhs: Own<Expr>, rhs: Own<Expr>)
end
function eval(e: Expr) returns Int
  return match e
    case Lit(n)
      n
    case Neg(inner)
      wrappingSub(0, eval(unbox(inner)))
    case Add(lhs, rhs)
      wrappingAdd(eval(unbox(lhs)), eval(unbox(rhs)))
  end
end
function constFold(e: Expr) returns Expr effects [alloc]
  ensures eval(result) == eval(e)
  return match e
    case Lit(n)
      Lit(n: n)
    case Neg(inner)
      match constFold(unbox(inner))
        case Lit(n)
          Lit(n: wrappingSub(0, n))
        case Neg(x)
          Neg(inner: own(Neg(inner: x)))
        case Add(a, b)
          Neg(inner: own(Add(lhs: a, rhs: b)))
      end
    case Add(lhs, rhs)
      match constFold(unbox(lhs))
        case Lit(a)
          match constFold(unbox(rhs))
            case Lit(b)
              Lit(n: wrappingAdd(a, b))
            case Neg(x)
              Add(lhs: own(Lit(n: a)), rhs: own(Neg(inner: x)))
            case Add(c, d)
              Add(lhs: own(Lit(n: a)), rhs: own(Add(lhs: c, rhs: d)))
          end
        case Neg(x)
          Add(lhs: own(Neg(inner: x)), rhs: own(constFold(unbox(rhs))))
        case Add(c, d)
          Add(lhs: own(Add(lhs: c, rhs: d)), rhs: own(constFold(unbox(rhs))))
      end
  end
end
function sample(x: Int) returns Int effects [alloc]
  let e = Add(lhs: own(Neg(inner: own(Lit(n: x)))), rhs: own(Add(lhs: own(Lit(n: 7)), rhs: own(Neg(inner: own(Lit(n: 3)))))))
  let f = constFold(e)
  return wrappingAdd(wrappingMul(eval(e), 1000), eval(f))
end
";

/// The `Neg` arm of [`EXPR`]'s `constFold`.
const NEG_ARM: &str = "    case Neg(inner)\n      match constFold(unbox(inner))\n        case Lit(n)\n          Lit(n: wrappingSub(0, n))\n        case Neg(x)\n          Neg(inner: own(Neg(inner: x)))\n        case Add(a, b)\n          Neg(inner: own(Add(lhs: a, rhs: b)))\n      end\n";

/// The planted bug: the `Neg` arm returns the folded inner expression instead of its negation.
const NEG_DROPPED: &str = "    case Neg(inner)\n      constFold(unbox(inner))\n";

/// `source` with exactly one `from` replaced by `to`.
fn planted(source: &str, from: &str, to: &str) -> String {
    assert_eq!(source.matches(from).count(), 1, "bug anchor `{from}` must occur once");
    source.replacen(from, to, 1)
}

/// Runs `sal args...` in `dir` with an isolated `SAL_CACHE_KEY_FILE` (plus `envs`):
/// `(success, stdout + stderr)`.
fn sal_env(dir: &Path, args: &[&str], envs: &[(&str, &Path)]) -> (bool, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
    cmd.current_dir(dir).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).args(args);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run sal");
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

fn sal(dir: &Path, args: &[&str]) -> (bool, String) {
    sal_env(dir, args, &[])
}

/// A lying `z3`: answers `unsat` (proved) to every query of the `sal-prove` worker protocol.
const LIAR_Z3: &str = "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then echo \"Z3 version 4.13.4 - 64 bit\"; exit 0; fi\nwhile IFS= read -r line; do\n  case \"$line\" in\n    \"(echo \\\"\"*) m=${line#(echo \\\"}; echo unsat; echo \"${m%\\\")}\" ;;\n  esac\ndone\n";

/// `sal prove --no-cache --solver z3 <file>` (no `--lean`) against [`LIAR_Z3`]: the SMT stage
/// runs whether or not a real solver is installed, so only the recursion gate stands between
/// a recursive obligation and a bogus `smt1` proof.
fn smt_only(dir: &Path, file: &str) -> String {
    let liar = dir.join("liar-z3");
    std::fs::write(&liar, LIAR_Z3).expect("liar");
    std::fs::set_permissions(&liar, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    let (ok, report) = sal_env(dir, &["prove", "--no-cache", "--solver", "z3", file], &[("SAL_Z3", &liar)]);
    assert!(ok && !report.contains("no SMT solver available") && !report.contains("not found"), "{report}");
    assert!(!report.lines().any(|l| l.starts_with("PROVED") || l.starts_with("REFUTED")), "SMT never decides recursion:\n{report}");
    report
}

fn summary(report: &str) -> &str {
    report.lines().find(|l| l.starts_with("prove: ")).unwrap_or_else(|| panic!("no summary in\n{report}"))
}

/// The verdict line of obligation `id` (`treeSize#s2`).
fn verdict<'r>(report: &'r str, id: &str) -> &'r str {
    report.lines().find(|l| l.split_whitespace().any(|w| w == id)).unwrap_or_else(|| panic!("no verdict for {id} in\n{report}"))
}

fn assert_kernel(report: &str, id: &str, what: &str) {
    let line = verdict(report, id);
    assert!(line.starts_with("PROVED  kernel ") && line.ends_with(what), "{id} must be PROVED kernel: {line}\n{report}");
}

/// `id` is reported `UNKNOWN`: neither proved nor refuted.
fn assert_unknown(report: &str, id: &str) {
    let line = verdict(report, id);
    assert!(line.starts_with("UNKNOWN "), "{id} must stay UNKNOWN: {line}\n{report}");
}

/// `id` is reported `UNKNOWN` because the recursion needs Lean (with an SMT solver present).
fn assert_needs_lean(report: &str, id: &str) {
    assert_unknown(report, id);
    let line = verdict(report, id);
    assert!(line.contains("not SMT-encodable: recursive ADT / recursive function requires Lean"), "{id}: {line}\n{report}");
}

/// The value `sal run <file> <entry> <arg>` printed (`entry([arg]) = value`).
fn run_value(dir: &Path, extra: &[&str], file: &str, entry: &str, arg: &str) -> String {
    let mut args = vec!["run"];
    args.extend_from_slice(extra);
    args.extend_from_slice(&[file, entry, arg]);
    let (ok, out) = sal(dir, &args);
    let prefix = format!("{entry}([{arg}]) = ");
    let value = out.lines().find_map(|l| l.strip_prefix(&prefix)).map(str::to_string);
    assert!(ok, "sal {args:?} failed:\n{out}");
    value.unwrap_or_else(|| panic!("no `{prefix}` line:\n{out}"))
}

/// `sal emit lean` output: valid structural extraction, nothing untrusted.
fn emitted_lean(dir: &Path, file: &str, wanted: &[&str], structural: (&str, usize)) -> String {
    let (ok, out) = sal(dir, &["emit", "lean", "-o", "out.lean", file]);
    assert!(ok, "sal emit lean {file}:\n{out}");
    let lean = std::fs::read_to_string(dir.join("out.lean")).expect("emitted lean");
    for needle in wanted {
        assert!(lean.contains(needle), "{file}: missing `{needle}`");
    }
    let by = format!("termination_by structural {}\n", structural.0);
    assert_eq!(lean.matches(&by).count(), structural.1, "{file}: `{by}` count");
    assert!(lean.contains(&format!("induction {} <;>", structural.0)), "{file}: no induction proof");
    for banned in ["sorry", "partial def", "unsafe def", "native_decide", "decreasing_by", "admit", "\naxiom "] {
        assert!(!lean.contains(banned), "{file}: emitted Lean contains `{banned}`");
    }
    lean
}

/// `sal emit lean --prove` (live Lean 4.36 kernel): `theorems` proved, standard axioms only.
fn lean_proves(dir: &Path, file: &str, extra: &[&str], theorems: usize) -> String {
    let mut args = vec!["emit", "lean", "--prove"];
    args.extend_from_slice(extra);
    args.extend_from_slice(&["-o", "proved.lean", file]);
    let (ok, out) = sal(dir, &args);
    assert!(ok && out.contains(&format!("proved {theorems} theorem(s) with lean (kernel mode)")), "{file}\n{out}");
    let axioms = out.lines().find_map(|l| l.strip_prefix("axioms:")).unwrap_or_default();
    assert!(axioms.split([',', ' ']).filter(|a| !a.is_empty()).all(|a| ["propext", "Quot.sound", "Classical.choice"].contains(&a)), "non-standard axioms:\n{out}");
    out
}

/// `sal emit lean --prove` fails, and the kernel rejects theorem `thm`.
fn lean_rejects(dir: &Path, file: &str, thm: &str) {
    let (ok, out) = sal(dir, &["emit", "lean", "--prove", "-o", "rejected.lean", file]);
    assert!(!ok && out.contains("lean rejected the extraction"), "{file}: the kernel must reject the planted bug\n{out}");
    assert!(out.lines().any(|l| l.starts_with("theorem `") && l.contains(&format!("«$SalProof».{thm}`"))), "{file}: {thm} not rejected\n{out}");
}

#[test]
fn ptree_extracts_proves_in_the_kernel_and_runs() {
    let dir = TempDir::new("fir33_ptree");
    dir.write("ptree.sal", PTREE);
    let p = dir.path();
    let lean = emitted_lean(p, "ptree.sal", &[
        "inductive PTree where\n  | Leaf\n  | Node (left : PTree) (key : Int64) (val : Int64) (right : PTree)\n  deriving Repr, DecidableEq, BEq\n",
        "theorem «$SalProof».treeSize.ensures_0_holds",
        "theorem «$SalProof».treeInsert.ensures_0_holds",
        "SalRt.holds (_root_.Ptree.treeInsert t k v) (fun «$r» => _root_.Ptree.treeInsert.ensures_0 t k v «$r»)",
    ], ("t", 3));
    assert!(lean.contains("def treeInsert.ensures_0 (t : _root_.Ptree.PTree) (k : Int64) (v : Int64) (result : _root_.Ptree.PTree)"));
    let smt = smt_only(p, "ptree.sal");
    for id in ["treeSize#s0", "treeSize#s1", "treeSize#s2", "treeInsert#s0", "demo#s0", "demo#s1"] {
        assert_needs_lean(&smt, id);
    }
    assert!(summary(&smt).contains("6 obligations: 0 proved (none), 0 refuted, 6 unknown"), "{smt}");
    for (n, want) in [("3", "104"), ("5", "103"), ("7", "1104")] {
        assert_eq!(run_value(p, &[], "ptree.sal", "demo", n), want, "demo({n}) on the Cranelift JIT");
    }
    if !lean_available() {
        eprintln!("skipping the Lean stage: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let out = lean_proves(p, "ptree.sal", &["--allow-unproved"], 3);
    assert!(out.contains("unproved obligations: 2 («$SalProof».treeSize.noFault_obligation, «$SalProof».demo.noFault_obligation)"), "{out}");
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "ptree.sal"]);
    assert!(ok, "{report}");
    assert_kernel(&report, "treeSize#s2", "ensures clause 0");
    assert_kernel(&report, "treeInsert#s0", "ensures clause 0");
    for id in ["treeSize#s0", "treeSize#s1", "demo#s0", "demo#s1"] {
        assert_unknown(&report, id);
    }
    assert!(summary(&report).contains("6 obligations: 2 proved (2 kernel), 0 refuted, 4 unknown"), "{report}");
    assert!(report.contains("note: lean kernel proved 3 theorem(s)"), "{report}");
}

#[test]
fn expr_const_fold_preserves_eval_in_the_kernel_and_smt_fails_closed() {
    let dir = TempDir::new("fir33_expr");
    dir.write("expr.sal", EXPR);
    let p = dir.path();
    let lean = emitted_lean(p, "expr.sal", &[
        "inductive Expr where\n  | Lit (n : Int64)\n  | Neg (inner : Expr)\n  | Add (lhs : Expr) (rhs : Expr)\n  deriving Repr, DecidableEq, BEq\n",
        "def eval (e : _root_.Expr.Expr) : Except SalRt.SalFault Int64 :=",
        "SalRt.bind (eval «$v3» : Except SalRt.SalFault Int64)",
        "theorem «$SalProof».constFold.noFault (e : _root_.Expr.Expr) :\n    ∀ «$e», _root_.Expr.constFold e ≠ .error «$e» := by",
        "theorem «$SalProof».constFold.ensures_0_holds (e : _root_.Expr.Expr) :",
    ], ("e", 2));
    assert!(lean.contains("SalRt.bind (_root_.Expr.eval result : Except SalRt.SalFault Int64) fun «$v3» =>\n  SalRt.bind (_root_.Expr.eval e"), "eval(result) == eval(e)");
    let smt = smt_only(p, "expr.sal");
    assert_needs_lean(&smt, "constFold#s0");
    dir.write("control.sal", "function inc(x: Int) returns Int\n  requires x >= 0 and x < 1000\n  ensures result == x + 2\n  return x + 1\nend\n");
    let liar = p.join("liar-z3");
    let (_, control) = sal_env(p, &["prove", "--no-cache", "--solver", "z3", "control.sal"], &[("SAL_Z3", &liar)]);
    assert!(verdict(&control, "inc#s2").starts_with("PROVED  smt1 "), "the liar is live (it 'proves' a false ensures):\n{control}");
    assert!(summary(&smt).contains("1 obligations: 0 proved (none), 0 refuted, 1 unknown"), "{smt}");
    assert_eq!(run_value(p, &[], "expr.sal", "sample", "10"), "-6006", "(-10 + (7 - 3)) * 1000 + fold");
    if !lean_available() {
        eprintln!("skipping the Lean stage: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    lean_proves(p, "expr.sal", &[], 2);
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "expr.sal"]);
    assert!(ok, "{report}");
    assert_kernel(&report, "constFold#s0", "ensures clause 0");
    assert!(summary(&report).contains("1 obligations: 1 proved (1 kernel), 0 refuted, 0 unknown"), "{report}");
    assert!(report.contains("note: lean kernel proved 2 theorem(s)"), "constFold.noFault + ensures:\n{report}");
    let (ok, json) = sal(p, &["prove", "--lean", "--no-cache", "--json", "expr.sal"]);
    assert!(ok && json.contains(r#"{"obligation":"constFold#s0","owner":"constFold","site":0,"kind":"Ensures","status":"proved","trust":"kernel","cached":false}"#), "{json}");
}

#[test]
fn planted_bugs_are_never_certified() {
    let dir = TempDir::new("fir33_bugs");
    dir.write("bad_fold.sal", &planted(EXPR, NEG_ARM, NEG_DROPPED));
    dir.write("bad_size.sal", &planted(PTREE, "  ensures result >= 0\n", "  ensures result >= 1\n"));
    let p = dir.path();
    let (ok, out) = sal(p, &["run", "bad_fold.sal", "sample", "10"]);
    assert!(!ok && out.contains("contract violated"), "the runtime check catches the dropped `Neg`:\n{out}");
    let (ok, out) = sal(p, &["run", "bad_size.sal", "demo", "3"]);
    assert!(!ok && out.contains("contract violated"), "`treeSize(Leaf) == 0` breaks `result >= 1`:\n{out}");
    if !lean_available() {
        eprintln!("skipping the Lean stage: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "bad_fold.sal"]);
    assert!(ok, "unknown obligations are reported, not fatal:\n{report}");
    assert_unknown(&report, "constFold#s0");
    assert!(summary(&report).contains("1 obligations: 0 proved (none)"), "{report}");
    lean_rejects(p, "bad_fold.sal", "constFold.ensures_0_holds");
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "bad_size.sal"]);
    assert!(ok, "{report}");
    assert_unknown(&report, "treeSize#s2");
    assert_kernel(&report, "treeInsert#s0", "ensures clause 0");
    assert!(summary(&report).contains("6 obligations: 1 proved (1 kernel), 0 refuted, 5 unknown"), "{report}");
    lean_rejects(p, "bad_size.sal", "treeSize.ensures_0_holds");
}

/// P0 (Neon Wave 3B-Seq / 5A): Lean extraction emits a `__sal_eq_*` call as derived structural
/// equality (`decide (a = b)`), so this user function returning `false` once made `sal prove
/// --lean` report `useEvil`'s false `ensures result` `PROVED kernel`.
const EVIL_EQ: &str = "function __sal_eq_evil(a: Int, b: Int) returns Bool\n  return false\nend\nfunction useEvil(x: Int) returns Bool\n  ensures result\n  return __sal_eq_evil(x, x)\nend\n";

#[test]
fn user_sal_eq_function_is_never_certified_as_structural_equality() {
    let dir = TempDir::new("fir33_evil_eq");
    dir.write("evil.sal", EVIL_EQ);
    let p = dir.path();
    let (ok, out) = sal(p, &["run", "evil.sal", "useEvil", "3"]);
    assert!(!ok && out.contains("contract violated"), "the runtime refutes `ensures result`:\n{out}");
    let refused = |ok: bool, report: &str| !ok && report.contains("`__sal_eq_*`") && !report.lines().any(|l| l.starts_with("PROVED"));
    let liar = p.join("liar-z3");
    std::fs::write(&liar, LIAR_Z3).expect("liar");
    std::fs::set_permissions(&liar, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    let (ok, smt) = sal_env(p, &["prove", "--no-cache", "--solver", "z3", "evil.sal"], &[("SAL_Z3", &liar)]);
    assert!(refused(ok, &smt), "not even a lying solver certifies `useEvil`:\n{smt}");
    let (ok, lean) = sal(p, &["emit", "lean", "-o", "evil.lean", "evil.sal"]);
    assert!(refused(ok, &lean), "no extraction trusts the name:\n{lean}");
    if !lean_available() {
        eprintln!("skipping the Lean stage: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "evil.sal"]);
    assert!(refused(ok, &report), "`useEvil` must never be `PROVED kernel`:\n{report}");
}

/// Runs `expr.wasm` (+ its `.mjs` loader) under node: `sample(x)` for every `x`.
fn wasm_samples(dir: &Path, xs: &[&str]) -> Vec<String> {
    let calls: Vec<String> = xs.iter().map(|x| format!("console.log(String(s.sample({x}n)));")).collect();
    let runner = format!(
        "import fs from 'node:fs';\nimport {{ instantiateSal }} from 'file://{}';\nconst s = await instantiateSal(fs.readFileSync('{}'));\n{}\n",
        dir.join("expr.wasm.mjs").display(), dir.join("expr.wasm").display(), calls.join("\n"),
    );
    std::fs::write(dir.join("run.mjs"), runner).expect("runner");
    let out = Command::new("node").arg(dir.join("run.mjs")).output().expect("run node");
    assert!(out.status.success(), "node: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).lines().map(str::to_string).collect()
}

#[test]
fn emitted_facts_drive_run_and_wasm_with_identical_results() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = TempDir::new("fir33_facts");
    dir.write("expr.sal", EXPR);
    dir.write("ptree.sal", PTREE);
    dir.write("bad_fold.sal", &planted(EXPR, NEG_ARM, NEG_DROPPED));
    let p = dir.path();
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "--emit-facts", "expr.facts", "expr.sal"]);
    assert!(ok && report.contains("note: wrote HMAC-signed facts for 3 function(s) to expr.facts"), "{report}");
    assert_kernel(&report, "constFold#s0", "ensures clause 0");
    let facts = std::fs::read_to_string(p.join("expr.facts")).expect("facts");
    assert!(facts.starts_with("sal-proved-facts/1\nfn constFold ") && facts.contains("\nsite 0 certified\n") && facts.contains("\nmac "), "{facts}");
    let xs = ["10", "0", "3", "4611686018427387904"];
    let plain: Vec<String> = xs.iter().map(|x| run_value(p, &[], "expr.sal", "sample", x)).collect();
    let proved: Vec<String> = xs.iter().map(|x| run_value(p, &["--proofs", "expr.facts"], "expr.sal", "sample", x)).collect();
    assert_eq!(plain, proved, "`sal run --proofs` must be bit-identical to plain `sal run`");
    assert_eq!(plain[0], "-6006");
    let (_, elided) = sal(p, &["run", "--proofs", "expr.facts", "expr.sal", "sample", "10"]);
    assert!(elided.contains("proved contract checks elided: constFold ensures 0"), "{elided}");
    let (ok, built) = sal(p, &["build", "--target", "wasm", "--proofs", "expr.facts", "-o", "expr.wasm", "expr.sal"]);
    assert!(ok && built.contains("proved contract checks elided: constFold ensures 0"), "{built}");
    if node_available() {
        assert_eq!(wasm_samples(p, &xs), plain, "WASM `--proofs` build must match the JIT");
    }
    let (ok, stale) = sal(p, &["run", "--proofs", "expr.facts", "bad_fold.sal", "sample", "10"]);
    assert!(!ok && stale.contains("`constFold`: FIR hash mismatch (stale facts), nothing elided") && stale.contains("contract violated"), "{stale}");
    let (ok, report) = sal(p, &["prove", "--lean", "--no-cache", "--emit-facts", "ptree.facts", "ptree.sal"]);
    assert!(ok && report.contains("HMAC-signed facts"), "{report}");
    for n in ["3", "5", "7"] {
        assert_eq!(run_value(p, &["--proofs", "ptree.facts"], "ptree.sal", "demo", n), run_value(p, &[], "ptree.sal", "demo", n), "demo({n})");
    }
}
