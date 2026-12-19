//! FIR 3.3 recursive ADTs in `sal emit lean` (Wave 5A-2). The modules are built directly in the
//! shape the copy-on-write `Own<T>` erasure lowers to: a variant field names its recursive
//! choice directly. A persistent search tree (`PTree`) and a compiler AST pass (`Expr`) extract
//! as Lean 4 `inductive`s with structurally recursive `def`s, and a live Lean 4.36 run proves
//! their contracts by induction with the standard axioms only (`size >= 1`, `height >= 0`,
//! `contains(insert(t, k, v), k)`, `nodeCount >= 1`, `eval(constFold(e)) == eval(e)`). A
//! planted off-by-one `size` and a `constFold` that drops `Neg` are rejected by Lean. Mutual
//! groups extract as `mutual` blocks, and unsupported recursion fails closed.

#[path = "../../sal-prove/tests/common/missing_tools.rs"]
mod missing_tools;

use sal_core::numeric::IntWidth;
use sal_emit::{LeanEmitOptions, LeanEmitted, emit_lean};
use sal_mir::fir::{FaultKind, FirArm, FirBind, FirChoice, FirClause, FirCmp, FirExpr, FirFn, FirLit, FirModule, FirParam, FirPattern, FirPrim, FirType, FirVar, FirVariant};
use sal_mir::fir::{ObligationSite, SiteId, SiteKind, SitePart};
use sal_mir::mir::WrapOp;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

const W: IntWidth = IntWidth::Int64;

fn int() -> FirType {
    FirType::Int(W)
}

fn ty(n: &str) -> FirType {
    FirType::Choice(n.to_string())
}

fn bd(var: u32, t: FirType, hint: &str) -> FirBind {
    FirBind { var: FirVar(var), ty: t, hint: hint.to_string() }
}

fn var(n: u32) -> FirExpr {
    FirExpr::Var(FirVar(n))
}

fn lit(i: i128) -> FirExpr {
    FirExpr::Lit(FirLit::Int(i, W))
}

fn bool_lit(b: bool) -> FirExpr {
    FirExpr::Lit(FirLit::Bool(b))
}

fn prim(op: FirPrim, args: Vec<FirExpr>) -> FirExpr {
    FirExpr::Prim { op, args }
}

fn cmp(op: FirCmp, a: FirExpr, b: FirExpr) -> FirExpr {
    prim(FirPrim::Cmp(op, Some(W)), vec![a, b])
}

fn call(f: &str, args: Vec<FirExpr>) -> FirExpr {
    FirExpr::Call { callee: f.to_string(), args }
}

fn let1(b: FirBind, value: FirExpr, body: FirExpr) -> FirExpr {
    FirExpr::Let { binds: vec![b], value: Box::new(value), body: Box::new(body) }
}

fn ite(c: FirExpr, t: FirExpr, e: FirExpr) -> FirExpr {
    FirExpr::Ite { cond: Box::new(c), then_e: Box::new(t), else_e: Box::new(e) }
}

/// `out := a + b` checked at `site` (`AddOk`, else an overflow fault), then `body`.
fn add_ok(site: u32, a: FirExpr, b: FirExpr, out: u32, body: FirExpr) -> FirExpr {
    let cond = prim(FirPrim::AddOk(W), vec![a.clone(), b.clone()]);
    let then = let1(bd(out, int(), ""), prim(FirPrim::Add(W), vec![a, b]), body);
    FirExpr::Check { site: SiteId(site), cond: Box::new(cond), fault: FaultKind::Overflow, then: Box::new(then) }
}

fn arm(name: &str, tag: i64, binds: Vec<(&str, FirBind)>, body: FirExpr) -> FirArm {
    let binds = binds.into_iter().map(|(f, b)| (f.to_string(), b)).collect();
    FirArm { pattern: FirPattern::Variant { name: name.to_string(), tag, binds }, body }
}

fn wild(body: FirExpr) -> FirArm {
    FirArm { pattern: FirPattern::Wildcard, body }
}

fn case(s: FirExpr, arms: Vec<FirArm>) -> FirExpr {
    FirExpr::Match { scrutinee: Box::new(s), arms }
}

fn ctor(t: &str, v: &str, tag: i64, fields: Vec<(&str, FirExpr)>) -> FirExpr {
    let fields = fields.into_iter().map(|(f, x)| (f.to_string(), x)).collect();
    FirExpr::Ctor { ty: ty(t), variant: Some((v.to_string(), tag)), fields }
}

/// Variants in tag order.
fn choice(name: &str, variants: Vec<(&str, Vec<(&str, FirType)>)>) -> FirChoice {
    let variants = variants.into_iter().zip(0..).map(|((n, fs), tag)| FirVariant {
        name: n.to_string(), tag, fields: fs.into_iter().map(|(f, t)| (f.to_string(), t)).collect(),
    });
    FirChoice { name: name.to_string(), variants: variants.collect() }
}

/// A branch join as lowering emits it: a `Default` temporary, then the value, then return.
fn joined(ret: &FirType, tmp: u32, value: FirExpr) -> FirExpr {
    let r = tmp + 1;
    let1(bd(tmp, ret.clone(), ""), FirExpr::Default(ret.clone()), let1(bd(r, ret.clone(), ""), value, FirExpr::Ret(Box::new(var(r)))))
}

/// A function whose `ensures` clause 0 (if any) is `ensures` over `params ++ [result]`.
fn func(name: &str, params: Vec<FirBind>, ret: FirType, body: FirExpr, adds: &[u32], ensures: Option<(Vec<FirBind>, FirExpr)>) -> FirFn {
    let mut sites: Vec<ObligationSite> = adds.iter().map(|&s| ObligationSite { id: SiteId(s), kind: SiteKind::AddOverflow, part: SitePart::Body, callee: None, span: None }).collect();
    let ensures: Vec<FirClause> = ensures.into_iter().map(|(cp, cb)| {
        sites.push(ObligationSite { id: SiteId(90), kind: SiteKind::Ensures, part: SitePart::Ensures(0), callee: None, span: None });
        FirClause { index: 0, site: Some(SiteId(90)), params: cp, body: cb }
    }).collect();
    let params = params.into_iter().map(|bind| FirParam { bind, edit: false }).collect();
    FirFn { name: name.to_string(), params, ret, requires: Vec::new(), ensures, body, sites, has_target_overrides: false }
}

fn module(choices: Vec<FirChoice>, functions: Vec<FirFn>) -> FirModule {
    FirModule { choices: choices.into_iter().map(|c| (c.name.clone(), c)).collect(), functions, ..FirModule::default() }
}

/// `PTree`: `size` (`>= 1`; `leaf` is the planted off-by-one), `height` (`>= 0`), `contains`
/// and `insert` (`contains(insert(t, k, v), k)`), all with checked arithmetic.
fn ptree(leaf: i128) -> FirModule {
    let node = || vec![("left", bd(1, ty("PTree"), "")), ("key", bd(2, int(), "")), ("val", bd(3, int(), "")), ("right", bd(4, ty("PTree"), ""))];
    let size = case(var(0), vec![arm("Leaf", 0, vec![], lit(leaf)), arm("Node", 1, node(), let1(bd(5, int(), ""), call("size", vec![var(1)]),
        let1(bd(6, int(), ""), call("size", vec![var(4)]), add_ok(1, var(5), var(6), 7, add_ok(2, var(7), lit(1), 8, var(8))))))]);
    let height = case(var(0), vec![arm("Leaf", 0, vec![], lit(0)), arm("Node", 1, node(), let1(bd(5, int(), ""), call("height", vec![var(1)]),
        let1(bd(6, int(), ""), call("height", vec![var(4)]), let1(bd(7, int(), ""), ite(cmp(FirCmp::Lt, var(5), var(6)), var(6), var(5)),
            add_ok(3, var(7), lit(1), 8, var(8))))))]);
    let kn = || vec![("left", bd(2, ty("PTree"), "")), ("key", bd(3, int(), "")), ("val", bd(4, int(), "")), ("right", bd(5, ty("PTree"), ""))];
    let contains = case(var(0), vec![arm("Leaf", 0, vec![], bool_lit(false)), arm("Node", 1, kn(), ite(cmp(FirCmp::Eq, var(1), var(3)), bool_lit(true),
        ite(cmp(FirCmp::Lt, var(1), var(3)), call("contains", vec![var(2), var(1)]), call("contains", vec![var(5), var(1)]))))]);
    let leaf_ = || ctor("PTree", "Leaf", 0, vec![]);
    let mk = |l: FirExpr, k: FirExpr, v: FirExpr, r: FirExpr| ctor("PTree", "Node", 1, vec![("left", l), ("key", k), ("val", v), ("right", r)]);
    let ins = vec![("left", bd(3, ty("PTree"), "")), ("key", bd(4, int(), "")), ("val", bd(5, int(), "")), ("right", bd(6, ty("PTree"), ""))];
    let insert = joined(&ty("PTree"), 20, case(var(0), vec![arm("Leaf", 0, vec![], mk(leaf_(), var(1), var(2), leaf_())), arm("Node", 1, ins,
        ite(cmp(FirCmp::Eq, var(1), var(4)), mk(var(3), var(1), var(2), var(6)), ite(cmp(FirCmp::Lt, var(1), var(4)),
            let1(bd(7, ty("PTree"), ""), call("insert", vec![var(3), var(1), var(2)]), mk(var(7), var(4), var(5), var(6))),
            let1(bd(8, ty("PTree"), ""), call("insert", vec![var(6), var(1), var(2)]), mk(var(3), var(4), var(5), var(8))))))]));
    let t = || bd(0, ty("PTree"), "t");
    let at_least = |n| Some((vec![bd(40, ty("PTree"), "t"), bd(41, int(), "result")], cmp(FirCmp::Ge, var(41), lit(n))));
    let kv = || vec![t(), bd(1, int(), "k"), bd(2, int(), "v")];
    let ins_post = vec![bd(40, ty("PTree"), "t"), bd(41, int(), "k"), bd(42, int(), "v"), bd(43, ty("PTree"), "result")];
    let tree = choice("PTree", vec![("Leaf", vec![]), ("Node", vec![("left", ty("PTree")), ("key", int()), ("val", int()), ("right", ty("PTree"))])]);
    module(vec![tree], vec![
        func("size", vec![t()], int(), FirExpr::Ret(Box::new(size)), &[1, 2], at_least(1)),
        func("height", vec![t()], int(), FirExpr::Ret(Box::new(height)), &[3], at_least(0)),
        func("contains", vec![t(), bd(1, int(), "k")], FirType::Bool, FirExpr::Ret(Box::new(contains)), &[], None),
        func("insert", kv(), ty("PTree"), insert, &[], Some((ins_post, call("contains", vec![var(43), var(41)])))),
    ])
}

/// `Expr`: wrapping `eval`, checked `nodeCount` (`>= 1`) and `constFold` (`eval` preserved;
/// `drop_neg` plants the bug that folds `Neg(e)` to `e`).
fn expr(drop_neg: bool) -> FirModule {
    let lit_arm = |body| arm("Lit", 0, vec![("v", bd(1, int(), ""))], body);
    let neg_arm = |body| arm("Neg", 1, vec![("e", bd(2, ty("Expr"), ""))], body);
    let add_arm = |body| arm("Add", 2, vec![("a", bd(3, ty("Expr"), "")), ("b", bd(4, ty("Expr"), ""))], body);
    let rec2 = |f: &str, x: u32, y: u32, body| let1(bd(x, int(), ""), call(f, vec![var(3)]), let1(bd(y, int(), ""), call(f, vec![var(4)]), body));
    let eval = case(var(0), vec![lit_arm(var(1)),
        neg_arm(let1(bd(5, int(), ""), call("eval", vec![var(2)]), prim(FirPrim::Wrap(WrapOp::Sub, W), vec![lit(0), var(5)]))),
        add_arm(rec2("eval", 6, 7, prim(FirPrim::Wrap(WrapOp::Add, W), vec![var(6), var(7)])))]);
    let count = case(var(0), vec![lit_arm(lit(1)),
        neg_arm(let1(bd(5, int(), ""), call("nodeCount", vec![var(2)]), add_ok(1, var(5), lit(1), 6, var(6)))),
        add_arm(rec2("nodeCount", 7, 8, add_ok(2, var(7), var(8), 9, add_ok(3, var(9), lit(1), 10, var(10)))))]);
    let lit_of = |x| ctor("Expr", "Lit", 0, vec![("v", x)]);
    let folded_neg = case(var(5), vec![arm("Lit", 0, vec![("v", bd(11, int(), ""))], lit_of(prim(FirPrim::Wrap(WrapOp::Sub, W), vec![lit(0), var(11)]))),
        wild(ctor("Expr", "Neg", 1, vec![("e", var(5))]))]);
    let add_of = || ctor("Expr", "Add", 2, vec![("a", var(6)), ("b", var(7))]);
    let folded_add = case(var(6), vec![arm("Lit", 0, vec![("v", bd(12, int(), ""))], case(var(7), vec![
        arm("Lit", 0, vec![("v", bd(13, int(), ""))], lit_of(prim(FirPrim::Wrap(WrapOp::Add, W), vec![var(12), var(13)]))), wild(add_of())])),
        wild(add_of())]);
    let rec_e = |x: u32, src: u32| (bd(x, ty("Expr"), ""), call("constFold", vec![var(src)]));
    let (b5, c5) = rec_e(5, 2);
    let neg = let1(b5, c5, if drop_neg { var(5) } else { folded_neg });
    let (b6, c6) = rec_e(6, 3);
    let (b7, c7) = rec_e(7, 4);
    let fold = joined(&ty("Expr"), 20, case(var(0), vec![lit_arm(lit_of(var(1))), neg_arm(neg), add_arm(let1(b6, c6, let1(b7, c7, folded_add)))]));
    let e = || bd(0, ty("Expr"), "e");
    let sound = let1(bd(42, int(), ""), call("eval", vec![var(41)]), let1(bd(43, int(), ""), call("eval", vec![var(40)]), cmp(FirCmp::Eq, var(42), var(43))));
    let ast = choice("Expr", vec![("Lit", vec![("v", int())]), ("Neg", vec![("e", ty("Expr"))]), ("Add", vec![("a", ty("Expr")), ("b", ty("Expr"))])]);
    module(vec![ast], vec![
        func("eval", vec![e()], int(), FirExpr::Ret(Box::new(eval)), &[], None),
        func("nodeCount", vec![e()], int(), FirExpr::Ret(Box::new(count)), &[1, 2, 3],
            Some((vec![bd(40, ty("Expr"), "e"), bd(41, int(), "result")], cmp(FirCmp::Ge, var(41), lit(1))))),
        func("constFold", vec![e()], ty("Expr"), fold, &[], Some((vec![bd(40, ty("Expr"), "e"), bd(41, ty("Expr"), "result")], sound))),
    ])
}

fn emit(fir: &FirModule, unproved: &[&str], allow_unproved: bool) -> LeanEmitted {
    let unproved: BTreeSet<String> = unproved.iter().map(|t| format!("«$SalProof».{t}.noFault")).collect();
    let opts = LeanEmitOptions { namespace: "T".into(), source: "fir33.sal".into(), unproved, allow_unproved, axiom_check: true, ..LeanEmitOptions::default() };
    emit_lean(fir, &opts).unwrap_or_else(|e| panic!("emit lean failed: {e}"))
}

/// The module-specific part of an emitted file (after the inlined `SalRt` prelude).
fn generated(out: &LeanEmitted) -> &str {
    out.source.split_once("namespace T\n").map_or("", |(_, rest)| rest)
}

/// `lean` pinned to v4.36 (`SAL_LEAN` overrides), or `None` when no toolchain is installed.
fn lean_command() -> Option<Command> {
    if let Ok(path) = std::env::var("SAL_LEAN") {
        return Some(Command::new(path));
    }
    let elan = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan/bin/lean"))?;
    let mut cmd = Command::new(elan.exists().then_some(elan)?);
    cmd.arg("+leanprover/lean4:v4.36.0");
    Some(cmd)
}

/// Runs Lean on `out`: `(accepted, output)`. A missing toolchain fails closed (panics) unless
/// `SAL_ALLOW_MISSING_TOOLS` allows skipping `lean`, in which case `None`.
fn lean_run(name: &str, out: &LeanEmitted) -> Option<(bool, String)> {
    let mut cmd = missing_tools::require_found("lean", "SAL_LEAN", lean_command())?;
    let dir = std::env::temp_dir().join(format!("sal_fir33_{}_{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let file = dir.join(format!("{name}.lean"));
    std::fs::write(&file, &out.source).expect("write lean");
    let run = cmd.arg(&file).output().expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    Some((run.status.success(), format!("{}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr))))
}

/// Lean accepts `out`, proves every theorem with the standard axioms only, and proves `wanted`.
fn assert_proved(name: &str, out: &LeanEmitted, wanted: &[&str]) {
    for w in wanted {
        assert!(out.theorems.iter().any(|t| t == &format!("«$SalProof».{w}")), "no theorem {w}: {:?}", out.theorems);
    }
    let Some((ok, text)) = lean_run(name, out) else {
        return;
    };
    assert!(ok && !text.contains("error"), "lean rejected {name}:\n{text}");
    for t in &out.theorems {
        let line = text.lines().find(|l| l.starts_with(&format!("'T.{t}'"))).unwrap_or_else(|| panic!("no axioms line for {t}:\n{text}"));
        let std_only = line.contains("does not depend on any axioms")
            || line.split_once('[').is_some_and(|(_, axs)| axs.trim_end_matches(']').split(", ").all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a.trim())));
        assert!(std_only, "non-standard axioms: {line}");
    }
}

/// Lean rejects `out`, with an error inside theorem `thm`.
fn assert_refuted(name: &str, out: &LeanEmitted, thm: &str) {
    let idx = out.theorems.iter().position(|t| t == &format!("«$SalProof».{thm}")).unwrap_or_else(|| panic!("no theorem {thm}"));
    let (first, last) = out.theorem_lines[idx];
    let Some((ok, text)) = lean_run(name, out) else { return };
    let in_thm = |l: &str| l.split(':').nth(1).and_then(|n| n.parse::<usize>().ok()).is_some_and(|n| (first..=last).contains(&n));
    assert!(!ok && text.lines().any(|l| l.contains(": error") && in_thm(l)), "planted bug in {thm} not refuted:\n{text}");
}

fn assert_trusted(g: &str) {
    for banned in ["sorry", "partial ", "unsafe", "native_decide", "bv_decide", "decreasing_by", "admit", "axiom "] {
        assert!(!g.contains(banned), "emitted Lean contains `{banned}`:\n{g}");
    }
}

#[test]
fn ptree_extracts_inductive_and_structural_defs() {
    let out = emit(&ptree(1), &["size", "height"], false);
    let g = generated(&out);
    for needle in [
        "inductive PTree where\n  | Leaf\n  | Node (left : PTree) (key : Int64) (val : Int64) (right : PTree)\n  deriving Repr, DecidableEq, BEq\n",
        "instance : Inhabited _root_.T.PTree := ⟨_root_.T.PTree.Leaf⟩",
        "SalRt.bind (size «$v1» : Except SalRt.SalFault Int64) fun «$v5» =>",
        "termination_by structural t\n",
        "def insert.ensures_0 (t : _root_.T.PTree) (k : Int64) (v : Int64) (result : _root_.T.PTree) : Except SalRt.SalFault Bool :=",
        "def «$SalProof».size.noFault_obligation : Prop :=",
        "induction t <;>",
    ] {
        assert!(g.contains(needle), "missing `{needle}` in:\n{g}");
    }
    assert_eq!(g.matches("termination_by structural t").count(), 4, "{g}");
    assert_trusted(g);
}

#[test]
fn ptree_contracts_kernel_prove_by_induction() {
    let out = emit(&ptree(1), &["size", "height"], false);
    assert_proved("ptree", &out, &["size.ensures_0_holds", "height.ensures_0_holds", "insert.noFault", "insert.ensures_0_holds"]);
}

#[test]
fn expr_pass_kernel_proves_eval_preservation() {
    let out = emit(&expr(false), &["nodeCount"], false);
    assert_trusted(generated(&out));
    assert_proved("expr", &out, &["nodeCount.ensures_0_holds", "constFold.noFault", "constFold.ensures_0_holds"]);
}

#[test]
fn planted_bugs_are_rejected_by_lean() {
    assert_refuted("bad_size", &emit(&ptree(0), &["size", "height"], false), "size.ensures_0_holds");
    assert_refuted("bad_fold", &emit(&expr(true), &["nodeCount"], false), "constFold.ensures_0_holds");
}

#[test]
fn mutual_groups_extract_and_unsupported_recursion_fails_closed() {
    let mexpr = choice("MExpr", vec![("MLit", vec![("v", int())]), ("MBlk", vec![("s", ty("MStmt"))])]);
    let mstmt = choice("MStmt", vec![("MRet", vec![("e", ty("MExpr"))]), ("MSeq", vec![("a", ty("MStmt")), ("b", ty("MStmt"))])]);
    let lit_of = case(var(0), vec![arm("MLit", 0, vec![("v", bd(1, int(), ""))], var(1)), wild(lit(0))]);
    let fir = module(vec![mexpr, mstmt], vec![func("litOf", vec![bd(0, ty("MExpr"), "e")], int(), FirExpr::Ret(Box::new(lit_of)), &[], None)]);
    let out = emit(&fir, &[], true);
    let g = generated(&out);
    assert!(g.contains("mutual\ninductive MExpr where\n  | MLit (v : Int64)\n  | MBlk (s : MStmt)\ninductive MStmt where\n"), "{g}");
    assert!(g.contains("end\nderiving instance Repr, DecidableEq, BEq for _root_.T.MExpr, _root_.T.MStmt\n"), "{g}");
    assert!(g.contains("instance : Inhabited _root_.T.MStmt := ⟨_root_.T.MStmt.MRet (_root_.Inhabited.default : _root_.T.MExpr)⟩"), "{g}");
    if let Some((ok, text)) = lean_run("mutual", &out) {
        assert!(ok, "lean rejected the mutual group:\n{text}");
    }
    let fails = |fir: FirModule, needle: &str| {
        let opts = LeanEmitOptions { namespace: "T".into(), ..LeanEmitOptions::default() };
        let err = emit_lean(&fir, &opts).err().map(|e| e.to_string()).unwrap_or_default();
        assert!(err.contains(needle), "expected `{needle}`, got `{err}`");
    };
    let down = ite(cmp(FirCmp::Eq, var(0), lit(0)), lit(0), call("countdown", vec![prim(FirPrim::Wrap(WrapOp::Sub, W), vec![var(0), lit(1)])]));
    fails(module(vec![], vec![func("countdown", vec![bd(0, int(), "n")], int(), down, &[], None)]), "recursive function `countdown`");
    let nested = choice("OT", vec![("Leaf", vec![]), ("Node", vec![("kids", FirType::Array(Box::new(ty("OT")), 2))])]);
    fails(module(vec![nested], vec![]), "nested in a container");
    let endless = choice("Inf", vec![("More", vec![("next", ty("Inf"))])]);
    fails(module(vec![endless], vec![]), "without a non-recursive variant");
    let wrap0 = choice("Bad", vec![("Wrap", vec![("inner", ty("Bad"))]), ("Stop", vec![])]);
    fails(module(vec![wrap0], vec![func("zero", vec![], ty("Bad"), FirExpr::Default(ty("Bad")), &[], None)]), "tag-0 variant recurses");
    let alias = let1(bd(1, ty("PTree"), ""), var(0), case(var(1), vec![arm("Leaf", 0, vec![], lit(0)),
        arm("Node", 1, vec![("left", bd(2, ty("PTree"), ""))], call("depth", vec![var(2)]))]));
    let tree = choice("PTree", vec![("Leaf", vec![]), ("Node", vec![("left", ty("PTree"))])]);
    fails(module(vec![tree], vec![func("depth", vec![bd(0, ty("PTree"), "t")], int(), alias, &[], None)]), "recursive function `depth`");
}

/// The same pipeline from SAL source: `FIR` 3.3 erases `Own<T>`, and the lowered recursive choice
/// and structural recursion extract and prove; recursion through a helper fails closed.
#[test]
fn lowered_sal_source_extracts_and_proves() {
    const TREE: &str = "choice Tree\n  Leaf\n  Node(left: Own<Tree>, right: Own<Tree>, v: Int)\nend\n";
    let lower = |src: String| {
        let m = sal_core::parse_module(&src).unwrap_or_else(|e| panic!("parse: {e}"));
        sal_core::check_module(&m).unwrap_or_else(|e| panic!("check: {:?}", e.diagnostics));
        sal_mir::fir::lower_module_to_fir(&m, None).unwrap_or_else(|e| panic!("FIR: {e}"))
    };
    let size = "function size(t: Tree) returns Int\n  ensures result >= 0\n  return match t\n    case Leaf\n      0\n    case Node(left, right, v)\n      1 + size(unbox(left)) + size(unbox(right))\n  end\nend\n";
    let out = emit(&lower(format!("{TREE}{size}")), &["size"], false);
    assert!(generated(&out).contains("termination_by structural t\n"), "{}", generated(&out));
    assert_proved("lowered", &out, &["size.ensures_0_holds"]);
    let helper = "function kids(l: Tree, r: Tree) returns Int\n  return count(l) + count(r)\nend\nfunction count(t: Tree) returns Int\n  return match t\n    case Leaf\n      0\n    case Node(left, right, v)\n      kids(unbox(left), unbox(right))\n  end\nend\n";
    let opts = LeanEmitOptions { namespace: "T".into(), ..LeanEmitOptions::default() };
    let err = emit_lean(&lower(format!("{TREE}{helper}")), &opts).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(err.contains("(only structural recursion on a recursive choice extracts)"), "{err}");
}
