//! Wave 4D constant / policy specialization (`sal_mir::opt::specialize_constants`): internal
//! callees called with literal `Bool` / `Int` / unit-`choice` arguments get a folded clone,
//! bounded by the Fast-Path Firewall (`<= 60` statements, `<= 4` clones per callee), exported
//! entries keep their ABI, and certified `--proofs` nodes stay aligned.

mod common;

use common::check_sal;
use sal_mir::elide::ProvedNodes;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt, SiteNode};
use sal_mir::opt::{MAX_SPEC_CLONES, SpecReport, specialize_constants};
use sal_mir::{facts::FactTrust, lower_module_to_mir};

const POLICY: &str = "choice Mode\n  Fast\n  Safe\n  Compat\nend\n\
function policy(x: Int, mode: Mode, strict: Bool, level: Int) returns Int\ndo\n  var out = x\n  match mode\n    case Fast\n      out = x * 2\n    case Safe\n      out = x + 1\n    case Compat\n      out = x - 1\n  end\n  if strict\n    out = out + 100\n  end\n  if level == 3\n    out = out * 3\n  end\n  return out\nend\n";

fn lower(src: &str, entries: Option<&[&str]>) -> MirModule {
    lower_module_to_mir(&check_sal(src), entries).unwrap_or_else(|e| panic!("lower: {e}\n{src}"))
}

fn specialize(src: &str, entries: Option<&[&str]>) -> (MirModule, SpecReport) {
    let mut mir = lower(src, entries);
    let report = specialize_constants(&mut mir, None);
    sal_mir::mir::verify_mir_native(&mir).unwrap_or_else(|e| panic!("verify: {e}"));
    (mir, report)
}

fn count_stmts(body: &[MirStmt]) -> usize {
    let mut n = 0;
    sal_mir::debug_map::for_each_stmt(body, &mut |_, _| n += 1);
    n
}

fn calls(mir: &MirModule, f: &str) -> Vec<(String, usize)> {
    fn walk(e: &MirExpr, out: &mut Vec<(String, usize)>) {
        if let MirExprKind::Call { callee, args } = &e.kind {
            out.push((callee.clone(), args.len()));
            for a in args {
                if let MirArg::Value(v) = a {
                    walk(v, out);
                }
            }
        }
        if let MirExprKind::Binary { lhs, rhs, .. } = &e.kind {
            walk(lhs, out);
            walk(rhs, out);
        }
    }
    let mut out = Vec::new();
    let body = &mir.function(f).unwrap_or_else(|| panic!("no `{f}`")).body;
    sal_mir::debug_map::for_each_stmt(body, &mut |_, s| match s {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => walk(e, &mut out),
        _ => {}
    });
    out
}

fn has_match_or_if(body: &[MirStmt]) -> bool {
    let mut hit = false;
    sal_mir::debug_map::for_each_stmt(body, &mut |_, s| hit |= matches!(s, MirStmt::Match { .. } | MirStmt::If { .. }));
    hit
}

#[test]
fn constant_policy_calls_get_folded_clones_and_the_generic_callee_goes() {
    let src = format!("{POLICY}function run(x: Int) returns Int\ndo\n  return policy(x, Fast, true, 3) + policy(x, Safe, false, 0) + policy(x, Fast, true, 3)\nend\n");
    let before = lower(&src, Some(&["run"]));
    let (mir, report) = specialize(&src, Some(&["run"]));
    assert_eq!(report.clones, vec![("policy$spec0".to_string(), "policy".to_string()), ("policy$spec1".to_string(), "policy".to_string())], "{report:?}");
    assert_eq!((report.redirected, report.removed.clone(), report.note.clone()), (3, vec!["policy".to_string()], None));
    assert!(mir.function("policy").is_none(), "the unreachable generic callee is removed");
    let generic = count_stmts(&before.function("policy").expect("policy").body);
    for clone in ["policy$spec0", "policy$spec1"] {
        let f = mir.function(clone).expect("clone");
        assert_eq!(f.params.len(), 1, "only `x` stays: {f:?}");
        assert!(!has_match_or_if(&f.body), "dead policy branches are stripped: {:#?}", f.body);
        assert!(count_stmts(&f.body) < generic, "{clone} shrinks");
    }
    assert_eq!(calls(&mir, "run"), vec![("policy$spec0".into(), 1), ("policy$spec1".into(), 1), ("policy$spec0".into(), 1)]);
    let run = (before.function("run").expect("run"), mir.function("run").expect("run"));
    assert_eq!((&run.0.params, &run.0.ret, run.0.linkage), (&run.1.params, &run.1.ret, run.1.linkage), "entry ABI unchanged");
}

#[test]
fn non_constant_exported_and_oversized_callees_are_left_alone() {
    let dynamic = format!("{POLICY}function run(x: Int, m: Mode, s: Bool, l: Int) returns Int\ndo\n  return policy(x, m, s, l)\nend\n");
    let (mir, report) = specialize(&dynamic, Some(&["run"]));
    assert_eq!(report, SpecReport::default());
    assert_eq!(calls(&mir, "run"), vec![("policy".into(), 4)]);

    // Without `--entry` every user function is an exported entry: its ABI never changes.
    let exported = format!("{POLICY}function run(x: Int) returns Int\ndo\n  return policy(x, Fast, true, 3)\nend\n");
    let (mir, report) = specialize(&exported, None);
    assert_eq!(report, SpecReport::default());
    assert_eq!(mir.function("policy").expect("policy").params.len(), 4);

    let body = "  out = out + 1\n".repeat(61);
    let big = format!("function big(x: Int, on: Bool) returns Int\ndo\n  var out = x\n  if on\n{body}  end\n  return out\nend\nfunction run(x: Int) returns Int\ndo\n  return big(x, true)\nend\n");
    let lowered = lower(&big, Some(&["run"]));
    assert!(count_stmts(&lowered.function("big").expect("big").body) > 60);
    let (mir, report) = specialize(&big, Some(&["run"]));
    assert_eq!(report, SpecReport::default(), "callees over 60 MIR statements are never specialized");
    assert_eq!(calls(&mir, "run"), vec![("big".into(), 2)]);
}

#[test]
fn clone_cap_keeps_the_generic_callee_for_extra_constant_sets() {
    let sum: Vec<String> = (0..6).map(|l| format!("policy(x, Compat, false, {l})")).collect();
    let src = format!("{POLICY}function run(x: Int) returns Int\ndo\n  return {}\nend\n", sum.join(" + "));
    let (mir, report) = specialize(&src, Some(&["run"]));
    assert_eq!(report.clones.len(), MAX_SPEC_CLONES);
    assert_eq!(report.redirected, MAX_SPEC_CLONES);
    assert!(report.removed.is_empty() && mir.function("policy").is_some(), "{report:?}");
    let callees: Vec<String> = calls(&mir, "run").into_iter().map(|(c, _)| c).collect();
    assert_eq!(callees.iter().filter(|c| *c == "policy").count(), 6 - MAX_SPEC_CLONES, "{callees:?}");
}

#[test]
fn reachable_traps_survive_specialization() {
    let src = "function divide(x: Int, d: Int, checked: Bool) returns Int\ndo\n  if checked\n    return x / d\n  end\n  return x\nend\n\
function run(x: Int) returns Int\ndo\n  return divide(x, 0, true) + divide(x, 0, false)\nend\n";
    let (mir, report) = specialize(src, Some(&["run"]));
    assert_eq!(report.clones.len(), 2, "{report:?}");
    let kept = mir.function("divide$spec0").expect("clone");
    let mut divides = false;
    sal_mir::debug_map::for_each_stmt(&kept.body, &mut |_, s| {
        if let MirStmt::Return(Some(MirExpr { kind: MirExprKind::Binary { op, rhs, .. }, .. })) = s {
            divides |= *op == sal_core::ast::BinOp::Div && rhs.kind == MirExprKind::Int(0);
        }
    });
    assert!(divides, "`x / 0` keeps its runtime division-by-zero trap: {:#?}", kept.body);
    assert!(!has_match_or_if(&mir.function("divide$spec1").expect("clone").body));
}

#[test]
fn certified_argument_nodes_follow_their_new_address_and_certified_callees_stay_generic() {
    let src = format!("{POLICY}function run(x: Int) returns Int\ndo\n  return policy(x + 1, Fast, true, 3)\nend\n");
    let arg_addr = |mir: &MirModule| -> usize {
        let mut addr = 0;
        sal_mir::debug_map::for_each_stmt(&mir.function("run").expect("run").body, &mut |_, s| {
            if let MirStmt::Return(Some(MirExpr { kind: MirExprKind::Call { args, .. }, .. })) = s
                && let Some(MirArg::Value(v)) = args.first()
            {
                addr = std::ptr::from_ref(v).addr();
            }
        });
        addr
    };
    let mut mir = lower(&src, Some(&["run"]));
    let old = arg_addr(&mir);
    assert_ne!(old, 0, "`run` returns the call directly");
    let mut proved = ProvedNodes::new();
    proved.insert((SiteNode { addr: old, stmt: false }, SiteKind::AddOverflow), FactTrust::Certified);
    let report = specialize_constants(&mut mir, Some(&mut proved));
    assert_eq!(report.removed, vec!["policy".to_string()]);
    let new = arg_addr(&mir);
    assert_ne!(new, old, "the kept argument moved to the rebuilt argument list");
    let keys: Vec<_> = proved.keys().copied().collect();
    assert_eq!(keys, vec![(SiteNode { addr: new, stmt: false }, SiteKind::AddOverflow)], "re-keyed onto the moved argument");

    // A callee with a certified node keeps its proofs: it is never specialized.
    let mut mir = lower(&src, Some(&["run"]));
    let callee_node = std::ptr::from_ref(mir.function("policy").expect("policy").body.first().expect("stmt")).addr();
    let mut proved = ProvedNodes::new();
    proved.insert((SiteNode { addr: callee_node, stmt: true }, SiteKind::ArrayBounds), FactTrust::Certified);
    let before = proved.clone();
    assert_eq!(specialize_constants(&mut mir, Some(&mut proved)), SpecReport::default());
    assert_eq!((proved, calls(&mir, "run")), (before, vec![("policy".into(), 4)]));
}
