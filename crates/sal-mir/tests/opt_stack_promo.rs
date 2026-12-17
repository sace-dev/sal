//! Wave 4B stack promotion ([`sal_mir::stack_promo::promote_stack_locals`]) on lowered `SAL-MIR`:
//! non-escaping `Own<T>` boxes of plain data become plain values (no `OwnNew` / `Unbox` /
//! `DeepClone` / `Drop`), and fixed-count `List` / `Bytes` builders become stack `Array<T, N>`
//! buffers (no `sal_rt_list_*` / `sal_rt_bytes_*` call). Escaping boxes (returned, stored in a
//! record, passed to a callee), unbounded or branchy pushes, secrets and allocation-observing
//! modules fail closed: their heap traffic is left exactly as lowering produced it.

use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType, verify_mir};
use sal_mir::stack_promo::{MAX_PROMO_ELEMS, PromoReport, promote_stack_locals};

const PROMOTED_SAL: &str = "record Pt\n  x: Int\n  y: Int\nend\n\
function ownLocal(a: Int) returns Int effects [alloc]\ndo\n  let b = own(Pt(x: a, y: a + 1))\n  let p = unbox(b)\n  return p.x + p.y\nend\n\
function takeLocal(a: Int) returns Int effects [alloc]\ndo\n  var b = own(Pt(x: a, y: 2))\n  if a > 3\n    b = own(Pt(x: 1, y: a))\n  end\n  let p = unbox(take b)\n  return p.x * p.y\nend\n\
function copyLocal(a: Int) returns Int effects [alloc]\ndo\n  let b = own(a)\n  let c = b\n  return unbox(c) + unbox(b)\nend\n\
function listLocal(a: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, a)\n  listPush(l, a + 1)\n  listPush(l, a + 2)\n  return listGet(l, 0) + listGet(l, 2) + listLength(l)\nend\n\
function listLoop(i: Int, v: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, 10)\n  listPush(l, 20)\n  listSet(l, i, v)\n  var s = 0\n  for k in 0..listLength(l)\n    s = s + listGet(l, k)\n  end\n  return s + listGet(l, i)\nend\n\
function bytesLocal(a: Int) returns Int effects [alloc]\ndo\n  var b = bytesNew()\n  bytesPush(b, 7 as UInt8)\n  bytesPush(b, 9 as UInt8)\n  bytesSet(b, 0, 5 as UInt8)\n  return a + (bytesGet(b, 1) as Int) + (bytesGet(b, 0) as Int) + bytesLength(b)\nend\n";

const ESCAPING_SAL: &str = "record Holder\n  b: Own<Int>\nend\n\
function useOwn(b: Own<Int>) returns Int\ndo\n  return unbox(b)\nend\n\
function retOwn(a: Int) returns Own<Int> effects [alloc]\ndo\n  let b = own(a)\n  return b\nend\n\
function passed(a: Int) returns Int effects [alloc]\ndo\n  let b = own(a)\n  return useOwn(b)\nend\n\
function stored(a: Int) returns Holder effects [alloc]\ndo\n  let b = own(a)\n  return Holder(b: b)\nend\n\
function retList(a: Int) returns List<Int> effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, a)\n  return l\nend\n\
function loopPush(n: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  for k in 0..n\n    listPush(l, k)\n  end\n  return listLength(l)\nend\n\
function branchPush(a: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  if a > 0\n    listPush(l, a)\n  end\n  return listLength(l)\nend\n\
function midGet(i: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, 1)\n  let x = listGet(l, i)\n  listPush(l, 2)\n  return x\nend\n";

const SECRET_SAL: &str = "function secretOwn(a: Int) returns Int effects [alloc]\ndo\n  let s: Secret<Own<Int>> = secret(own(a))\n  return 1\nend\n";

const OBSERVING_SAL: &str = "extern function sal_rt_live_allocations() returns Int\n\
function live(a: Int) returns Int effects [alloc]\ndo\n  let b = own(a)\n  return unbox(b) + sal_rt_live_allocations()\nend\n";

fn lower(src: &str) -> MirModule {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    sal_core::check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{src}"));
    sal_mir::lower_module_to_mir(&module, None).unwrap_or_else(|e| panic!("lower: {e}"))
}

// @sace-calls lower
fn promote(src: &str) -> (MirModule, MirModule, PromoReport) {
    let before = lower(src);
    let mut after = before.clone();
    let report = promote_stack_locals(&mut after);
    verify_mir(&after).unwrap_or_else(|e| panic!("promoted MIR must verify: {e}"));
    (before, after, report)
}

fn func<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no function `{name}`"))
}

fn expr_heap(e: &MirExpr, out: &mut Vec<String>) {
    let kids: Vec<&MirExpr> = match &e.kind {
        MirExprKind::OwnNew(x) | MirExprKind::DeepClone(x) | MirExprKind::Unbox { boxed: x, .. } => {
            out.push(format!("{:?}", std::mem::discriminant(&e.kind)));
            vec![x]
        }
        MirExprKind::Runtime { symbol, args, .. } => {
            out.push(symbol.clone());
            args.iter().collect()
        }
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) => vec![x],
        MirExprKind::Binary { lhs, rhs, .. } | MirExprKind::Wrapping { lhs, rhs, .. } => vec![lhs, rhs],
        MirExprKind::ArrayGet { array, index } => vec![array, index],
        MirExprKind::Rotate { value, count, .. } => vec![value, count],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect(),
        MirExprKind::ArrayLit(xs) | MirExprKind::View { args: xs, .. } | MirExprKind::FloatMath { args: xs, .. } => xs.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    };
    for k in kids {
        expr_heap(k, out);
    }
}

// @sace-calls expr_heap
/// Every heap operation of `body`: `OwnNew` / `Unbox` / `DeepClone`, runtime symbols, `Drop`s of
/// boxes, and locals still typed as heap values.
fn body_heap(body: &[MirStmt], out: &mut Vec<String>) {
    for stmt in body {
        let heap_ty = |t: &MirType| matches!(t, MirType::Own(_) | MirType::Bytes | MirType::Container(..));
        let (exprs, bodies): (Vec<&MirExpr>, Vec<&[MirStmt]>) = match stmt {
            MirStmt::Let { name, ty, value } => {
                if heap_ty(ty) {
                    out.push(format!("let {name}: {ty:?}"));
                }
                (vec![value], vec![])
            }
            MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], vec![]),
            MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body, else_body]),
            MirStmt::While { cond, body } => (vec![cond], vec![body]),
            MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body]),
            MirStmt::ArraySet { index, value, .. } => (vec![index, value], vec![]),
            MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
            MirStmt::Drop(p) => {
                if heap_ty(&p.ty) {
                    out.push(format!("drop {}", p.local));
                }
                (vec![], vec![])
            }
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue => (vec![], vec![]),
        };
        exprs.into_iter().for_each(|e| expr_heap(e, out));
        bodies.into_iter().for_each(|b| body_heap(b, out));
    }
}

// @sace-calls body_heap
// @sace-calls func
fn heap_ops(mir: &MirModule, name: &str) -> Vec<String> {
    let mut out = Vec::new();
    body_heap(&func(mir, name).body, &mut out);
    out
}

// @sace-calls func
fn let_ty<'m>(mir: &'m MirModule, f: &str, local: &str) -> &'m MirType {
    func(mir, f)
        .body
        .iter()
        .find_map(|s| match s {
            MirStmt::Let { name, ty, .. } if name == local => Some(ty),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no top-level `let {local}` in `{f}`"))
}

// @sace-calls promote
// @sace-calls heap_ops
// @sace-calls let_ty
#[test]
fn non_escaping_own_and_bounded_buffers_lose_every_heap_op() {
    let (before, after, report) = promote(PROMOTED_SAL);
    assert!(!report.rolled_back, "{report:?}");
    for f in ["ownLocal", "takeLocal", "copyLocal", "listLocal", "listLoop", "bytesLocal"] {
        assert!(!heap_ops(&before, f).is_empty(), "{f}: lowering must start with heap ops");
        assert_eq!(heap_ops(&after, f), Vec::<String>::new(), "{f}: promoted MIR still touches the heap");
    }
    for local in ["ownLocal::b", "takeLocal::b", "copyLocal::b", "copyLocal::c"] {
        assert!(report.own.iter().any(|l| l == local), "{local} not promoted: {report:?}");
    }
    assert_eq!(report.buffers, ["listLocal::l", "listLoop::l", "bytesLocal::b"]);
    assert_eq!(let_ty(&after, "ownLocal", "b"), &MirType::Record("Pt".into()));
    assert_eq!(let_ty(&after, "listLocal", "l"), &MirType::Array(Box::new(MirType::Int(sal_core::numeric::IntWidth::Int64)), 3));
    assert_eq!(let_ty(&after, "bytesLocal", "b"), &MirType::Array(Box::new(MirType::Int(sal_core::numeric::IntWidth::UInt8)), 2));
}

// @sace-calls promote
// @sace-calls heap_ops
#[test]
fn escaping_boxes_and_unbounded_buffers_fail_closed() {
    let (before, after, report) = promote(ESCAPING_SAL);
    assert_eq!(report, PromoReport::default(), "nothing in ESCAPING_SAL may be promoted");
    assert_eq!(before, after, "a rejected candidate must leave the MIR untouched");
    for f in ["retOwn", "passed", "stored", "retList", "loopPush", "branchPush", "midGet"] {
        assert!(!heap_ops(&after, f).is_empty(), "{f}: heap ops must survive");
    }
}

// @sace-calls promote
// @sace-calls heap_ops
#[test]
fn more_than_max_pushes_stay_on_the_heap() {
    let push = |n: usize| (0..n).map(|k| format!("  listPush(l, {k})\n")).collect::<String>();
    for (n, promoted) in [(MAX_PROMO_ELEMS, true), (MAX_PROMO_ELEMS + 1, false)] {
        let src = format!("function big() returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n{}  return listLength(l)\nend\n", push(n));
        let (_, after, report) = promote(&src);
        assert_eq!(report.buffers.len(), usize::from(promoted), "{n} pushes: {report:?}");
        assert_eq!(heap_ops(&after, "big").is_empty(), promoted, "{n} pushes");
    }
}

// @sace-calls promote
// @sace-calls heap_ops
#[test]
fn secret_boxes_keep_their_heap_scrub() {
    let (before, after, report) = promote(SECRET_SAL);
    assert_eq!(report, PromoReport::default());
    assert_eq!(before, after);
    assert!(heap_ops(&after, "secretOwn").iter().any(|op| op == "drop s"), "the secret box keeps its scrubbing Drop");
    assert!(after.scrubs.fns.contains_key("secretOwn"), "the scrub table is untouched");
}

// @sace-calls promote
#[test]
fn allocation_observing_modules_are_never_promoted() {
    let (before, after, report) = promote(OBSERVING_SAL);
    assert_eq!(report, PromoReport::default());
    assert_eq!(before, after, "`sal_rt_live_allocations` must keep observing the real box");
}

// @sace-calls promote
// @sace-calls promote_stack_locals
#[test]
fn promotion_is_idempotent() {
    let (_, mut after, _) = promote(PROMOTED_SAL);
    let once = after.clone();
    assert_eq!(promote_stack_locals(&mut after), PromoReport::default(), "a second run finds nothing");
    assert_eq!(after, once);
}
