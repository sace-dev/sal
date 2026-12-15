//! `SAL-7` (SAL 1.1.4) front end: the native checker (`native_word_violation`), the `SAL-MIR`
//! verifier and `container_layout::elem_slot_layout` accept exactly the same container slots,
//! borrowed multi-word reads alias their child handles (`R5`), and multi-word `Runtime` values
//! stay confined to words-slot container ops.

use sal_core::ast::Module;
use sal_core::{check_module, check_module_native, parse_module};
use sal_mir::mir::container_layout::elem_slot_layout;
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirStmt, MirType, lower_module_to_mir, verify_mir};

const DECLS: &str = "record Pt\n  x: Int\n  y: Int32\nend\nrecord Flags\n  a: Bool\n  b: Bool\nend\n\
record Named\n  id: Int\n  name: String\nend\nrecord Holder\n  xs: List<Int>\n  n: Int\nend\n\
record Fl\n  f: Float64\n  n: Int\nend\nrecord Dec\n  d: Decimal\nend\nrecord Boxed\n  b: Own<Int>\nend\n\
record WithBytes\n  b: Bytes\n  n: Int\nend\nrecord WithPool\n  p: Pool<Int>\nend\nrecord WithId\n  id: Id<Pt>\nend\n\
record Wide\n  a: UInt128\n  b: Int\nend\nchoice Shape\n  Dot\n  Circle(r: Int)\n  Pair(a: Int128, b: Int)\nend\n\
choice Bag\n  NoItems\n  Items(xs: List<Int>)\nend\n";

/// Every slot shape the contract distinguishes (`SAL_1_1_4_CONTAINERS.md` section 2).
const TYPES: &[&str] = &[
    "Int", "Int8", "UInt32", "UInt64", "Bool", "Int128", "UInt128", "Float64", "String", "Bytes", "List<Int>",
    "Map<Int, Int>", "Pool<Int>", "Id<Pt>", "Secret<UInt128>", "Pt", "Flags", "Named", "Holder", "Fl", "Dec", "Boxed", "WithBytes",
    "WithPool", "WithId", "Wide", "Shape", "Bag", "Option<Int>", "Option<Pt>", "Result<Int, Pt>", "Array<Int, 4>",
    "Array<Float64, 3>", "Array<Holder, 2>", "Array<Bytes, 2>", "Decimal", "Own<Pt>",
];

fn parse(src: &str) -> Module {
    parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"))
}

/// The resolved `MirType` of `ty`, read back from a probe parameter.
fn mir_type(ty: &str) -> (MirModule, MirType) {
    let src = format!("{DECLS}function probe(x: {ty}) returns Int\n  return 0\nend\n");
    let module = parse(&src);
    check_module(&module).unwrap_or_else(|e| panic!("check {ty}: {e:?}"));
    let mir = lower_module_to_mir(&module, None).unwrap_or_else(|e| panic!("lower {ty}: {e}"));
    let param = mir.functions.first().and_then(|f| f.params.first()).map(|p| p.ty.clone());
    let param = param.unwrap_or_else(|| panic!("{ty}: no probe parameter"));
    (mir, param)
}

/// `(interpreter checker accepts, native checker accepts, SAL-MIR lowering / verification
/// accept)`. Rules the two checkers share (`Hash` keys, `Own` in containers) are not slot rules.
fn verdicts(container: &str) -> (bool, bool, bool) {
    let src = format!("{DECLS}function f(c: {container}) returns Int\n  return 0\nend\n");
    let module = parse(&src);
    let interp = check_module(&module).is_ok();
    let native = check_module_native(&module).is_ok();
    let mir = interp && lower_module_to_mir(&module, None).and_then(|m| verify_mir(&m)).is_ok();
    (interp, native, mir)
}

#[test]
fn checker_verifier_and_slot_layout_accept_the_same_slots() {
    let mut accepted = 0;
    for ty in TYPES {
        let (mir, resolved) = mir_type(ty);
        let layout = elem_slot_layout(&mir, &resolved);
        let (value, key) = (layout.is_ok(), layout.as_ref().is_ok_and(|l| l.can_be_map_key));
        for (container, want) in [
            (format!("List<{ty}>"), value), (format!("Queue<{ty}>"), value), (format!("Pool<{ty}>"), value),
            (format!("Map<Int, {ty}>"), value), (format!("Map<{ty}, Int>"), key), (format!("Set<{ty}>"), key),
        ] {
            let (interp, native, lowered) = verdicts(&container);
            assert_eq!(native, want && interp, "native checker vs elem_slot_layout on `{container}` ({layout:?})");
            if !interp {
                continue;
            }
            if want && ty.starts_with("Secret<") {
                // Secret container contents are a `secret_scrub_gap` (SAL 1.1.4 section 1.2), not a slot rule.
                assert!(!lowered, "`{container}` holds secrets the runtime cannot scrub");
            } else if want {
                assert!(lowered, "`{container}` passes the checker but SAL-MIR rejects it");
                accepted += 1;
            } else {
                assert!(!lowered, "`{container}` is not a valid slot but SAL-MIR accepts it ({layout:?})");
            }
        }
    }
    assert!(accepted > 100, "only {accepted} container forms accepted");
}

#[test]
fn rejected_slots_name_their_reason() {
    let cases = [
        ("List<Decimal>", "frame-scoped"), ("List<Dec>", "frame-scoped"), ("Queue<Boxed>", "escape scope-based drops"),
        ("List<WithBytes>", "Bytes"), ("Pool<WithPool>", "Pool"), ("Map<String, Int>", "map keys and set elements"),
        ("Set<Float64>", "map keys and set elements"), ("Set<Holder>", "map keys and set elements"),
        ("Map<Named, Int>", "map keys and set elements"),
    ];
    for (container, needle) in cases {
        let src = format!("{DECLS}function f(c: {container}) returns Int\n  return 0\nend\n");
        let err = format!("{:?}", check_module_native(&parse(&src)).expect_err(container));
        assert!(err.contains(needle), "{container}: expected `{needle}` in {err}");
    }
    let ok = format!(
        "{DECLS}function g<a>(x: a) returns List<a> effects [alloc]\n  let xs: List<a> = listNew()\n  listPush(xs, x)\n  return xs\nend\n\
function f() returns Int effects [alloc]\n  let ps = g<Pt>(Pt(x: 1, y: 2))\n  let ws: Set<Wide> = setNew()\n  let m: Map<UInt128, Shape> = mapNew()\n\
  return listLength(ps) + setLength(ws) + mapLength(m)\nend\n"
    );
    let module = parse(&ok);
    check_module_native(&module).unwrap_or_else(|e| panic!("generic multi-word slots: {e:?}"));
    lower_module_to_mir(&module, None).and_then(|m| verify_mir(&m)).unwrap_or_else(|e| panic!("{e}"));
}

/// Every `sal_rt_*` symbol called anywhere in `mir` (in statement order).
fn runtime_symbols(mir: &MirModule) -> Vec<String> {
    fn expr(e: &MirExpr, out: &mut Vec<String>) {
        match &e.kind {
            MirExprKind::Runtime { symbol, args, .. } => {
                out.push(symbol.clone());
                args.iter().for_each(|a| expr(a, out));
            }
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, v)| expr(v, out)),
            MirExprKind::ArrayLit(items) => items.iter().for_each(|a| expr(a, out)),
            MirExprKind::Field { base, .. } => expr(base, out),
            _ => {}
        }
    }
    fn stmts(body: &[MirStmt], out: &mut Vec<String>) {
        for s in body {
            match s {
                MirStmt::Let { value, .. } | MirStmt::Assign { value, .. } | MirStmt::Expr(value) | MirStmt::Return(Some(value)) => expr(value, out),
                MirStmt::Match { arms, .. } => arms.iter().for_each(|a| stmts(&a.body, out)),
                MirStmt::If { then_body, else_body, .. } => {
                    stmts(then_body, out);
                    stmts(else_body, out);
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    mir.functions.iter().for_each(|f| stmts(&f.body, &mut out));
    out
}

fn lowered(body: &str) -> MirModule {
    let module = parse(&format!("{DECLS}{body}"));
    check_module_native(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{body}"));
    lower_module_to_mir(&module, None).unwrap_or_else(|e| panic!("lower: {e}\n{body}"))
}

#[test]
fn borrowed_reads_alias_child_handles_only_when_present() {
    let holder = lowered("function f(hs: List<Holder>) returns Int effects [alloc]\n  let h = listGet(hs, 0)\n  listPush(h.xs, 5)\n  return listLength(h.xs) + h.n\nend\n");
    let syms = runtime_symbols(&holder);
    let get = syms.iter().position(|s| s == "sal_rt_list_get").unwrap_or_else(|| panic!("no listGet: {syms:?}"));
    let clone = syms.iter().position(|s| s == "sal_rt_list_clone").unwrap_or_else(|| panic!("R5 alias missing: {syms:?}"));
    assert!(get < clone, "the alias must follow the borrowed read: {syms:?}");
    let bag = lowered("function f(edit q: Queue<Bag>, m: Map<Int, Bag>) returns Int effects [alloc]\n  let _ = queuePeek(q)\n  let _ = mapGet(m, 1)\n  let _ = queuePop(q)\n  return 0\nend\n");
    let syms = runtime_symbols(&bag);
    assert_eq!(syms.iter().filter(|s| *s == "sal_rt_list_clone").count(), 2, "peek + get alias, pop moves: {syms:?}");
    for plain in ["function f(xs: List<Pt>) returns Int effects [alloc]\n  let p = listGet(xs, 0)\n  return p.x\nend\n",
        "function f(xs: Pool<Wide>, k: Id<Wide>) returns Int effects [alloc]\n  let w = poolGet(xs, k)\n  return w.b\nend\n"] {
        let syms = runtime_symbols(&lowered(plain));
        assert!(!syms.iter().any(|s| s.ends_with("_clone")), "plain data needs no alias: {syms:?}");
    }
}

/// Replace the first `symbol` call's argument `idx` (or its result type, `idx = None`).
fn tamper(mir: &mut MirModule, symbol: &str, idx: Option<usize>, with: &MirExpr) -> bool {
    fn walk(e: &mut MirExpr, symbol: &str, idx: Option<usize>, with: &MirExpr) -> bool {
        if let MirExprKind::Runtime { symbol: s, args, .. } = &mut e.kind
            && s == symbol
        {
            match idx {
                Some(i) => args[i] = with.clone(),
                None => e.ty = with.ty.clone(),
            }
            return true;
        }
        false
    }
    mir.functions.iter_mut().flat_map(|f| f.body.iter_mut()).any(|s| match s {
        MirStmt::Let { value, .. } | MirStmt::Expr(value) | MirStmt::Return(Some(value)) => walk(value, symbol, idx, with),
        _ => false,
    })
}

#[test]
fn verifier_keeps_multi_word_runtime_values_on_words_slot_ops() {
    let src = "function f(edit xs: List<Int>, ps: List<Pt>, p: Pt, w: UInt128) returns Int effects [alloc]\n  let n = listPush(xs, 1)\n  let k = listGet(xs, 0)\n  let q = listGet(ps, 0)\n  return n + q.x + k\nend\n";
    let base = lowered(src);
    verify_mir(&base).unwrap_or_else(|e| panic!("words-slot ops must verify: {e}"));
    let local = |name: &str, ty: MirType| MirExpr::new(ty, MirExprKind::Local(name.to_string()));
    let pt = local("p", MirType::Record("Pt".to_string()));
    let wide = local("w", MirType::Int(sal_core::numeric::IntWidth::UInt128));
    for (idx, with, needle) in [(Some(1), &pt, "word-sized arg"), (Some(1), &wide, "word-sized arg"), (None, &pt, "multi-word")] {
        let mut bad = base.clone();
        assert!(tamper(&mut bad, if idx.is_some() { "sal_rt_list_push" } else { "sal_rt_list_get" }, idx, with), "no call to tamper");
        let err = verify_mir(&bad).map(|()| "verified".to_string()).unwrap_or_else(|e| e.to_string());
        assert!(err.contains(needle), "a `List<Int>` op carrying {:?} must fail closed: {err}", with.ty);
    }
}
