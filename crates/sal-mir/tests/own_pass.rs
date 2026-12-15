//! SAL 1.1.4 Track B1: the direct-ownership MIR pass (`sal_mir::mir::own_pass`). Only a provably
//! `Exclusive` local reaches a `*_unique` / `*_drop_direct` symbol; aliases, branch joins,
//! loop-carried copies, slice borrows, parameters, call arguments and stored handles fail closed.

use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth;
use sal_core::{check_module, parse_module};
use sal_mir::mir::own_pass::{DIRECT_RT_SYMBOLS, OwnPassStats, apply_direct_ownership, cow_twin, direct_twin};
use sal_mir::mir::{
    MirArg, MirArm, MirDecFrame, MirExpr, MirExprKind, MirFunction, MirModule, MirParam, MirPattern, MirPlace, MirStmt, MirType,
    ViewOp, verify_mir,
};
use sal_mir::{MirError, lower_module_to_mir};

const SRC: &str = "record Holder\n items: List<Int>\nend\n\
function sumOf(s: Slice<Int>) returns Int\n return sliceLength(s)\nend\n\
function useList(xs: List<Int>) returns Int effects [alloc]\n return listLength(xs)\nend\n\
function sink(take c: List<Int>) returns Int effects [alloc]\n listDrop(c)\n return 0\nend\n\
function fresh() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n listSet(xs, 0, 2)\n let n = listLength(xs)\n listDrop(xs)\n return n\nend\n\
function fill(n: Int) returns Int effects [alloc]\n let xs: List<Int> = listNew()\n for i in 0..n\n  listPush(xs, i)\n end\n let len = listLength(xs)\n listDrop(xs)\n return len\nend\n\
function fams() returns Int effects [alloc]\n let m: Map<Int, Int> = mapNew()\n mapSet(m, 1, 2)\n mapRemove(m, 1)\n let s: Set<Int> = setNew()\n setInsert(s, 3)\n setRemove(s, 3)\n let q: Queue<Int> = queueNew()\n queuePush(q, 4)\n let v = queuePop(q)\n mapDrop(m)\n setDrop(s)\n queueDrop(q)\n return v\nend\n\
function alias() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n let ys = xs\n listPush(xs, 1)\n listPush(xs, 2)\n let n = listLength(ys)\n listDrop(xs)\n return n\nend\n\
function cloned() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n let ys = listClone(xs)\n listPush(xs, 2)\n listPush(ys, 3)\n listPush(xs, 4)\n listDrop(ys)\n listDrop(xs)\n return 0\nend\n\
function branch(c: Bool) returns Int effects [alloc]\n let xs: List<Int> = listNew()\n if c\n  let ys = xs\n  listPush(ys, 7)\n end\n listPush(xs, 1)\n listPush(xs, 2)\n let n = listLength(xs)\n listDrop(xs)\n return n\nend\n\
function branchClone(c: Bool) returns Int effects [alloc]\n let xs: List<Int> = listNew()\n if c\n  let ys = listClone(xs)\n  listDrop(ys)\n else\n  listPush(xs, 3)\n end\n listPush(xs, 1)\n listDrop(xs)\n return 0\nend\n\
function looped(n: Int) returns Int effects [alloc]\n let xs: List<Int> = listNew()\n var keep: List<Int> = listNew()\n for i in 0..n\n  listPush(xs, i)\n  listDrop(keep)\n  keep = listClone(xs)\n end\n listPush(xs, 0)\n listPush(xs, 1)\n listDrop(keep)\n listDrop(xs)\n return 0\nend\n\
function whiled(n: Int) returns Int effects [alloc]\n let xs: List<Int> = listNew()\n var i = 0\n while i < n\n  if i == 5\n   let ys = listClone(xs)\n   listDrop(ys)\n   break\n  end\n  listPush(xs, i)\n  i = i + 1\n end\n listPush(xs, 0)\n listDrop(xs)\n return 0\nend\n\
function sliced() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n var total = 0\n if total == 0\n  let s = asSlice(xs)\n  total = sumOf(s)\n else\n  total = 1\n end\n listPush(xs, 2)\n listPush(xs, 3)\n listDrop(xs)\n return total\nend\n\
function rd(a: List<Int>) returns Int effects [alloc]\n let n = listLength(a)\n return n\nend\n\
function ed(edit b: List<Int>) returns Int effects [alloc]\n listPush(b, 1)\n listPush(b, 2)\n return 0\nend\n\
function tk(take c: List<Int>) returns Int effects [alloc]\n listPush(c, 1)\n listDrop(c)\n return 0\nend\n\
function escape() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n let h = Holder(items: xs)\n listPush(xs, 1)\n let n = listLength(h.items)\n listDrop(xs)\n return n\nend\n\
function stored() returns Int effects [alloc]\n let inner: List<Int> = listNew()\n let outer: List<List<Int>> = listNew()\n listPush(outer, inner)\n listPush(inner, 5)\n let g = listGet(outer, 0)\n let c = listClone(g)\n listPush(inner, 6)\n listDrop(c)\n return 0\nend\n\
function nested() returns Int effects [alloc]\n let inner: List<Int> = listNew()\n listPush(inner, 1)\n let outer: List<List<Int>> = listNew()\n listPush(outer, inner)\n listPush(inner, 2)\n listPush(inner, 3)\n let c = listClone(listGet(outer, 0))\n listPush(inner, 4)\n listDrop(c)\n return 0\nend\n\
function called() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n let n = useList(xs)\n listPush(xs, 2)\n listDrop(xs)\n return n\nend\n\
function made() returns List<Int> effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n return xs\nend\n\
function handoff() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n sink(take xs)\n return 0\nend\n";

/// Checked, lowered and verified `SRC` (the pass runs after `verify_mir`).
fn lowered() -> MirModule {
    let module = parse_module(SRC).expect("parse");
    check_module(&module).expect("check");
    let mir = lower_module_to_mir(&module, None).expect("lower");
    verify_mir(&mir).expect("verify");
    mir
}

/// `module` printed with every direct symbol mapped back to its copy-on-write twin.
fn undo(module: &MirModule) -> String {
    let mut dbg = format!("{module:?}");
    for (cow, direct) in DIRECT_RT_SYMBOLS {
        dbg = dbg.replace(&format!("\"{direct}\""), &format!("\"{cow}\""));
    }
    dbg
}

/// Run the pass, checking it only renames symbols (so the verified input is the whole program)
/// and that a second run changes nothing.
fn rewrite(mut module: MirModule) -> (MirModule, OwnPassStats) {
    let before = format!("{module:?}");
    let stats = apply_direct_ownership(&mut module).expect("pass");
    assert_eq!(undo(&module), before, "the pass may only swap symbols for their twins");
    let mut again = module.clone();
    assert_eq!(apply_direct_ownership(&mut again).expect("second pass"), stats, "stats are stable");
    assert_eq!(again, module, "the pass is idempotent");
    (module, stats)
}

/// Container mutations / drops of `func`, in source order, without the `sal_rt_` prefix.
fn ops(module: &MirModule, func: &str) -> Vec<String> {
    let f = module.functions.iter().find(|f| f.name == func).unwrap_or_else(|| panic!("no function `{func}`"));
    let dbg = format!("{:?}", f.body);
    dbg.split("symbol: \"")
        .skip(1)
        .filter_map(|s| s.split('"').next())
        .filter(|s| direct_twin(s).is_some() || cow_twin(s).is_some())
        .map(|s| s.trim_start_matches("sal_rt_").to_string())
        .collect()
}

fn check(module: &MirModule, func: &str, want: &[&str]) {
    assert_eq!(ops(module, func), want, "`{func}`");
}

#[test]
fn direct_symbol_table_is_the_locked_design_table() {
    assert_eq!(DIRECT_RT_SYMBOLS.len(), 12);
    for (cow, direct) in DIRECT_RT_SYMBOLS {
        let expected = cow.strip_suffix("_drop").map_or_else(|| format!("{cow}_unique"), |stem| format!("{stem}_drop_direct"));
        assert_eq!((direct, direct_twin(cow), cow_twin(direct)), (expected.as_str(), Some(direct), Some(cow)));
        assert_eq!((direct_twin(direct), cow_twin(cow)), (None, None));
    }
    let names: std::collections::BTreeSet<&str> = DIRECT_RT_SYMBOLS.iter().flat_map(|&(c, d)| [c, d]).collect();
    assert_eq!(names.len(), 24, "every symbol is distinct");
    for read_only in ["sal_rt_list_get", "sal_rt_list_clone", "sal_rt_list_new", "sal_rt_own_drop", "sal_rt_pool_free"] {
        assert_eq!(direct_twin(read_only), None, "{read_only}");
    }
}

#[test]
fn fresh_exclusive_handles_are_fully_rewritten() {
    let (m, _) = rewrite(lowered());
    check(&m, "fresh", &["list_push_unique", "list_set_unique", "list_drop_direct"]);
    check(&m, "fill", &["list_push_unique", "list_drop_direct"]);
    let fams = ["map_set_unique", "map_remove_unique", "set_insert_unique", "set_remove_unique", "queue_push_unique"];
    let drops = ["queue_pop_unique", "map_drop_direct", "set_drop_direct", "queue_drop_direct"];
    check(&m, "fams", &[fams.as_slice(), drops.as_slice()].concat());
    check(&m, "made", &["list_push_unique"]);
    check(&m, "handoff", &["list_push_unique"]);
}

#[test]
fn aliases_stay_cow_until_a_cow_write_makes_the_handle_exclusive() {
    let (m, _) = rewrite(lowered());
    // `let ys = xs` shares the handle: the first push is CoW, the next one is unique, and the
    // drop stays dec-ref because `ys` still names the same handle.
    check(&m, "alias", &["list_push", "list_push_unique", "list_drop"]);
    // The planted-bug negative: a clone makes both sides `Shared` until each one's CoW write.
    let cloned = ["list_push_unique", "list_push", "list_push", "list_push_unique", "list_drop_direct", "list_drop_direct"];
    check(&m, "cloned", &cloned);
}

#[test]
fn branch_joins_downgrade_conservatively() {
    let (m, _) = rewrite(lowered());
    check(&m, "branch", &["list_push", "list_push", "list_push_unique", "list_drop"]);
    check(&m, "branchClone", &["list_drop", "list_push_unique", "list_push", "list_drop_direct"]);
}

#[test]
fn loop_carried_aliasing_reaches_a_fixpoint() {
    let (m, _) = rewrite(lowered());
    // The back edge carries `keep = listClone(xs)`: the in-loop push must stay CoW.
    check(&m, "looped", &["list_push", "list_drop", "list_push", "list_push_unique", "list_drop", "list_drop_direct"]);
    // A clone on the `break` path reaches the loop exit, not the loop body.
    check(&m, "whiled", &["list_drop", "list_push_unique", "list_push", "list_drop_direct"]);
}

#[test]
fn slice_borrows_parameters_calls_and_escapes_fail_closed() {
    let (m, _) = rewrite(lowered());
    check(&m, "sliced", &["list_push_unique", "list_push", "list_push_unique", "list_drop"]);
    // A `read` parameter is borrowed (and `sal check` forbids mutating it): no tracked op at all.
    check(&m, "rd", &[]);
    // `edit` / `take` parameters may be null (an FFI caller, a loop `take`): a copy-on-write
    // push on null allocates nothing, so they never become `Exclusive`.
    check(&m, "ed", &["list_push", "list_push"]);
    check(&m, "tk", &["list_push", "list_drop"]);
    check(&m, "sink", &["list_drop"]);
    check(&m, "escape", &["list_push", "list_drop"]);
    check(&m, "stored", &["list_push", "list_push", "list_push", "list_drop"]);
    // A clone of the stored handle read back out of `outer` must downgrade `inner` again.
    check(&m, "nested", &["list_push_unique", "list_push", "list_push", "list_push_unique", "list_push", "list_drop"]);
    check(&m, "called", &["list_push_unique", "list_push", "list_drop_direct"]);
}

#[test]
fn stats_count_every_tracked_mutation_and_drop() {
    let (m, stats) = rewrite(lowered());
    let all: Vec<String> = m.functions.iter().flat_map(|f| ops(&m, &f.name)).collect();
    let count = |suffix: &str| all.iter().filter(|s| s.ends_with(suffix)).count();
    let (in_place, direct_frees) = (count("_unique"), count("_drop_direct"));
    assert_eq!(stats, OwnPassStats { in_place, direct_frees, kept_cow: all.len() - in_place - direct_frees });
    assert!(in_place >= 20 && direct_frees >= 10 && stats.kept_cow >= 20, "{stats:?}");
}

fn int() -> MirType {
    MirType::Int(IntWidth::Int64)
}

fn list(elem: MirType) -> MirType {
    MirType::Container("List".into(), vec![elem])
}

fn local(name: &str, ty: MirType) -> MirExpr {
    MirExpr::new(ty, MirExprKind::Local(name.into()))
}

fn rt(symbol: &str, ty: MirType, args: Vec<MirExpr>) -> MirExpr {
    MirExpr::new(ty, MirExprKind::Runtime { symbol: symbol.into(), args, check_error: false })
}

fn let_new(name: &str, ty: MirType) -> MirStmt {
    MirStmt::Let { name: name.into(), ty: ty.clone(), value: rt("sal_rt_list_new", ty, vec![]) }
}

fn op(symbol: &str, name: &str, ty: &MirType, extra: Vec<MirExpr>) -> MirStmt {
    MirStmt::Expr(rt(symbol, int(), [vec![local(name, ty.clone())], extra].concat()))
}

fn func(name: &str, params: Vec<MirParam>, mut body: Vec<MirStmt>) -> MirFunction {
    body.push(MirStmt::Return(Some(MirExpr::new(int(), MirExprKind::Int(0)))));
    MirFunction { name: name.into(), params, ret: int(), pure: false, body, dec_frame: MirDecFrame::Skip, keep_decimals: vec![], origin: sal_mir::mir::MirFnOrigin::User, linkage: sal_mir::mir::MirLinkage::Export }
}

/// `main(c: Bool, k: Int)` with `body`, next to `sink(take c: List<Int>)`.
fn hand(body: Vec<MirStmt>) -> MirModule {
    let p = |name: &str, ty, mode| MirParam { name: name.into(), ty, mode };
    let params = vec![p("c", MirType::Bool, ParamMode::Read), p("k", int(), ParamMode::Read)];
    let sink = func("sink", vec![p("c", list(int()), ParamMode::Take)], vec![]);
    MirModule { functions: vec![func("main", params, body), sink], ..MirModule::default() }
}

fn sink_xs() -> MirStmt {
    MirStmt::Expr(MirExpr::new(int(), MirExprKind::Call { callee: "sink".into(), args: vec![MirArg::Value(local("xs", list(int())))] }))
}

#[test]
fn moved_on_one_arm_drops_via_dec_ref_and_a_definite_move_is_rejected() {
    let ty = list(int());
    let one_arm = MirStmt::If { cond: local("c", MirType::Bool), then_body: vec![sink_xs()], else_body: vec![] };
    let body = vec![let_new("xs", ty.clone()), one_arm, op("sal_rt_list_drop", "xs", &ty, vec![])];
    let (m, stats) = rewrite(hand(body));
    check(&m, "main", &["list_drop"]);
    assert_eq!(stats, OwnPassStats { in_place: 0, direct_frees: 0, kept_cow: 1 });

    let one = MirExpr::new(int(), MirExprKind::Int(1));
    let mut moved = hand(vec![let_new("xs", ty.clone()), sink_xs(), op("sal_rt_list_push", "xs", &ty, vec![one])]);
    let before = moved.clone();
    let err = apply_direct_ownership(&mut moved).expect_err("push after a definite move");
    assert!(matches!(&err, MirError::Verify { scope, message } if scope == "main" && message.contains("moved")), "{err}");
    assert_eq!(moved, before, "a failed pass leaves the module unchanged");
}

#[test]
fn mutation_under_a_live_slice_borrow_and_match_joins_stay_cow() {
    let ty = list(int());
    let one = || MirExpr::new(int(), MirExprKind::Int(1));
    let view = MirExpr::new(MirType::Slice(Box::new(int())), MirExprKind::View { op: ViewOp::AsSlice, args: vec![local("xs", ty.clone())] });
    let borrow = MirStmt::Let { name: "s".into(), ty: MirType::Slice(Box::new(int())), value: view };
    let body = vec![let_new("xs", ty.clone()), borrow, op("sal_rt_list_push", "xs", &ty, vec![one()])];
    check(&rewrite(hand(body)).0, "main", &["list_push"]);

    let clone = MirStmt::Let { name: "ys".into(), ty: ty.clone(), value: rt("sal_rt_list_clone", ty.clone(), vec![local("xs", ty.clone())]) };
    let arms = vec![
        MirArm { pattern: MirPattern::Int(0), body: vec![op("sal_rt_list_push", "xs", &ty, vec![one()])] },
        MirArm { pattern: MirPattern::Wildcard, body: vec![clone, op("sal_rt_list_drop", "ys", &ty, vec![])] },
    ];
    let matched = MirStmt::Match { scrutinee: local("k", int()), arms };
    let body = vec![let_new("xs", ty.clone()), matched, op("sal_rt_list_push", "xs", &ty, vec![one()]), op("sal_rt_list_drop", "xs", &ty, vec![])];
    check(&rewrite(hand(body)).0, "main", &["list_push_unique", "list_drop", "list_push", "list_drop_direct"]);
}

/// Red-team P0-1: copy-on-write ops that may leave a shared buffer shared (duplicate insert,
/// absent remove, out-of-bounds set) never promote; a splitting `mapSet` / `listPush` still does.
const NOOP_SRC: &str = "function bumpSet(edit s: Set<Int>) returns Int effects [alloc]\n setInsert(s, 1)\n setInsert(s, 2)\n return setLength(s)\nend\n\
function dupSet() returns Int effects [alloc]\n let s: Set<Int> = setNew()\n setInsert(s, 1)\n let t = setClone(s)\n setInsert(s, 1)\n setInsert(s, 2)\n setRemove(s, 9)\n setDrop(t)\n setDrop(s)\n return 0\nend\n\
function absentMapRemove() returns Int effects [alloc]\n let m: Map<Int, Int> = mapNew()\n mapSet(m, 1, 1)\n let n = mapClone(m)\n mapRemove(m, 5)\n mapSet(m, 2, 2)\n mapSet(m, 3, 3)\n mapDrop(n)\n mapDrop(m)\n return 0\nend\n\
function oobListSet() returns Int effects [alloc]\n let xs: List<Int> = listNew()\n listPush(xs, 1)\n let ys = listClone(xs)\n listSet(xs, 9, 7)\n listPush(xs, 2)\n listPush(xs, 3)\n listDrop(ys)\n listDrop(xs)\n return 0\nend\n";

#[test]
fn no_op_capable_mutations_and_parameters_never_promote_a_shared_handle() {
    let module = parse_module(NOOP_SRC).expect("parse");
    check_module(&module).expect("check");
    let (m, _) = rewrite(lower_module_to_mir(&module, None).expect("lower"));
    check(&m, "bumpSet", &["set_insert", "set_insert"]);
    check(&m, "dupSet", &["set_insert_unique", "set_insert", "set_insert", "set_remove", "set_drop", "set_drop"]);
    let map = ["map_set_unique", "map_remove", "map_set", "map_set_unique", "map_drop", "map_drop_direct"];
    check(&m, "absentMapRemove", &map);
    let list = ["list_push_unique", "list_set", "list_push", "list_push_unique", "list_drop", "list_drop_direct"];
    check(&m, "oobListSet", &list);
}

#[test]
fn maybe_null_handles_never_become_exclusive() {
    let ty = list(int());
    let one = || MirExpr::new(int(), MirExprKind::Int(1));
    let push = || op("sal_rt_list_push", "xs", &ty, vec![one()]);
    // Moved out on one arm: the handle is null on that path, so no push can promote it.
    let one_arm = MirStmt::If { cond: local("c", MirType::Bool), then_body: vec![sink_xs()], else_body: vec![] };
    let body = vec![let_new("xs", ty.clone()), one_arm, push(), push(), op("sal_rt_list_drop", "xs", &ty, vec![])];
    check(&rewrite(hand(body)).0, "main", &["list_push", "list_push", "list_drop"]);
    // A zero-initialized slot and a dropped (freed) handle are null for the runtime too.
    let zero = MirStmt::Let { name: "xs".into(), ty: ty.clone(), value: MirExpr::new(ty.clone(), MirExprKind::Zero) };
    check(&rewrite(hand(vec![zero, push(), push()])).0, "main", &["list_push", "list_push"]);
    let body = vec![let_new("xs", ty.clone()), op("sal_rt_list_drop", "xs", &ty, vec![]), push(), push()];
    check(&rewrite(hand(body)).0, "main", &["list_drop_direct", "list_push", "list_push"]);
}

/// `asSlice(xs)` as a view expression of type `Slice<Int>`.
fn as_slice(owner: &str) -> MirExpr {
    let view = MirExprKind::View { op: ViewOp::AsSlice, args: vec![local(owner, list(int()))] };
    MirExpr::new(MirType::Slice(Box::new(int())), view)
}

#[test]
fn nested_and_temporary_views_borrow_and_reassigned_owners_stay_shared() {
    let ty = list(int());
    let n = |v| MirExpr::new(int(), MirExprKind::Int(v));
    let push = || op("sal_rt_list_push", "xs", &ty, vec![n(1)]);
    let drop = || op("sal_rt_list_drop", "xs", &ty, vec![]);
    // `let s = subSlice(asSlice(xs), 0, 1)`: the inner view borrows `xs`.
    let sub = MirExprKind::View { op: ViewOp::SubSlice, args: vec![as_slice("xs"), n(0), n(1)] };
    let s = MirStmt::Let { name: "s".into(), ty: MirType::Slice(Box::new(int())), value: MirExpr::new(MirType::Slice(Box::new(int())), sub) };
    check(&rewrite(hand(vec![let_new("xs", ty.clone()), s, push(), drop()])).0, "main", &["list_push", "list_drop"]);
    // `peek(asSlice(xs))`: a temporary view argument borrows `xs` too.
    let peek = MirExpr::new(int(), MirExprKind::Call { callee: "peek".into(), args: vec![MirArg::Value(as_slice("xs"))] });
    let body = vec![let_new("xs", ty.clone()), MirStmt::Expr(peek), push(), drop()];
    check(&rewrite(hand(body)).0, "main", &["list_push", "list_drop"]);
    // `xs = ys` under a live borrow: ending the borrow must not restore `Exclusive` over the alias.
    let view = MirStmt::Let { name: "s".into(), ty: MirType::Slice(Box::new(int())), value: as_slice("xs") };
    let place = MirPlace { local: "xs".into(), fields: vec![], ty: ty.clone() };
    let reassign = MirStmt::Assign { place, value: local("ys", ty.clone()) };
    let arm = MirStmt::If { cond: local("c", MirType::Bool), then_body: vec![view, reassign], else_body: vec![] };
    let body = vec![let_new("xs", ty.clone()), let_new("ys", ty.clone()), arm, push(), push()];
    check(&rewrite(hand(body)).0, "main", &["list_push", "list_push_unique"]);
}

#[test]
fn multi_word_slots_are_never_rewritten() {
    for (elem, want) in [
        (MirType::Int(IntWidth::Int128), ["list_push", "list_drop"]),
        (int(), ["list_push_unique", "list_drop_direct"]),
    ] {
        let ty = list(elem.clone());
        let one = MirExpr::new(elem, MirExprKind::Int(1));
        let body = vec![let_new("xs", ty.clone()), op("sal_rt_list_push", "xs", &ty, vec![one]), op("sal_rt_list_drop", "xs", &ty, vec![])];
        check(&rewrite(hand(body)).0, "main", &want);
    }
}
