//! `SAL-7` (SAL 1.1.4) LLVM lowering of multi-word container slots
//! (`docs/design/SAL_1_1_4_CONTAINERS.md` §3, §5, §6): every `InlineWords` container op calls
//! its exact `*_words` twin with `slot_words` constants, writes stage a zeroed buffer packed
//! canonically (only the active choice variant), `ChildKind` tables are passed exactly when the
//! slot holds child handles, and `Word64` slots keep the single-word IR.
//!
//! MIR is built directly (record / choice layouts come from lowering real declarations), then
//! emitted and compiled by clang at `-O3` and `-Oz`. Once the `sal_rt_*_words` runtime is linked
//! into `runtime_symbols`, every case is also linked against `libsal_rt.a` and executed.

mod common;

use common::TempDir;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_core::parse_module;
use sal_mir::mir::{
    MirArm, MirBinding, MirDecFrame, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType,
    lower_module_to_mir,
};
use sal_native::LlvmOptLevel;
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::{compile_mir_llvm_object, emit_mir_llvm_ir, find_clang};
use std::fmt::Write as _;
use std::process::Command;

const DECLS: &str = "record Pt\n  x: Int\n  y: Int32\nend\nrecord Holder\n  xs: List<Int>\n  n: Int\nend\n\
    choice Shape\n  Dot\n  Circle(r: Int)\n  Pair(a: Int128, b: Int)\nend\n\
    choice Bag\n  NoItems\n  Items(xs: List<Int>)\nend\nfunction f() returns Int do return 0 end\n";

const I64: MirType = MirType::Int(IntWidth::Int64);
const U128: MirType = MirType::Int(IntWidth::UInt128);
const BIG: i128 = (1 << 100) + 5;

/// Expected `() -> Int` result of every case function.
const CASES: &[(&str, i64)] = &[
    ("list_pt", 7), ("list_u128", 1), ("map_pt_holder", 5), ("set_u128", 1), ("queue_shape", 11),
    ("pool_pt", 3), ("list_holder", 3), ("list_bag", 1), ("list_int", 5),
];

fn named(n: &str) -> MirType {
    match n {
        "Shape" | "Bag" => MirType::Choice(n.to_string()),
        _ => MirType::Record(n.to_string()),
    }
}

fn cont(family: &str, args: &[MirType]) -> MirType {
    MirType::Container(family.to_string(), args.to_vec())
}

fn int(n: i128, ty: &MirType) -> MirExpr {
    MirExpr::new(ty.clone(), MirExprKind::Int(n))
}

fn local(n: &str, ty: &MirType) -> MirExpr {
    MirExpr::new(ty.clone(), MirExprKind::Local(n.to_string()))
}

fn rt(symbol: &str, ty: &MirType, args: Vec<MirExpr>) -> MirExpr {
    let check_error = ["get", "key_at", "val_at", "get_at", "pop", "peek"].iter().any(|v| symbol.ends_with(v));
    MirExpr::new(ty.clone(), MirExprKind::Runtime { symbol: format!("sal_rt_{symbol}"), args, check_error })
}

fn pt(x: i128, y: i128) -> MirExpr {
    let fields = vec![("x".to_string(), int(x, &I64)), ("y".to_string(), int(y, &MirType::Int(IntWidth::Int32)))];
    MirExpr::new(named("Pt"), MirExprKind::Record { name: "Pt".to_string(), fields })
}

fn field(base: MirExpr, f: &str) -> MirExpr {
    MirExpr::new(I64, MirExprKind::Field { base: Box::new(base), field: f.to_string() })
}

fn let_(name: &str, value: MirExpr) -> MirStmt {
    MirStmt::Let { name: name.to_string(), ty: value.ty.clone(), value }
}

fn ret(e: MirExpr) -> MirStmt {
    MirStmt::Return(Some(e))
}

fn func(name: &str, body: Vec<MirStmt>) -> MirFunction {
    MirFunction {
        name: name.to_string(), params: Vec::new(), ret: I64, pure: false, body,
        dec_frame: MirDecFrame::Skip, keep_decimals: Vec::new(), origin: sal_mir::mir::MirFnOrigin::User, linkage: sal_mir::mir::MirLinkage::Export,
    }
}

/// `if a == b { return 1 } else { return 0 }`.
fn ret_eq(a: MirExpr, b: MirExpr) -> MirStmt {
    let cond = MirExpr::new(MirType::Bool, MirExprKind::Binary { op: BinOp::Eq, lhs: Box::new(a), rhs: Box::new(b) });
    MirStmt::If { cond, then_body: vec![ret(int(1, &I64))], else_body: vec![ret(int(0, &I64))] }
}

/// `(choice tag, variant name)` of `variant` of `choice` in the lowered declarations.
fn variant(mir: &MirModule, choice: &str, variant: &str) -> (i64, String) {
    let c = mir.choices.get(choice).unwrap_or_else(|| panic!("choice {choice}"));
    let v = c.variants.iter().find(|v| v.name == variant || v.name.ends_with(&format!("::{variant}"))).unwrap_or_else(|| panic!("variant {variant}"));
    (v.tag, v.name.clone())
}

fn variant_expr(mir: &MirModule, choice: &str, name: &str, fields: Vec<(&str, MirExpr)>) -> MirExpr {
    let fields = fields.into_iter().map(|(f, e)| (f.to_string(), e)).collect();
    let tag = variant(mir, choice, name).0;
    MirExpr::new(named(choice), MirExprKind::Variant { choice: choice.to_string(), tag, fields })
}

/// A fresh `List<Int>` holding `9` (the single-word path).
fn int_list(name: &str) -> Vec<MirStmt> {
    let li = cont("List", &[I64]);
    vec![let_(name, rt("list_new", &li, vec![])), MirStmt::Expr(rt("list_push", &I64, vec![local(name, &li), int(9, &I64)]))]
}

// @sace-calls func
/// The declarations' module plus one `() -> Int` function per entry of [`CASES`].
#[allow(clippy::too_many_lines)]
fn module() -> MirModule {
    let ast = parse_module(DECLS).unwrap_or_else(|e| panic!("parse: {e}"));
    let mut mir = lower_module_to_mir(&ast, None).unwrap_or_else(|e| panic!("lower: {e}"));
    let (lp, lu, mph) = (cont("List", &[named("Pt")]), cont("List", &[U128]), cont("Map", &[named("Pt"), named("Holder")]));
    let (su, qs, pp) = (cont("Set", &[U128]), cont("Queue", &[named("Shape")]), cont("Pool", &[named("Pt")]));
    let (lh, lb, li) = (cont("List", &[named("Holder")]), cont("List", &[named("Bag")]), cont("List", &[I64]));
    let (pid, xs) = (cont("Id", &[named("Pt")]), || local("xs", &lp));
    let list_pt = vec![
        let_("xs", rt("list_new", &lp, vec![])),
        MirStmt::Expr(rt("list_push", &I64, vec![xs(), pt(40, 2)])),
        MirStmt::Expr(rt("list_push", &I64, vec![xs(), pt(5, 6)])),
        MirStmt::Expr(rt("list_set", &MirType::Bool, vec![xs(), int(1, &I64), pt(7, 8)])),
        let_("q", rt("list_get", &named("Pt"), vec![xs(), int(1, &I64)])),
        MirStmt::Expr(rt("list_drop", &MirType::Bool, vec![xs()])),
        ret(field(local("q", &named("Pt")), "x")),
    ];
    let list_u128 = vec![
        let_("xs", rt("list_new", &lu, vec![])),
        MirStmt::Expr(rt("list_push", &I64, vec![local("xs", &lu), int(BIG, &U128)])),
        let_("v", rt("list_get", &U128, vec![local("xs", &lu), int(0, &I64)])),
        ret_eq(local("v", &U128), int(BIG, &U128)),
    ];
    let holder = |n: i128| {
        let fields = vec![("xs".to_string(), local("inner", &li)), ("n".to_string(), int(n, &I64))];
        MirExpr::new(named("Holder"), MirExprKind::Record { name: "Holder".to_string(), fields })
    };
    let mut map_pt_holder = int_list("inner");
    map_pt_holder.extend([
        let_("m", rt("map_new", &mph, vec![])),
        MirStmt::Expr(rt("map_set", &I64, vec![local("m", &mph), pt(1, 2), holder(5)])),
        let_("has", rt("map_has", &MirType::Bool, vec![local("m", &mph), pt(1, 2)])),
        let_("h", rt("map_get", &named("Holder"), vec![local("m", &mph), pt(1, 2)])),
        let_("k", rt("map_key_at", &named("Pt"), vec![local("m", &mph), int(0, &I64)])),
        MirStmt::Expr(rt("map_drop", &MirType::Bool, vec![local("m", &mph)])),
        ret(field(local("h", &named("Holder")), "n")),
    ]);
    let set_u128 = vec![
        let_("s", rt("set_new", &su, vec![])),
        MirStmt::Expr(rt("set_insert", &I64, vec![local("s", &su), int(BIG, &U128)])),
        MirStmt::Expr(rt("set_insert", &I64, vec![local("s", &su), int(BIG, &U128)])),
        let_("in", rt("set_contains", &MirType::Bool, vec![local("s", &su), int(BIG, &U128)])),
        ret(rt("set_len", &I64, vec![local("s", &su)])),
    ];
    let (circle_tag, circle) = variant(&mir, "Shape", "Circle");
    let queue_shape = vec![
        let_("q", rt("queue_new", &qs, vec![])),
        MirStmt::Expr(rt("queue_push", &I64, vec![local("q", &qs), variant_expr(&mir, "Shape", "Circle", vec![("r", int(11, &I64))])])),
        MirStmt::Expr(rt("queue_push", &I64, vec![local("q", &qs), variant_expr(&mir, "Shape", "Pair", vec![("a", int(BIG, &MirType::Int(IntWidth::Int128))), ("b", int(3, &I64))])])),
        let_("s", rt("queue_pop", &named("Shape"), vec![local("q", &qs)])),
        MirStmt::Match { scrutinee: local("s", &named("Shape")), arms: vec![
            MirArm { pattern: MirPattern::Variant { name: circle, tag: circle_tag, bindings: vec![MirBinding { local: "r".to_string(), field: "r".to_string(), ty: I64 }] }, body: vec![ret(local("r", &I64))] },
            MirArm { pattern: MirPattern::Wildcard, body: vec![ret(int(0, &I64))] },
        ] },
        ret(int(-1, &I64)),
    ];
    let pool_pt = vec![
        let_("p", rt("pool_new", &pp, vec![])),
        let_("b", rt("pool_new_bounded", &pp, vec![int(8, &I64)])),
        let_("id", rt("pool_alloc", &pid, vec![local("p", &pp), pt(3, 4)])),
        let_("v", rt("pool_get", &named("Pt"), vec![local("p", &pp), local("id", &pid)])),
        ret(field(local("v", &named("Pt")), "x")),
    ];
    let mut list_holder = int_list("inner");
    list_holder.extend([
        let_("hs", rt("list_new", &lh, vec![])),
        MirStmt::Expr(rt("list_push", &I64, vec![local("hs", &lh), holder(3)])),
        let_("h", rt("list_get", &named("Holder"), vec![local("hs", &lh), int(0, &I64)])),
        ret(field(local("h", &named("Holder")), "n")),
    ]);
    let mut list_bag = int_list("inner");
    list_bag.extend([
        let_("bs", rt("list_new", &lb, vec![])),
        MirStmt::Expr(rt("list_push", &I64, vec![local("bs", &lb), variant_expr(&mir, "Bag", "Items", vec![("xs", local("inner", &li))])])),
        ret(rt("list_len", &I64, vec![local("bs", &lb)])),
    ]);
    let list_int = vec![
        let_("xs", rt("list_new", &li, vec![])),
        MirStmt::Expr(rt("list_push", &I64, vec![local("xs", &li), int(5, &I64)])),
        ret(rt("list_get", &I64, vec![local("xs", &li), int(0, &I64)])),
    ];
    let bodies = [list_pt, list_u128, map_pt_holder, set_u128, queue_shape, pool_pt, list_holder, list_bag, list_int];
    for ((name, _), body) in CASES.iter().zip(bodies) {
        mir.functions.push(func(name, body));
    }
    mir
}

/// IR text of function `@name` (from `define` to its closing brace).
fn fn_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    let start = ir.find(&format!("@\"{name}\"(")).and_then(|at| ir[..at].rfind("define ")).unwrap_or_else(|| panic!("no fn {name}"));
    let end = ir[start..].find("\n}\n").map_or(ir.len(), |e| start + e);
    &ir[start..end]
}

/// Argument operands of every `call` of `@sym` in `body`, in order.
fn calls(body: &str, sym: &str) -> Vec<Vec<String>> {
    let pat = format!("@\"{sym}\"(");
    body.lines()
        .filter_map(|l| l.find(&pat).map(|at| &l[at + pat.len()..]))
        .map(|rest| rest.rsplit_once(')').map_or(rest, |(a, _)| a).split(", ").map(str::to_string).collect())
        .collect()
}

/// `src` (`ptr %tN`) is a `bytes`-byte buffer zeroed by `llvm.memset` before its first use in `call`.
fn assert_zeroed(body: &str, src: &str, bytes: u32, call: &str) {
    let ptr = src.strip_prefix("ptr ").unwrap_or_else(|| panic!("not a pointer operand: {src}"));
    let memset = format!("@\"llvm.memset.p0.i64\"(ptr align 8 {ptr}, i8 0, i64 {bytes}, i1 false)");
    let (m, c) = (body.find(&memset), body.find(call));
    assert!(m.is_some() && m < c, "staging buffer {ptr} must be zeroed ({bytes} B) before `{call}`:\n{body}");
}

// @sace-calls module
// @sace-calls fn_ir
// @sace-calls calls
// @sace-calls assert_zeroed
/// Every op calls its exact `*_words` twin with `slot_words` constants, zeroed staging buffers
/// and `kinds` only when the slot holds child handles.
#[test]
fn inline_words_ops_call_exact_words_symbols() {
    let ir = emit_mir_llvm_ir(&module(), LlvmOptLevel::O3).unwrap_or_else(|e| panic!("emit: {e}"));
    let body = fn_ir(&ir, "list_pt");
    assert_eq!(calls(body, "sal_rt_list_new_words"), [["i64 2"]]);
    let pushes = calls(body, "sal_rt_list_push_words");
    assert_eq!(pushes.len(), 2);
    for p in &pushes {
        assert_eq!((p.len(), p[2].as_str()), (3, "ptr null"), "{p:?}");
        assert_zeroed(body, &p[1], 16, &format!("{}, {}, ptr null)", p[0], p[1]));
    }
    let set = &calls(body, "sal_rt_list_set_words")[0];
    assert_eq!((set.len(), set[1].as_str(), set[3].as_str()), (4, "i64 1", "ptr null"));
    assert_eq!(calls(body, "sal_rt_list_get_words")[0][1], "i64 1");
    assert_eq!(calls(body, "sal_rt_words_drop").len(), 1);
    assert!(!body.contains("llvm.memcpy"), "Pt has padding: pack field by field, unpack whole words in place:\n{body}");
    assert!(body.contains("sal_rt_take_arith_error"), "a words get checks the sticky error flag like `listGet`");
    let body = fn_ir(&ir, "list_u128");
    assert_eq!(calls(body, "sal_rt_list_new_words"), [["i64 2"]]);
    assert!(body.contains("store i128 1267650600228229401496703205381, ptr") && body.contains("load i128, ptr"), "{body}");
    let body = fn_ir(&ir, "map_pt_holder");
    assert_eq!(calls(body, "sal_rt_map_new_words"), [["i64 2", "i64 2"]]);
    let set = &calls(body, "sal_rt_map_set_words")[0];
    assert!(set.len() == 4 && set[3].starts_with("ptr @.sal.str."), "Holder values pass a constant kinds table: {set:?}");
    assert!(ir.contains("constant [2 x i8] c\"\\01\\00\""), "Holder kinds are [List, Plain]");
    assert_eq!(calls(body, "sal_rt_map_has_words")[0].len(), 2);
    assert_eq!(calls(body, "sal_rt_map_get_words")[0].len(), 3);
    assert_eq!(calls(body, "sal_rt_map_key_at_words")[0][1], "i64 0");
    assert_eq!(calls(body, "sal_rt_list_push")[0].len(), 2, "the inner List<Int> keeps the single-word ABI");
    let body = fn_ir(&ir, "set_u128");
    assert_eq!(calls(body, "sal_rt_set_new_words"), [["i64 2"]]);
    assert!(calls(body, "sal_rt_set_insert_words").iter().all(|a| a.len() == 2), "sets never pass kinds");
    assert_eq!((calls(body, "sal_rt_set_contains_words").len(), calls(body, "sal_rt_words_len").len()), (1, 1));
    let body = fn_ir(&ir, "pool_pt");
    assert_eq!(calls(body, "sal_rt_pool_new_words"), [["i64 2", "i64 -1"]]);
    assert_eq!(calls(body, "sal_rt_pool_new_bounded_words"), [["i64 2", "i64 8"]], "a bounded pool traps on a negative capacity");
    assert_eq!(calls(body, "sal_rt_pool_alloc_words")[0][2], "ptr null");
    assert_eq!(calls(body, "sal_rt_pool_get_words")[0].len(), 3);
    let body = fn_ir(&ir, "list_holder");
    assert!(calls(body, "sal_rt_list_push_words")[0][2].starts_with("ptr @.sal.str."), "{body}");
    let body = fn_ir(&ir, "list_int");
    assert!(!body.contains("_words"), "List<Int> stays on the single-word path:\n{body}");
    assert_eq!((calls(body, "sal_rt_list_push").len(), calls(body, "sal_rt_list_get").len()), (1, 1));
}

// @sace-calls module
// @sace-calls fn_ir
// @sace-calls calls
// @sace-calls assert_zeroed
/// Choices pack their tag and only the active variant; a choice holding child handles fills
/// its kinds table by an active-variant walk; an over-aligned result is copied out by size.
#[test]
fn choices_pack_active_variant_and_walk_kinds() {
    let ir = emit_mir_llvm_ir(&module(), LlvmOptLevel::Oz).unwrap_or_else(|e| panic!("emit: {e}"));
    let body = fn_ir(&ir, "queue_shape");
    assert_eq!(calls(body, "sal_rt_queue_new_words"), [["i64 6"]]);
    let pushes = calls(body, "sal_rt_queue_push_words");
    assert_eq!(pushes.len(), 2);
    for p in &pushes {
        assert_eq!(p[2], "ptr null");
        assert_zeroed(body, &p[1], 48, &format!("{}, {}, ptr null)", p[0], p[1]));
    }
    assert!(body.contains("words_arm"), "a choice is packed through its active variant only:\n{body}");
    let pop = &calls(body, "sal_rt_queue_pop_words")[0];
    assert_eq!(pop.len(), 2);
    let out = pop[1].trim_start_matches("ptr ");
    assert!(body.contains(&format!("ptr align 16 {out}, i64 48, i1 false)")), "Shape (align 16) is copied out by its 48-byte size:\n{body}");
    let body = fn_ir(&ir, "list_bag");
    let push = &calls(body, "sal_rt_list_push_words")[0];
    assert!(push[2].starts_with("ptr %t"), "Bag kinds depend on the active variant: {push:?}");
    assert!(body.contains("kinds_arm") && body.contains("store i8 1, ptr"), "{body}");
    assert_zeroed(body, &push[1], 16, &format!("{}, {}, {})", push[0], push[1], push[2]));
}

/// C `main` calling case `argv[1]` and printing its result.
fn harness() -> String {
    let mut out = String::from("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n");
    for (name, _) in CASES {
        let _ = writeln!(out, "extern int64_t {name}(void);");
    }
    out.push_str("int main(int argc, char **argv) {\n  int64_t r = -999;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {\n");
    for (idx, (name, _)) in CASES.iter().enumerate() {
        let _ = writeln!(out, "    case {idx}: r = {name}(); break;");
    }
    out.push_str("    default: return 99;\n  }\n  printf(\"%lld\\n\", (long long)r);\n  return 0;\n}\n");
    out
}

// @sace-calls module
// @sace-calls harness
/// The IR verifies and compiles under clang at `-O3` and `-Oz`; with the words runtime present,
/// every case links against `libsal_rt.a` and returns its expected value at both levels.
#[test]
fn words_ir_compiles_and_runs_at_o3_and_oz() {
    if find_clang().is_none() {
        eprintln!("skipping: no clang found");
        return;
    }
    let mir = module();
    let objects: Vec<_> = [LlvmOptLevel::O3, LlvmOptLevel::Oz]
        .into_iter()
        .map(|opt| (opt, compile_mir_llvm_object(&mir, opt).unwrap_or_else(|e| panic!("clang {opt:?}: {e}")).object_bytes))
        .collect();
    let has_words_rt = sal_native::runtime::runtime_symbols().iter().any(|(s, _)| *s == "sal_rt_list_push_words");
    if !has_words_rt {
        eprintln!("words runtime not linked yet: IR compiled, execution skipped");
        return;
    }
    let dir = TempDir::new("llvm_container_words");
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).unwrap_or_else(|e| panic!("libsal_rt.a: {e}"));
    for (opt, bytes) in objects {
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        std::fs::write(&obj, bytes).unwrap_or_else(|e| panic!("write object: {e}"));
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, &harness(), &exe).unwrap_or_else(|e| panic!("link {opt:?}: {e}"));
        for (idx, (name, want)) in CASES.iter().enumerate() {
            let out = Command::new(&exe).arg(idx.to_string()).output().unwrap_or_else(|e| panic!("run {name}: {e}"));
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success(), "{opt:?} {name} trapped ({:?}): {}", out.status, String::from_utf8_lossy(&out.stderr));
            assert_eq!(text.trim().parse::<i64>().ok(), Some(*want), "{opt:?} {name}");
        }
    }
}
