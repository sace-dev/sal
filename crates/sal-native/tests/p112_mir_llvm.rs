//! Phase 1.1.2 through monomorphization, `SAL-MIR` and the LLVM IR backend (`clang -O3` and
//! `clang -Oz`, linked against `libsal_rt.a`): generics with `Option` / `Result` / `try` and
//! their helpers, a 10,000-node `Own<Node>` list (built, deep-cloned, summed, mutated, dropped,
//! ending with zero live runtime allocations), structural `==` / `<` / `hash` pinned to the
//! interpreter's word stream, typed and legacy deterministic containers with their traps, and
//! zero-allocation `Slice` / `StrSlice` views with bounds traps.

use sal_native::llvm::find_clang;
use sal_mir::mir::{lower_module_to_mir, verify_mir};
use sal_native::runtime::{sal_rt_hash_init, sal_rt_hash_mix};
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};
use sal_core::ast::Module;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

mod common;
mod p112_mir_llvm_sal;

use common::{TempDir, check_sal};
use p112_mir_llvm_sal::{
    CONTAINERS_MORE_SAL, CONTAINERS_SAL, DEC_HASH_SAL, INFER_FIX_SAL, MONO_FIX_SAL, NODE_SAL, OWN_EDGE_SAL, OWN_FIX_SAL, PIPELINE_SAL,
    SLICES_SAL, STRUCTURAL_MORE_SAL, STRUCTURAL_SAL, VIEW_FIX_SAL,
};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Exp {
    V(i64),
    Trap,
}

type Case = (&'static str, &'static [i64], Exp);

fn harness(cases: &[Case]) -> String {
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (idx, (name, args, _)) in cases.iter().enumerate() {
        decls.insert(*name, vec!["int64_t"; args.len()].join(", "));
        let call: Vec<String> = args.iter().map(|a| format!("{a}LL")).collect();
        let _ = writeln!(body, "    case {idx}: r = {name}({}); break;", call.join(", "));
    }
    let mut out = String::from(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         static void on_trap(int sig) { _Exit(128 + sig); }\n",
    );
    for (name, params) in decls {
        let params = if params.is_empty() { "void".to_string() } else { params };
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  signal(SIGILL, on_trap); signal(SIGABRT, on_trap);\n\
         \x20 signal(SIGFPE, on_trap);\n#ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
         \x20 int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         \x20 printf(\"%lld\\n\", (long long)r);\n  return 0;\n}}\n"
    );
    out
}

fn outcome(exe: &Path, idx: usize) -> Exp {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Exp::V(text.trim().parse().unwrap_or_else(|_| panic!("bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => Exp::Trap,
        other => panic!("{} case {idx} crashed ({other:?}): {}", exe.display(), String::from_utf8_lossy(&out.stderr)),
    }
}

/// Check, lower (MIR verified), then build with LLVM `-O3` and `-Oz` linked against
/// `libsal_rt.a` and pin every case.
fn run_native(label: &str, src: &str, cases: &[Case]) {
    run_module(label, &check_sal(src), cases);
}

/// [`run_native`] over an already parsed (and possibly unchecked) module.
fn run_module(label: &str, module: &Module, cases: &[Case]) {
    let mir = lower_module_to_mir(module, None).unwrap_or_else(|e| panic!("{label}: lower: {e}"));
    verify_mir(&mir).unwrap_or_else(|e| panic!("{label}: verify: {e}"));
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
    let c_main = harness(cases);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, &c_main, &exe)
            .unwrap_or_else(|e| panic!("link {label}/{opt:?}: {e}\n{}", art.ir));
        for (idx, (name, args, exp)) in cases.iter().enumerate() {
            assert_eq!(outcome(&exe, idx), *exp, "{label}: {opt:?} {name}{args:?}");
        }
    }
}

#[test]
fn generics_option_result_try_and_helpers_run_natively() {
    let cases: &[Case] = &[
        ("pipeline", &[3, 4], Exp::V(34)), ("pipeline", &[0, 0], Exp::V(0)), ("pipeline", &[5, 9], Exp::V(-250)),
        ("pipeline", &[-1, 2], Exp::V(-99)), ("pipeline", &[2, 12], Exp::V(-302)),
        ("options", &[8], Exp::V(1125)), ("options", &[2], Exp::V(61)), ("options", &[3], Exp::V(63)), ("options", &[-4], Exp::V(98)),
        ("unboxedSum", &[4], Exp::V(12)), ("unboxedSum", &[3], Exp::V(3)),
    ];
    run_native("p112_generics", PIPELINE_SAL, cases);
}

#[test]
fn own_list_of_ten_thousand_nodes_clones_sums_mutates_and_drops() {
    let cases: &[Case] = &[
        ("ownLeaks", &[10_000], Exp::V(10_100)), ("ownLeaks", &[0], Exp::V(0)), ("ownLeaks", &[1], Exp::V(101)),
        ("liveDuring", &[10_000], Exp::V(20_000)),
    ];
    run_native("p112_own", NODE_SAL, cases);
}

#[test]
fn own_scalars_arrays_trees_loops_and_joins_release_every_box() {
    let cases: &[Case] = &[
        ("scalars", &[3], Exp::V(151_614)), ("arrays", &[1], Exp::V(143_044)), ("arrays", &[5], Exp::Trap),
        ("arrays", &[-1], Exp::Trap), ("flow", &[5], Exp::V(82_090_005)), ("flow", &[10], Exp::V(82_140_010)),
        ("flow", &[0], Exp::V(82_000_000)), ("edgeLeaks", &[5], Exp::V(0)), ("edgeLeaks", &[0], Exp::V(0)),
    ];
    run_native("p112_own_edges", OWN_EDGE_SAL, cases);
}

/// The interpreter's structural hash word stream folded with the runtime mixer.
fn hash_words(words: &[i64]) -> Exp {
    Exp::V(words.iter().fold(sal_rt_hash_init(), |acc, w| sal_rt_hash_mix(acc, *w)))
}

#[test]
fn structural_eq_ord_and_hash_match_the_interpreter() {
    let tag = |v: i64| hash_words(&[1, 120, 15, 0, 1, 1, i64::from(v > 0), 1, v]);
    let cases: Vec<Case> = vec![
        ("hashP", &[9, 1], hash_words(&[1, 9])), ("hashP", &[-5, 7], hash_words(&[7, -5])),
        ("hashShape", &[0, 0], hash_words(&[0])), ("hashShape", &[1, 5], hash_words(&[1, 5])),
        ("hashShape", &[2, 7], hash_words(&[2, 7])), ("hashShape", &[2, -7], hash_words(&[2, -7])),
        ("hashTag", &[3], tag(3)), ("hashTag", &[-1], tag(-1)),
        ("hashText", &[0], hash_words(&[0])), ("hashText", &[1], hash_words(&[2, 97, 98])),
        ("hashWide", &[0], hash_words(&[-1])), ("hashWide", &[1], hash_words(&[-2])),
        ("hashWide", &[2], hash_words(&[0])), ("hashWide", &[5], hash_words(&[5, 2, 3])),
        ("hashDec", &[0], hash_words(&[1, 0, 0])), ("hashDec", &[1], hash_words(&[1, 0, 0])),
        ("hashDec", &[2], hash_words(&[-25, -1, 1])), ("decEq", &[], Exp::V(1)),
        ("cmpP", &[9, 1, 0, 2], Exp::V(-1)), ("cmpP", &[5, 3, 5, 3], Exp::V(0)), ("cmpP", &[2, 3, 1, 3], Exp::V(1)),
        ("cmpShape", &[0, 0, 1, -100], Exp::V(-1)), ("cmpShape", &[1, 9, 2, 1], Exp::V(-1)),
        ("cmpShape", &[2, 5, 2, 5], Exp::V(0)), ("cmpShape", &[1, 9, 1, 2], Exp::V(1)), ("cmpText", &[0], Exp::V(1)),
        ("ownEq", &[50], Exp::V(11)), ("ownEq", &[0], Exp::V(11)), ("hashLink", &[4], hash_words(&[1, 4, 0])),
    ];
    run_native("p112_structural", &format!("{STRUCTURAL_SAL}{STRUCTURAL_MORE_SAL}"), &cases);
}

#[test]
fn typed_and_legacy_containers_run_and_trap_natively() {
    let cases: &[Case] = &[
        ("typedMap", &[4], Exp::V(41_021)), ("typedMap", &[1], Exp::Trap),
        ("mapMiss", &[5], Exp::V(50)), ("mapMiss", &[6], Exp::Trap), ("mapAt", &[0], Exp::V(9)), ("mapAt", &[1], Exp::Trap),
        ("typedSet", &[0], Exp::V(7197)), ("typedSet", &[1], Exp::V(22_197)), ("typedSet", &[2], Exp::Trap), ("typedSet", &[-1], Exp::Trap),
        ("typedQueue", &[5], Exp::V(-100)), ("typedQueue", &[3], Exp::V(-30)), ("typedQueue", &[0], Exp::Trap),
        ("emptyPop", &[1], Exp::V(1)), ("emptyPop", &[0], Exp::Trap), ("emptyPeek", &[5], Exp::V(5)), ("emptyPeek", &[0], Exp::Trap),
        ("typedList", &[0], Exp::V(605)), ("typedList", &[1], Exp::V(-895)), ("typedList", &[2], Exp::Trap),
        ("typedPool", &[0], Exp::V(400_091)), ("legacy", &[2], Exp::V(5_110_204_041)),
        ("legacyTrap", &[0], Exp::V(3)), ("legacyTrap", &[1], Exp::Trap),
    ];
    run_native("p112_containers", &format!("{CONTAINERS_SAL}{CONTAINERS_MORE_SAL}"), cases);
}

#[test]
fn unstorable_and_unordered_container_elements_fail_closed() {
    let rejected = [
        ("record Pt\n  x: Int\n  b: Bytes\nend\nfunction f() returns Int effects [alloc]\n  let xs: List<Pt> = listNew()\n  return listLength(xs)\nend\n", "Bytes"),
        ("function f() returns Int effects [alloc]\n  let s: Set<String> = setNew()\n  return setLength(s)\nend\n", "map keys and set elements"),
        ("function f() returns Int effects [alloc]\n  let m: Map<String, Int> = mapNew()\n  return mapLength(m)\nend\n", "map keys and set elements"),
        ("function f() returns Int effects [alloc]\n  let q: Queue<Decimal> = queueNew()\n  return queueLength(q)\nend\n", "frame-scoped"),
    ];
    for (src, needle) in rejected {
        let module = check_sal(src);
        let err = lower_module_to_mir(&module, None).map(|_| ()).expect_err("container element must be rejected");
        assert!(err.to_string().contains(needle), "{err}");
    }
    // SAL-7: multi-word elements (records, choices, `UInt128` keys) lower and verify.
    let accepted = "record Pt\n  x: Int\n  y: Int\nend\nchoice Mode\n  Off\n  On(level: UInt128)\nend\n\
function f() returns Int effects [alloc]\n  let xs: List<Pt> = listNew()\n  listPush(xs, Pt(x: 1, y: 2))\n\
  let m: Map<UInt128, Pt> = mapNew()\n  mapSet(m, 5, listGet(xs, 0))\n  let q: Queue<Mode> = queueNew()\n  queuePush(q, On(level: 3))\n\
  let s: Set<UInt128> = setNew()\n  setInsert(s, 7)\n  return listLength(xs) + mapGet(m, 5).y + queueLength(q) + setLength(s)\nend\n";
    let mir = lower_module_to_mir(&check_sal(accepted), None).unwrap_or_else(|e| panic!("multi-word elements must lower: {e}"));
    verify_mir(&mir).unwrap_or_else(|e| panic!("multi-word elements must verify: {e}"));
}

#[test]
fn slices_and_str_slices_read_without_allocation_and_trap_out_of_bounds() {
    let cases: &[Case] = &[
        ("arrSlice", &[1, 4], Exp::V(903)), ("arrSlice", &[0, 5], Exp::V(1505)), ("arrSlice", &[2, 2], Exp::V(0)),
        ("arrSlice", &[3, 2], Exp::Trap), ("arrSlice", &[-1, 2], Exp::Trap), ("arrSlice", &[0, 6], Exp::Trap),
        ("nestedSlice", &[0], Exp::V(20)), ("nestedSlice", &[2], Exp::V(40)), ("nestedSlice", &[3], Exp::Trap),
        ("sliceAt", &[2], Exp::V(9)), ("sliceAt", &[3], Exp::Trap), ("sliceAt", &[-1], Exp::Trap),
        ("listSlice", &[1, 4], Exp::V(143)), ("listSlice", &[0, 6], Exp::V(556)), ("listSlice", &[4, 7], Exp::Trap),
        ("listSliceAt", &[0], Exp::V(5)), ("listSliceAt", &[1], Exp::Trap),
        ("pointSlice", &[0], Exp::V(3034)), ("pointSlice", &[1], Exp::V(3056)), ("pointSlice", &[2], Exp::Trap),
        ("strView", &[6, 11], Exp::V(5119)), ("strView", &[0, 5], Exp::V(5104)), ("strView", &[6, 12], Exp::Trap),
        ("strView", &[5, 4], Exp::Trap), ("strView", &[11, 11], Exp::Trap),
        ("strSame", &[3], Exp::V(1)), ("strSame", &[1], Exp::V(0)), ("strSame", &[4], Exp::Trap),
        ("strByte", &[0], Exp::V(120)), ("strByte", &[1], Exp::V(121)), ("strByte", &[2], Exp::Trap), ("strByte", &[-1], Exp::Trap),
        ("strLens", &[0], Exp::V(10)),
    ];
    run_native("p112_slices", SLICES_SAL, cases);
}

/// P0-1 (`old` snapshots own their value), P0-2 (earlier `Own` siblings and `take`-moved locals
/// are dropped when a later `try` exits), P0-3 (borrowed snapshots are deep-cloned before a
/// mutating sibling), P0-5 (`arrayLength` of a fresh `Own` array), P1-3 (`arraySet` on a record
/// field array of `Own`) and P1-4 (`assertEq` on pool ids): exact values and zero live boxes.
#[test]
fn redteam_own_paths_release_every_box_on_every_exit() {
    let cases: &[Case] = &[
        ("oldSnapLeaks", &[0], Exp::V(22_000)), ("oldSnapLeaks", &[3], Exp::V(25_000)),
        ("leakOnTry", &[0], Exp::V(-90_909_000)), ("leakOnTry", &[3], Exp::V(40_408_000)),
        ("uafArrayGet", &[0], Exp::V(50_600)), ("uafLeaks", &[1], Exp::V(50_601_000)),
        ("lenFresh", &[0], Exp::V(2)), ("lenLeaks", &[0], Exp::V(2000)), ("lenLeaks", &[5], Exp::V(7000)),
        ("holderLeaks", &[1], Exp::V(194_000)), ("holderLeaks", &[0], Exp::V(42_000)), ("holderSet", &[2], Exp::Trap),
        ("idEq", &[0], Exp::V(10)), ("idEq", &[3], Exp::Trap),
    ];
    run_native("p112_redteam_own", OWN_FIX_SAL, cases);
}

/// P1-1 (no `__sal_*` capture or item collision), P1-2 (`unwrapOr` compound defaults keep
/// `Int32`) and P1-5 (unannotated `Option` branch joins and `c == Empty` on a user generic).
#[test]
fn redteam_mono_hygiene_and_contextual_typing_run_natively() {
    let cases: &[Case] = &[
        ("capture", &[5], Exp::V(47)), ("capture", &[0], Exp::V(-3)), ("itemClash", &[3], Exp::V(304)),
        ("unwrapCompound", &[0], Exp::V(6)), ("unwrapCompound", &[4], Exp::V(8)),
    ];
    run_native("p112_redteam_mono", MONO_FIX_SAL, cases);
    let infer: &[Case] = &[
        ("inferBranch", &[0], Exp::V(-107)), ("inferBranch", &[3], Exp::V(306)),
        ("genericEq", &[0], Exp::V(1)), ("genericEq", &[5], Exp::V(2)),
    ];
    let parsed = sal_core::parse_module(INFER_FIX_SAL).unwrap_or_else(|e| panic!("parse: {e}"));
    let mono = sal_mir::monomorphize_module(&parsed).unwrap_or_else(|e| panic!("monomorphize: {e}"));
    sal_core::check_module(&mono).unwrap_or_else(|e| panic!("the monomorphized output must type-check: {e}"));
    run_module("p112_redteam_infer", &parsed, infer);
}

/// The body of `define ... @<name>(` in `ir`.
fn ir_function<'a>(ir: &'a str, name: &str) -> &'a str {
    let symbol = format!("@\"{name}\"(");
    let head = ir.lines().find(|l| l.starts_with("define") && l.contains(&symbol)).unwrap_or_else(|| panic!("no `{name}` in\n{ir}"));
    let start = ir.find(head).unwrap_or(0);
    let end = ir[start..].find("\n}").map_or(ir.len(), |e| start + e);
    &ir[start..end]
}

/// P0-6 (an `edit` array sliced after a write reads the new value at `-O3` / `-Oz`: no
/// `nocapture` on a sliced pointer parameter, no `ptrtoint` / `inttoptr` round-trip) and P2-1
/// (`subSlice` length after its range check, `take`-unbox detach checks the runtime error flag).
#[test]
fn redteam_slice_provenance_and_detach_checks() {
    let cases: &[Case] = &[
        ("sliceEdited", &[7], Exp::V(4207)), ("subRange", &[1, 3], Exp::V(2)), ("subRange", &[0, 5], Exp::V(5)),
        ("subRange", &[-9_223_372_036_854_775_807, 9_223_372_036_854_775_807], Exp::Trap),
        ("subRange", &[3, 2], Exp::Trap), ("subRange", &[2, 6], Exp::Trap), ("detach", &[4], Exp::V(43)), ("detachLeaks", &[4], Exp::V(43_000)),
    ];
    run_native("p112_redteam_views", VIEW_FIX_SAL, cases);
    let ir = sal_native::emit_module_llvm_ir(&check_sal(VIEW_FIX_SAL), None).expect("emit LLVM IR");
    assert!(!ir.contains("ptrtoint") && !ir.contains("inttoptr"), "{ir}");
    let sliced = ir_function(&ir, "editThenSlice");
    let head = sliced.lines().next().unwrap_or_default();
    assert!(!head.contains("nocapture") && head.contains("noalias"), "{head}");
    let sub = ir_function(&ir, "subRange");
    let (check, len) = (sub.find("or i1").expect("range check"), sub.find("sub nsw i64").expect("length"));
    assert!(check < len, "`subSlice` length computed before its range check:\n{sub}");
    // detachLeaks calls the private implementation through the SAL ABI.
    let det = ir_function(&ir, ".sal.body.detach");
    let take = det.find("sal_rt_own_take_child").expect("detach");
    let checked = det[take..].find("sal_rt_take_arith_error").expect("error check after detach");
    let dropped = det[take..].find("sal_rt_own_drop").expect("box drop after detach");
    assert!(checked < dropped, "{det}");
}

/// The interpreter's `Decimal` hash words: trailing zeros stripped, then `[lo, hi, scale]`.
fn dec_words(mut m: i128, mut scale: i64) -> Exp {
    while scale > 0 && m % 10 == 0 {
        m /= 10;
        scale -= 1;
    }
    let bits = m.cast_unsigned();
    let word = |w: u128| u64::try_from(w & u128::from(u64::MAX)).unwrap_or(0).cast_signed();
    hash_words(&[word(bits), word(bits >> 64), scale])
}

/// P0-7: `Decimal` hashing never traps on a mantissa above `Int` before normalization, agrees
/// across equal values (`1e18 == 1e18.0`, `-0.0 == 0.0`) and matches the interpreter.
#[test]
fn redteam_decimal_hash_matches_interpreter_without_overflow() {
    let cases: &[Case] = &[
        ("decHashBig", &[0], Exp::V(1)), ("decHashZero", &[0], Exp::V(1)), ("decLeaks", &[0], Exp::V(2000)),
        ("decHashWide", &[0], dec_words(100_000_000_000_000_000_001, 20)),
        ("decHashWide", &[1], dec_words(10_000_000_000_000_000_000, 1)), ("decHashWide", &[2], dec_words(0, 1)),
    ];
    run_native("p112_redteam_dec_hash", DEC_HASH_SAL, cases);
}

/// P0-4 defense in depth: `verify_mir` rejects an `asSlice` of an array rvalue / compiler
/// temporary and a view stored beyond the scope of the array it borrows.
#[test]
fn redteam_verify_rejects_array_views_outliving_their_storage() {
    use sal_mir::mir::{MirDecFrame, MirExpr, MirExprKind, MirFunction, MirModule, MirPlace, MirStmt, MirType, ViewOp};
    use sal_core::numeric::IntWidth;
    let int = MirType::Int(IntWidth::Int64);
    let arr_ty = MirType::Array(Box::new(int.clone()), 2);
    let slice_ty = MirType::Slice(Box::new(int.clone()));
    let lit = || MirExpr::new(arr_ty.clone(), MirExprKind::ArrayLit(vec![MirExpr::new(int.clone(), MirExprKind::Int(1)); 2]));
    let local = |n: &str, ty: &MirType| MirExpr::new(ty.clone(), MirExprKind::Local(n.to_string()));
    let view = |op, args| MirExpr::new(if op == ViewOp::AsSlice { slice_ty.clone() } else { int.clone() }, MirExprKind::View { op, args });
    let module = |body: Vec<MirStmt>| MirModule {
        functions: vec![MirFunction { name: "f".into(), params: Vec::new(), ret: int.clone(), pure: true, body, dec_frame: MirDecFrame::Skip, keep_decimals: Vec::new(), origin: sal_mir::mir::MirFnOrigin::User, linkage: sal_mir::mir::MirLinkage::Export }],
        ..MirModule::default()
    };
    let len_of = |s: MirExpr| MirStmt::Return(Some(view(ViewOp::SliceLength, vec![s])));
    let rvalue = module(vec![len_of(view(ViewOp::AsSlice, vec![lit()]))]);
    let temp = module(vec![
        MirStmt::Let { name: "$t".into(), ty: arr_ty.clone(), value: lit() },
        len_of(view(ViewOp::AsSlice, vec![local("$t", &arr_ty)])),
    ]);
    let escape = |inner: &str| {
        let (outer_arr, inner_arr) = (MirStmt::Let { name: "a".into(), ty: arr_ty.clone(), value: lit() }, MirStmt::Let { name: "b".into(), ty: arr_ty.clone(), value: lit() });
        let place = MirPlace { local: "s".into(), fields: Vec::new(), ty: slice_ty.clone() };
        let assign = MirStmt::Assign { place, value: view(ViewOp::AsSlice, vec![local(inner, &arr_ty)]) };
        module(vec![
            outer_arr,
            MirStmt::Let { name: "s".into(), ty: slice_ty.clone(), value: view(ViewOp::AsSlice, vec![local("a", &arr_ty)]) },
            MirStmt::If { cond: MirExpr::new(MirType::Bool, MirExprKind::Bool(true)), then_body: vec![inner_arr, assign], else_body: Vec::new() },
            len_of(local("s", &slice_ty)),
        ])
    };
    for (label, bad) in [("rvalue", rvalue), ("temporary", temp), ("escape", escape("b"))] {
        let err = verify_mir(&bad).expect_err(label);
        assert!(err.to_string().contains("asSlice") || err.to_string().contains("outlives"), "{label}: {err}");
    }
    verify_mir(&escape("a")).expect("a view of a same-scope array is fine");
}
