//! Wave 4C proved integer narrowing (`sal_mir::opt::int_narrow`) on `SAL-MIR`.
//!
//! * bounded `for` counters (literal or `requires`-bounded) and locals derived from them narrow
//!   to `Int32`; private record fields narrow to the smallest width that fits (`Int8` / `Int16`
//!   / `Int32`) and the shared layout shrinks with them;
//! * self-feeding accumulators, possibly overflowing products, unbounded parameters, `edit`-
//!   escaped locals and every record crossing an export, extern, choice or container boundary
//!   keep their 64-bit type and layout;
//! * the rewrite never rebuilds a check-carrying node: with [`carry_proved`], every certified
//!   `SiteNode` stays certified where its node now lives, and every new check is proved;
//! * the narrowed module verifies, and narrowing it again changes nothing.

use sal_core::numeric::IntWidth;
use sal_mir::elide::ProvedNodes;
use sal_mir::facts::FactTrust;
use sal_mir::mir::{MirExprKind, MirFunction, MirModule, MirStmt, MirType, MirVerifyStage, SiteKind, SiteNode, obligation_site_nodes, verify_mir};
use sal_mir::opt::int_narrow::carry_proved;
use sal_mir::opt::{NarrowConfig, NarrowReport, narrow_integers};
use std::collections::BTreeSet;

const CFG: NarrowConfig = NarrowConfig { local_bits: 32, field_bits: 8, stage: MirVerifyStage::Base };

fn lower(src: &str, entries: Option<&[&str]>) -> Result<MirModule, String> {
    let module = sal_core::parse_module(src).map_err(|e| format!("{e}\n{src}"))?;
    sal_core::check_module(&module).map_err(|e| format!("{e}\n{src}"))?;
    sal_mir::lower_module_to_mir(&module, entries).map_err(|e| e.to_string())
}

fn narrowed(src: &str, entries: Option<&[&str]>) -> Result<(MirModule, NarrowReport), String> {
    let mut mir = lower(src, entries)?;
    let report = narrow_integers(&mut mir, &CFG).map_err(|e| e.to_string())?;
    verify_mir(&mir).map_err(|e| format!("narrowed MIR must verify: {e}"))?;
    Ok((mir, report))
}

fn func<'m>(m: &'m MirModule, name: &str) -> Result<&'m MirFunction, String> {
    m.functions.iter().find(|f| f.name == name).ok_or_else(|| format!("no `{name}`"))
}

/// Declared type of local / `for` variable `name` of `f` (first declaration).
fn local_ty(f: &MirFunction, name: &str) -> Option<MirType> {
    fn walk(body: &[MirStmt], name: &str) -> Option<MirType> {
        body.iter().find_map(|s| match s {
            MirStmt::Let { name: n, ty, .. } if n == name => Some(ty.clone()),
            MirStmt::ForRange { var, ty, .. } if var == name => Some(ty.clone()),
            MirStmt::ForRange { body, .. } | MirStmt::While { body, .. } => walk(body, name),
            MirStmt::If { then_body, else_body, .. } => walk(then_body, name).or_else(|| walk(else_body, name)),
            _ => None,
        })
    }
    walk(&f.body, name)
}

fn field_ty(m: &MirModule, rec: &str, field: &str) -> Option<(MirType, u32)> {
    m.records.get(rec)?.fields.iter().find(|f| f.name == field).map(|f| (f.ty.clone(), f.offset))
}

const I32: MirType = MirType::Int(IntWidth::Int32);
const I64: MirType = MirType::Int(IntWidth::Int64);

const LOOPS: &str = "function lit() returns Int\n  var s = 0\n  for i in 0..1000\n    let j = i * 3 + 1\n    s = s + j\n  end\n  return s\nend\n\
function bounded(n: Int) returns Int\n  requires n >= 0 and n <= 100000\n  var s = 0\n  for i in 0..n\n    s = s + i\n  end\n  return s\nend\n\
function open(n: Int) returns Int\n  var s = 0\n  for i in 0..n\n    s = s + i\n  end\n  return s\nend\n\
function wide() returns Int\n  var s = 0\n  for i in 0..1000\n    let big = i * 100000000\n    s = s + big\n  end\n  return s\nend\n\
function bump(edit v: Int) returns Unit\n  v = v + 1\nend\n\
function escaped() returns Int\n  var k = 3\n  bump(edit k)\n  return k\nend\n";

#[test]
fn bounded_counters_and_derived_locals_narrow_unbounded_ones_stay() -> Result<(), String> {
    let (m, report) = narrowed(LOOPS, None)?;
    let ty = |f: &str, x: &str| func(&m, f).ok().and_then(|f| local_ty(f, x));
    assert_eq!((ty("lit", "i"), ty("lit", "j")), (Some(I32), Some(I32)), "{report:?}");
    assert_eq!(ty("bounded", "i"), Some(I32), "a `requires`-bounded counter narrows: {report:?}");
    assert_eq!(ty("open", "i"), Some(I64), "an unbounded counter stays 64-bit");
    assert_eq!(ty("wide", "i"), Some(I32), "the counter itself fits");
    assert_eq!(ty("wide", "big"), Some(I64), "i * 1e8 reaches 9.99e10: stays Int64");
    for f in ["lit", "bounded", "open", "wide"] {
        assert_eq!(ty(f, "s"), Some(I64), "{f}: a self-feeding accumulator is never narrowed");
    }
    assert_eq!(ty("escaped", "k"), Some(I64), "an `edit`-escaped local stays Int64");
    assert!(report.locals.contains(&"lit: i Int64 -> Int32".to_string()), "{report:?}");
    assert!(report.fields.is_empty() && report.notes.is_empty(), "{report:?}");
    Ok(())
}

const RECORDS: &str = "record Cell\n  tiny: Int\n  mid: Int\n  big: Int\n  huge: Int\n  sum: Int\nend\n\
record Wire\n  a: Int\n  b: Int\nend\n\
record Boxed\n  v: Int\nend\n\
function build(k: Int) returns Int\n  requires k >= 0 and k <= 100\n  var c = Cell(tiny: 0, mid: 0, big: 0, huge: 0, sum: 0)\n  \
for i in 0..k\n    c.tiny = i - 50\n    c.mid = i * 300\n    c.big = i * 40000\n    c.huge = i * 30000000\n    c.sum = c.sum + i\n  end\n  \
return c.tiny + c.mid + c.big + c.huge + c.sum\nend\n\
function wire(k: Int) returns Wire\n  return Wire(a: 1, b: 2)\nend\n\
function boxed(n: Int) returns Int\n  effects [alloc]\ndo\n  let xs: List<Boxed> = listNew()\n  listPush(xs, Boxed(v: 7))\n  return listGet(xs, 0).v + n\nend\n";

#[test]
fn private_record_fields_narrow_to_the_smallest_width_and_boundaries_keep_their_abi() -> Result<(), String> {
    let before = lower(RECORDS, None)?;
    let (m, report) = narrowed(RECORDS, None)?;
    let width = |f: &str| field_ty(&m, "Cell", f).map(|(t, _)| t);
    assert_eq!(width("tiny"), Some(MirType::Int(IntWidth::Int8)), "{report:?}");
    assert_eq!(width("mid"), Some(MirType::Int(IntWidth::Int16)), "{report:?}");
    assert_eq!(width("big"), Some(I32), "{report:?}");
    assert_eq!(width("huge"), Some(I64), "99 * 3e7 does not fit Int32");
    assert_eq!(width("sum"), Some(I64), "a self-feeding field is never narrowed");
    let (old, new) = (before.records.get("Cell").map(|r| r.size), m.records.get("Cell").map(|r| r.size));
    assert_eq!((old, new), (Some(40), Some(24)), "1 + 2 + 4 (+1 pad) + 8 + 8 bytes");
    assert_eq!(before.records.get("Wire"), m.records.get("Wire"), "an exported signature's record keeps its ABI");
    assert_eq!(before.records.get("Boxed"), m.records.get("Boxed"), "a container element record keeps its layout");
    assert!(report.fields.contains(&"Cell.tiny Int64 -> Int8".to_string()), "{report:?}");
    Ok(())
}

/// Address of every check-carrying node (and its kind) of every function.
fn site_nodes(m: &MirModule) -> BTreeSet<(SiteNode, SiteKind)> {
    m.functions.iter().flat_map(|f| obligation_site_nodes(f, &|_| 0)).map(|(s, n)| (n, s.kind)).collect()
}

#[test]
fn certified_nodes_follow_their_node_and_every_new_check_is_proved() -> Result<(), String> {
    let mut m = lower(RECORDS, None)?;
    let before = site_nodes(&m);
    // Pretend a backend certified every check of the module before narrowing.
    let mut nodes: ProvedNodes = before.iter().map(|k| (*k, FactTrust::Certified)).collect();
    let report = narrow_integers(&mut m, &CFG).map_err(|e| e.to_string())?;
    assert!(!report.is_empty() && !report.moved.is_empty(), "`c.mid = i * 300` stores an i32 product into an Int16 field: {report:?}");
    carry_proved(&mut nodes, &report);
    let after = site_nodes(&m);
    let uncovered: Vec<_> = after.iter().filter(|k| !nodes.contains_key(k)).collect();
    assert!(uncovered.is_empty(), "every check of the narrowed module is certified or proved: {uncovered:?}");
    // A moved node keeps its kind at its new address, and its old slot keeps no operator fact.
    for (old, new) in &report.moved {
        let kinds: Vec<SiteKind> = before.iter().filter(|(n, _)| n == old).map(|(_, k)| *k).collect();
        assert!(kinds.iter().all(|k| after.contains(&(*new, *k))), "{old:?} -> {new:?} lost {kinds:?}");
        assert!(nodes.keys().all(|(n, k)| n != old || *k == SiteKind::CastOverflow), "stale facts on {old:?}");
    }
    // Without certificates, only the checks the narrowing proved itself are dropped.
    let mut bare = lower(RECORDS, None)?;
    let report = narrow_integers(&mut bare, &CFG).map_err(|e| e.to_string())?;
    let mut own = ProvedNodes::new();
    carry_proved(&mut own, &report);
    assert!(own.keys().all(|k| site_nodes(&bare).contains(k)), "proved facts name real check nodes");
    assert!(own.keys().any(|(_, k)| *k == SiteKind::MulOverflow), "the re-typed `i * 300` is proved: {own:?}");
    let snapshot = m.clone();
    let again = narrow_integers(&mut m, &CFG).map_err(|e| e.to_string())?;
    assert!(again.is_empty(), "a second run narrows nothing: {again:?}");
    assert_eq!(m, snapshot);
    Ok(())
}

#[test]
fn exported_signatures_never_change_and_reads_widen_back() -> Result<(), String> {
    let (m, _) = narrowed(LOOPS, None)?;
    let (orig, narrowed_fns) = (lower(LOOPS, None)?, &m.functions);
    for (a, b) in orig.functions.iter().zip(narrowed_fns) {
        assert_eq!((&a.params, &a.ret), (&b.params, &b.ret), "{}: signature changed", a.name);
    }
    let Some(MirStmt::Return(Some(ret))) = func(&m, "lit")?.body.last() else { return Err("lit must end in a return".into()) };
    assert_eq!(ret.ty, I64, "the exported result stays Int64");
    Ok(())
}

/// The Neon audit counterexamples (Wave 4C fixes): `100 % r` is not `100` for `r` in `[50, 200]`,
/// a `for` head reads `i == end` on exit and `i == start` on an empty range, and a `requires`
/// check never relies on a *later* `requires`.
const NEON: &str = "record Bx\n  x: Int\nend\n\
function remDivzero(r: Int) returns Int\n  requires r >= 50 and r <= 200\n  let x = 100 % r\n  let q = 1000 / x\n  return q\nend\n\
function remOverflow(r: Int) returns Int\n  requires r >= 50 and r <= 200\n  let x = 100 % r\n  let y = -2147483648 + (x - 100)\n  return y\nend\n\
function invExitUb(k: Int) returns Int\n  var s = 0\n  for i in 2147483646..2147483647\n    invariant i + 1 >= 0\n    s = s + 1\n  end\n  return s + k\nend\n\
function invEmptyUb(a: Int) returns Int\n  requires a >= 2147483646 and a <= 2147483647\n  var s = 0\n  for i in a..10\n    invariant i + 1 >= 0\n    s = s + 1\n  end\n  return s\nend\n\
function reqDivzero(n: Int) returns Int\n  requires Bx(x: 100 / n).x >= 0\n  requires n >= 1 and n <= 10\n  return n\nend\n";

/// Type of the left operand of the first `$spec.invariant` comparison in `f`.
fn invariant_lhs_ty(f: &MirFunction) -> Option<MirType> {
    fn walk(body: &[MirStmt]) -> Option<MirType> {
        body.iter().find_map(|s| match s {
            MirStmt::Let { name, value, .. } if name.starts_with("$spec.invariant") => match &value.kind {
                MirExprKind::Binary { lhs, .. } => Some(lhs.ty.clone()),
                _ => None,
            },
            MirStmt::ForRange { body, .. } | MirStmt::While { body, .. } => walk(body),
            _ => None,
        })
    }
    walk(&f.body)
}

#[test]
fn neon_counterexamples_keep_their_wide_checks() -> Result<(), String> {
    let (m, report) = narrowed(NEON, None)?;
    let ty = |f: &str, x: &str| func(&m, f).ok().and_then(|f| local_ty(f, x));
    // P0-1: `x = 100 % r` is in [0, 100], so `1000 / x` may divide by zero and `x - 100` reaches -100.
    assert_eq!(ty("remDivzero", "x"), Some(I32), "{report:?}");
    assert_eq!(ty("remDivzero", "q"), Some(I64), "`1000 / x` keeps its DivZero check: {report:?}");
    assert_eq!(ty("remOverflow", "y"), Some(I64), "-2^31 + (x - 100) leaves Int32: {report:?}");
    // P0-2: the head's `i + 1` reaches 2^31 on exit / on an empty range; the counters still narrow.
    for f in ["invExitUb", "invEmptyUb"] {
        assert_eq!(ty(f, "i"), Some(I32), "{f}: the counter fits Int32: {report:?}");
        assert_eq!(func(&m, f).ok().and_then(invariant_lhs_ty), Some(I64), "{f}: `i + 1` stays Int64: {report:?}");
    }
    // P0-3: `Bx(x: 100 / n)` runs before `requires n >= 1` held.
    assert_eq!(field_ty(&m, "Bx", "x").map(|(t, _)| t), Some(I64), "{report:?}");
    assert!(!report.proved.iter().any(|(_, k)| *k == SiteKind::DivZero), "no division is proved non-zero: {report:?}");
    Ok(())
}

const TREES: &str ="choice Tree\n  Leaf(v: Int)\n  Fork(l: Own<Tree>, r: Own<Tree>)\nend\nrecord Tally\n  n: Int\nend\n\
function leaves(t: Tree) returns Int\n  return match t\n    case Leaf(v)\n      v\n    case Fork(l, r)\n      leaves(unbox(l)) + leaves(unbox(r))\n  end\nend\n\
function count() returns Int\n  var t = Tally(n: 0)\n  for i in 0..100\n    t.n = i\n  end\n  return t.n + leaves(Leaf(v: 1))\nend\n";

#[test]
fn recursive_choices_terminate_and_private_neighbours_still_narrow() -> Result<(), String> {
    // `Tree` reaches itself only through `Own<Tree>` (no record on the cycle).
    let (m, _) = narrowed(TREES, None)?;
    assert_eq!(local_ty(func(&m, "count")?, "i"), Some(I32), "the bounded counter narrows");
    assert_eq!(field_ty(&m, "Tally", "n").map(|(t, _)| t), Some(MirType::Int(IntWidth::Int8)), "`Tally.n` in 0..=99 narrows");
    Ok(())
}
