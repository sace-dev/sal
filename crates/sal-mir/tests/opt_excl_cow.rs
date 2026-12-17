//! Wave 4B-2: the intra-procedural `Exclusive` `Own<T>` analysis (`sal_mir::excl_cow`). A
//! freshly allocated box consumed by `unbox(take ..)` (in a sequence, a loop body, after peeks)
//! is certified `rc == 1`; a snapshot (`let s = b`), a clone on one branch of an `if` / `match`,
//! a loop-carried clone, a call argument, an `edit` place, a parameter and a detached child
//! all fail closed. The analysis runs on the native MIR the backends emit.

use sal_core::{check_module, parse_module};
use sal_mir::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirStmt};
use sal_mir::excl_cow::{analyze_function, analyze_module, certify_exclusive_boxes};

const SRC: &str = "choice Tree
  Tip
  Node(l: Own<Tree>, v: Int, r: Own<Tree>)
end
record Cell
  v: Int
  next: Own<Int>
end
function peekV(b: Own<Cell>) returns Int
  return unbox(b).v
end
function bump(edit b: Own<Cell>) returns Unit effects [alloc]
  b = own(Cell(v: 1, next: own(2)))
  return
end
function fresh(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(n)))
  let c = unbox(take b)
  return c.v
end
function churn(n: Int) returns Int effects [alloc]
  var acc = 0
  for i in 0..n
    let b = own(Cell(v: i, next: own(i)))
    let c = unbox(take b)
    acc = acc + c.v
  end
  return acc
end
function peeked(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(n)))
  let p = unbox(b).v
  let c = unbox(take b)
  return c.v + p
end
function tree(n: Int) returns Int effects [alloc]
  let t = own(Node(l: own(Tip), v: n, r: own(Tip)))
  let u = unbox(take t)
  return match u
    case Tip
      0
    case Node(l, v, r)
      v
  end
end
function nest(n: Int) returns Int effects [alloc]
  let o = own(own(n))
  let inner = unbox(take o)
  return unbox(take inner)
end
function snap(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(1)))
  let s = b
  let c = unbox(take b)
  return c.v + unbox(s).v
end
function cond(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(1)))
  var r = 0
  if n > 0
    let s = b
    r = unbox(s).v
  end
  let c = unbox(take b)
  return c.v + r
end
function arm(t: Tree) returns Int effects [alloc]
  let b = own(Cell(v: 1, next: own(1)))
  var r = 0
  match t
    case Tip
      r = 1
    case Node(l, v, x)
      let s = b
      r = unbox(s).v
  end
  let c = unbox(take b)
  return c.v + r
end
function carried(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(n)))
  var keep = 0
  for i in 0..n
    let s = b
    keep = keep + unbox(s).v
  end
  let c = unbox(take b)
  return c.v + keep
end
function passed(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(n)))
  let k = peekV(b)
  let c = unbox(take b)
  return c.v + k
end
function edited(n: Int) returns Int effects [alloc]
  var b = own(Cell(v: n, next: own(n)))
  bump(edit b)
  let c = unbox(take b)
  return c.v
end
function param(take b: Own<Cell>) returns Int effects [alloc]
  let c = unbox(take b)
  return c.v
end
";

/// `SRC` checked, lowered and run through the native ownership steps the backends emit from.
fn native() -> MirModule {
    let module = parse_module(SRC).expect("parse");
    check_module(&module).expect("check");
    let mut mir = sal_mir::lower_module_to_mir(&module, None).expect("lower");
    sal_mir::mir::own_pass::apply_direct_ownership(&mut mir).expect("own pass");
    sal_mir::mir::own_pass::insert_scope_releases(&mut mir);
    mir
}

fn func<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions.iter().find(|f| f.name == name).expect("function")
}

/// The boxed locals of every consuming `unbox(take ..)` of `body`.
fn take_locals(body: &[MirStmt]) -> Vec<String> {
    fn expr(e: &MirExpr, out: &mut Vec<String>) {
        if let MirExprKind::Unbox { boxed, take: true } = &e.kind
            && let MirExprKind::Local(x) = &boxed.kind
        {
            out.push(x.clone());
        }
        match &e.kind {
            MirExprKind::Unbox { boxed, .. } | MirExprKind::OwnNew(boxed) | MirExprKind::DeepClone(boxed) | MirExprKind::Field { base: boxed, .. } => expr(boxed, out),
            MirExprKind::Binary { lhs, rhs, .. } => {
                expr(lhs, out);
                expr(rhs, out);
            }
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, v)| expr(v, out)),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for s in body {
        match s {
            MirStmt::Let { value, .. } | MirStmt::Assign { value, .. } | MirStmt::Expr(value) | MirStmt::Return(Some(value)) => expr(value, &mut out),
            MirStmt::If { then_body, else_body, .. } => {
                out.extend(take_locals(then_body));
                out.extend(take_locals(else_body));
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => out.extend(take_locals(body)),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| out.extend(take_locals(&a.body))),
            _ => {}
        }
    }
    out
}

#[test]
fn fresh_boxes_consumed_in_sequences_and_loops_are_certified() {
    let mir = native();
    for name in ["fresh", "churn", "peeked", "tree"] {
        let f = func(&mir, name);
        let takes = take_locals(&f.body);
        let certified: Vec<String> = analyze_function(f).into_iter().collect();
        assert_eq!(takes.len(), 1, "{name}: one take site: {takes:?}");
        assert_eq!(certified, takes, "{name}: the fresh box's take is certified");
    }
}

#[test]
fn a_detached_child_is_not_certified_but_its_fresh_parent_is() {
    let mir = native();
    let f = func(&mir, "nest");
    let takes = take_locals(&f.body);
    let certified: Vec<String> = analyze_function(f).into_iter().collect();
    assert_eq!(takes.len(), 2, "{takes:?}");
    assert_eq!(certified.len(), 1, "only the outer box: {certified:?} of {takes:?}");
    assert_eq!(certified.first(), takes.first(), "the first take consumes the fresh outer box");
}

#[test]
fn snapshots_branch_and_loop_clones_calls_edits_and_parameters_fail_closed() {
    let mir = native();
    for name in ["snap", "cond", "arm", "carried", "passed", "edited", "param"] {
        let f = func(&mir, name);
        assert!(!take_locals(&f.body).is_empty(), "{name}: has a take site");
        assert!(analyze_function(f).is_empty(), "{name}: must keep `make_unique`");
    }
}

// @sace-calls certify_exclusive_boxes
// @sace-calls analyze_module
// @sace-calls is_unique
// @sace-calls is_empty
// @sace-calls locals
#[test]
fn certify_stores_the_table_and_is_idempotent() {
    let mut mir = native();
    assert!(mir.excl_cow.is_empty(), "lowering alone certifies nothing (dev builds pay nothing)");
    let n = certify_exclusive_boxes(&mut mir);
    assert_eq!(n, 5, "fresh, churn, peeked, tree and nest's outer box: {:?}", mir.excl_cow);
    assert_eq!(mir.excl_cow, analyze_module(&mir));
    assert_eq!(certify_exclusive_boxes(&mut mir), n, "idempotent");
    let f = func(&mir, "fresh");
    let take = take_locals(&f.body).remove(0);
    let boxed = MirExpr::new(sal_mir::mir::MirType::Own(Box::new(sal_mir::mir::MirType::Record("Cell".into()))), MirExprKind::Local(take));
    assert!(mir.excl_cow.is_unique("fresh", &boxed));
    assert!(!mir.excl_cow.is_unique("snap", &boxed), "other functions keep make_unique");
    assert!(mir.excl_cow.locals("param").is_empty());
}
