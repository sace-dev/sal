//! SAL 1.1.5 Ergonomics — monomorphization, MIR lowering, FIR lowering, and tree-shaking tests.

use sal_core::ast::{AstChild, Expr, Item, Stmt};
use sal_core::checker::{check_module, resolve_module};
use sal_core::parse_module;
use sal_mir::fir::lower_module_to_fir;
use sal_mir::mir::{MirExprKind, MirStmt, lower_module_to_mir, retain_reachable_items};
use sal_mir::monomorphize_module;

fn count_method_calls_in_expr(expr: &Expr) -> usize {
    let mut count = usize::from(matches!(expr, Expr::MethodCall { .. }));
    expr.visit_children(|child| match child {
        AstChild::Expr(e) => count += count_method_calls_in_expr(e),
        AstChild::Block(stmts) => count += count_method_calls_in_stmts(stmts),
    });
    count
}

fn count_method_calls_in_stmts(stmts: &[Stmt]) -> usize {
    let mut count = 0;
    for stmt in stmts {
        stmt.visit_children(|child| match child {
            AstChild::Expr(e) => count += count_method_calls_in_expr(e),
            AstChild::Block(block) => count += count_method_calls_in_stmts(block),
        });
    }
    count
}

fn mir_has_call_in_stmts(stmts: &[MirStmt], callee: &str) -> bool {
    for stmt in stmts {
        match stmt {
            MirStmt::Let { value, .. }
            | MirStmt::Assign { value, .. }
            | MirStmt::Expr(value)
            | MirStmt::TrapIf { cond: value, .. } => {
                if mir_expr_has_call(value, callee) {
                    return true;
                }
            }
            MirStmt::ArraySet { index, value, .. } => {
                if mir_expr_has_call(index, callee) || mir_expr_has_call(value, callee) {
                    return true;
                }
            }
            MirStmt::Return(Some(value)) => {
                if mir_expr_has_call(value, callee) {
                    return true;
                }
            }
            MirStmt::If { cond, then_body, else_body } => {
                if mir_expr_has_call(cond, callee)
                    || mir_has_call_in_stmts(then_body, callee)
                    || mir_has_call_in_stmts(else_body, callee)
                {
                    return true;
                }
            }
            MirStmt::While { cond, body } => {
                if mir_expr_has_call(cond, callee) || mir_has_call_in_stmts(body, callee) {
                    return true;
                }
            }
            MirStmt::ForRange { start, end, body, .. } => {
                if mir_expr_has_call(start, callee)
                    || mir_expr_has_call(end, callee)
                    || mir_has_call_in_stmts(body, callee)
                {
                    return true;
                }
            }
            MirStmt::Match { scrutinee, arms } => {
                if mir_expr_has_call(scrutinee, callee)
                    || arms.iter().any(|a| mir_has_call_in_stmts(&a.body, callee))
                {
                    return true;
                }
            }
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
        }
    }
    false
}

fn mir_expr_has_call(expr: &sal_mir::mir::MirExpr, target: &str) -> bool {
    match &expr.kind {
        MirExprKind::Call { callee, args } => {
            callee == target
                || args.iter().any(|a| match a {
                    sal_mir::mir::MirArg::Value(e) => mir_expr_has_call(e, target),
                    sal_mir::mir::MirArg::Place(_) => false,
                })
        }
        MirExprKind::Runtime { symbol, args, .. } => {
            symbol == target || args.iter().any(|e| mir_expr_has_call(e, target))
        }
        MirExprKind::Binary { lhs, rhs, .. } => mir_expr_has_call(lhs, target) || mir_expr_has_call(rhs, target),
        MirExprKind::Unary { operand: inner, .. }
        | MirExprKind::Cast(inner)
        | MirExprKind::Field { base: inner, .. } => mir_expr_has_call(inner, target),
        _ => false,
    }
}

#[test]
fn alias_ufcs_builtin_methods_and_string_interp_lower_cleanly_to_mir_and_fir() {
    let source = "\
namespace stdlib.json
  public record Document
    count: Int
  end

  public function createDocument() returns Document
    return Document(count: 0)
  end

  public function addField(edit document: Document, key: String, value: String) effects [alloc]
    let pair = $\"{key}={value}\"
    document.count = document.count + pair.length()
  end

  public function fieldCount(document: Document) returns Int
    return document.count
  end
end

use stdlib::json as json

function renderSummary(name: String, role: String) returns Int effects [alloc]
  var document = json::createDocument()
  document.addField(\"user\", name)
  document.addField(\"role\", role)
  var values: List<Int> = listNew()
  let _ = values.push(document.fieldCount())
  let greeting = \"hi \" + name + \"!\"
  let banner = $\"{{summary}} {greeting} ({role})\"
  return values.get(0) + values.length() + banner.length()
end
";
    let module = parse_module(source).expect("parse");
    check_module(&module).expect("check");

    // Monomorphization desugars every built-in and UFCS MethodCall into canonical Expr::Call.
    let resolved = resolve_module(&module);
    let mono = monomorphize_module(&resolved).expect("mono");
    for item in &mono.items {
        if let Item::Fn(function) = item {
            assert_eq!(
                count_method_calls_in_stmts(&function.body),
                0,
                "method calls must be desugared in `{}`",
                function.sig.name
            );
        }
    }

    // MIR lowering + verification succeeds and lowers `+`/`$"..."` to `stringConcat`.
    let mir = lower_module_to_mir(&module, Some(&["renderSummary"])).expect("mir");
    let summary = mir.functions.iter().find(|f| f.name == "renderSummary").expect("renderSummary");
    assert!(mir_has_call_in_stmts(&summary.body, "sal_rt_str_concat"), "expected sal_rt_str_concat in MIR");
    assert!(mir_has_call_in_stmts(&summary.body, "stdlib::json::addField"), "expected UFCS call in MIR");
    assert!(
        mir_has_call_in_stmts(&summary.body, "sal_rt_list_push")
            || mir_has_call_in_stmts(&summary.body, "sal_rt_list_push_unique"),
        "expected list push runtime call in MIR"
    );

    // Tree-shaking (`retain_reachable_items`) preserves UFCS callees before emit.
    let shaken = retain_reachable_items(&module, &["renderSummary"]).expect("retain");
    let names: Vec<&str> = shaken.items.iter().map(Item::name).collect();
    assert!(names.contains(&"stdlib::json::addField"), "UFCS addField lost: {names:?}");
    assert!(names.contains(&"stdlib::json::fieldCount"), "UFCS fieldCount lost: {names:?}");

    // Pure subset lowers through FIR too.
    let pure_source = "\
namespace geometry
  public record Counter
    total: Int
  end

  public function increment(edit counter: Counter, delta: Int)
    counter.total = counter.total + delta
  end

  public function current(counter: Counter) returns Int
    return counter.total
  end
end

use geometry

function runCounter() returns Int
  var counter = Counter(total: 10)
  counter.increment(5)
  var fixed = [1, 2, 3]
  fixed.set(0, counter.current())
  return fixed.get(0) + fixed.length()
end
";
    let pure_mod = parse_module(pure_source).expect("parse pure");
    check_module(&pure_mod).expect("check pure");
    let fir = lower_module_to_fir(&pure_mod, None).expect("fir");
    assert!(fir.functions.iter().any(|f| f.name == "runCounter"));
}

#[test]
fn same_file_ufcs_and_for_each_desugar_in_mono_mir_reach_and_fir() {
    let source = r##"
namespace stdlib.json
  public record Document
    count: Int
  end
  public function createDocument() returns Document
    return Document(count: 0)
  end
end
use stdlib::json as json
record Tag
  weight: Int
end
private function boostTag(edit tag: Tag, extra: Int)
  tag.weight = tag.weight + extra
end
private function setField(edit document: json::Document, key: String, value: String) effects [alloc]
  let combined = $"{key}:{value}"
  document.count = document.count + combined.length()
end
function runPipeline() returns Int effects [alloc]
  var tag = Tag(weight: 2)
  tag.boostTag(3)
  var document = json::createDocument()
  for target in ["#comments", "#imports", "#declarations"]
    document.setField(target, "ok")
  end
  var nums: List<Int> = listNew()
  let _ = nums.push(10)
  let _ = nums.push(20)
  let _ = nums.push(30)
  var sum = 0
  for n in nums
    if n == 20
      continue
    end
    sum = sum + n
  end
  let view = nums.asSlice()
  for x in view
    if x == 30
      break
    end
    sum = sum + x
  end
  return sum + tag.weight + document.count
end
"##;
    let module = parse_module(source).expect("parse");
    check_module(&module).expect("check");

    let resolved = resolve_module(&module);
    let mono = monomorphize_module(&resolved).expect("mono");
    for item in &mono.items {
        if let Item::Fn(function) = item {
            assert_eq!(count_method_calls_in_stmts(&function.body), 0, "MethodCall left in {}", function.sig.name);
            assert!(!function.body.iter().any(|s| matches!(s, Stmt::ForEach { .. })), "ForEach left in {}", function.sig.name);
        }
    }

    let shaken = retain_reachable_items(&module, &["runPipeline"]).expect("retain");
    let names: Vec<&str> = shaken.items.iter().map(Item::name).collect();
    assert!(names.contains(&"setField"), "same-file UFCS setField lost: {names:?}");
    assert!(names.contains(&"boostTag"), "same-file UFCS boostTag lost: {names:?}");

    let mir = lower_module_to_mir(&module, Some(&["runPipeline"])).expect("mir");
    let entry = mir.functions.iter().find(|f| f.name == "runPipeline").expect("runPipeline");
    assert!(mir_has_call_in_stmts(&entry.body, "setField"), "expected setField call in MIR");
    assert!(mir_has_call_in_stmts(&entry.body, "boostTag"), "expected boostTag call in MIR");

    let pure_src = "function sumTargets() returns Int\n  var total = 0\n  for n in [4, 5, 6]\n    total = total + n\n  end\n  return total\nend\n";
    let pure_mod = parse_module(pure_src).expect("parse pure");
    check_module(&pure_mod).expect("check pure");
    let fir = lower_module_to_fir(&pure_mod, None).expect("fir");
    assert!(fir.functions.iter().any(|f| f.name == "sumTargets"));
}
