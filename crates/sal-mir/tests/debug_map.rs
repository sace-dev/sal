//! `-g` side table (SAL 1.1.4 Track D2): statement spans survive lowering (also inside `if`
//! expressions and lifted closures, which are declared at their literal), and joined multi-file
//! lines resolve back to their file.

use sal_core::ast::Span;
use sal_mir::debug_map::{DebugSources, for_each_stmt, lower_module_to_mir_debug};

const SRC: &str = "function f(a: Int, b: Int) returns Int\n  let s = a + b\n  if s > 3\n    return s / b\n  end\n  return s\nend\n";

#[test]
fn statements_map_to_their_source_lines() {
    let module = sal_core::parse_module(SRC).expect("parse");
    let sources = DebugSources { starts: [(1, "/src/a.sal".to_string())].into() };
    let (mir, map) = lower_module_to_mir_debug(&module, None, &sources).expect("lower");
    assert_eq!(mir, sal_mir::lower_module_to_mir(&module, None).expect("plain lower"), "-g must not change SAL-MIR");
    assert_eq!(map.fn_spans["f"], ("/src/a.sal".to_string(), Span::new(1, 1)));
    let mut lines = Vec::new();
    for_each_stmt(&mir.functions[0].body, &mut |idx, _| lines.push(map.stmt_spans.get(&("f".to_string(), idx)).map(|s| s.line)));
    for line in [2, 3, 4, 6] {
        assert!(lines.contains(&Some(line)), "line {line} missing: {lines:?}");
    }
}

#[test]
fn joined_lines_resolve_to_their_file() {
    let sources = DebugSources { starts: [(1, "a.sal".to_string()), (10, "b.sal".to_string())].into() };
    assert_eq!(sources.locate(Span::new(12, 3)), ("b.sal", Span::new(3, 3)));
    assert_eq!(sources.locate(Span::new(9, 1)), ("a.sal", Span::new(9, 1)));
}

const CLOSURE_SRC: &str = "\
function g(n: Int) returns Int
  let bump = function(x: Int) returns Int do
    let y = x * 2
    return y
  end
  let k = if n > 0
    let t = n + 1
    t
  else
    0
  end
  return bump(k)
end
";

/// The source lines of `name`'s statements in `map`.
fn stmt_lines(mir: &sal_mir::mir::MirModule, map: &sal_mir::debug_map::MirDebugMap, name: &str) -> Vec<Option<u32>> {
    let f = mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no `{name}`"));
    let mut lines = Vec::new();
    for_each_stmt(&f.body, &mut |idx, _| lines.push(map.stmt_spans.get(&(name.to_string(), idx)).map(|s| s.line)));
    lines
}

#[test]
fn closures_and_expression_bodies_keep_their_spans() {
    let module = sal_core::parse_module(CLOSURE_SRC).expect("parse");
    let sources = DebugSources { starts: [(1, "/src/c.sal".to_string())].into() };
    let (mir, map) = lower_module_to_mir_debug(&module, None, &sources).expect("lower");
    assert_eq!(mir, sal_mir::lower_module_to_mir(&module, None).expect("plain lower"), "-g must not change SAL-MIR");
    let closure = mir.functions.iter().find(|f| f.name.starts_with("__sal_closure_")).map(|f| f.name.clone()).expect("lifted closure");
    assert_eq!(map.fn_spans[&closure].0, "/src/c.sal");
    assert_eq!(map.fn_spans[&closure].1.line, 2, "a closure is declared at its literal");
    let inner = stmt_lines(&mir, &map, &closure);
    let outer = stmt_lines(&mir, &map, "g"); // a `let`-bound closure lowers to no statement
    for (lines, want) in [(&inner, &[3, 4][..]), (&outer, &[6, 7, 8, 10, 12][..])] {
        for line in want {
            assert!(lines.contains(&Some(*line)), "line {line} missing: {lines:?}");
        }
    }
}

/// P2-01: a loop `invariant` / `decreases` clause anywhere in the module used to break the marker
/// lowering and drop every statement span of every function.
const LOOP_CLAUSES_SRC: &str = "\
function w(n: Int) returns Int
  var k = 0
  while k < n
    invariant k <= n
    k = k + 1
  end
  return k
end
function countdown(n: Int) returns Int
  var i = n
  while i > 0
    decreases i
    i = i - 1
  end
  return i
end
function zzTrap(k: Int) returns Int
  requires k >= 0
  let a = k + 1
  assertEq(a, 5)
  return a
end
";

#[test]
fn loop_clauses_keep_every_statement_span() {
    let module = sal_core::parse_module(LOOP_CLAUSES_SRC).expect("parse");
    let sources = DebugSources { starts: [(1, "/src/l.sal".to_string())].into() };
    let (mir, map) = lower_module_to_mir_debug(&module, None, &sources).expect("lower");
    assert_eq!(mir, sal_mir::lower_module_to_mir(&module, None).expect("plain lower"), "-g must not change SAL-MIR");
    for (name, want) in [("w", &[2, 3, 5, 7][..]), ("countdown", &[10, 11, 13, 15]), ("zzTrap", &[18, 19, 20, 21])] {
        let lines = stmt_lines(&mir, &map, name);
        for line in want {
            assert!(lines.contains(&Some(*line)), "{name}: line {line} missing: {lines:?}");
        }
    }
}
