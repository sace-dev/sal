use sal_core::{check_module, parse_module, pretty_print_module};

#[test]
fn canonical_binders_and_loop_headers() {
    let src = r"
function count(n: UInt32) returns UInt32
  requires forall i in 0..n => exists j in i..n => i == j
  ensures forall i in 0..result => i < n
  var k: UInt32 = 0
  while k < n
    invariant k <= n
    invariant forall i in 0..k => i < n
    decreases n - k
    k = k + 1
  end
  for j in 0..k
    invariant j < k
    assert(j < n)
  end
  return k
end
";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let pretty = pretty_print_module(&module);
    assert!(
        pretty.contains("forall i in 0..n => exists j in i..n => i == j"),
        "{pretty}"
    );
    let again = parse_module(&pretty).expect("roundtrip");
    check_module(&again).expect("recheck");
    assert_eq!(pretty, pretty_print_module(&again));
    for stmt in ["invariant(ok)", "invariant.x = 1", "decreases(edit k)", "invariant = ok"] {
        let src = format!("function f() returns Unit\n while true\n  {stmt}\n end\nend");
        let module = parse_module(&src).expect("statement");
        assert!(pretty_print_module(&module).contains(stmt), "{stmt}");
    }
    let src = "function f(a: Bool, b: Bool) returns Unit\n while false\n invariant (a and b)\n end\nend";
    check_module(&parse_module(src).expect("grouped clause")).expect("invariant");
}

#[test]
fn reject_impure_and_ill_typed_specs() {
    for (line, reason) in [
        ("let b = forall i in 0..n => true", "spec-only"),
        ("assert(exists i in 0..true => true)", "integer"),
        ("assert(forall i in 0..n => i)", "Bool"),
        ("assert(exists i in 0..n => log(i))", "pure"),
        ("while false\n invariant bump(edit k)\nend", "pure"),
        ("while false\n invariant n\nend", "Bool"),
        ("while false\n decreases false\nend", "integer"),
    ] {
        let src = format!(
            "extern function log(i: Int) returns Bool effects [io, ffi]\nfunction bump(edit k: Int) returns Bool\n k = k + 1\n return true\nend\nfunction f(n: Int) returns Unit effects [io] do\n var k = 0\n {line}\nend\n"
        );
        let module = parse_module(&src).expect("parse");
        let err = check_module(&module).expect_err("must reject");
        assert!(format!("{err:?}").contains(reason), "{line}: {err:?}");
    }
}
