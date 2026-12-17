//! Regressions for the blind audit of `sal emit quint`: `for` loop invariants are `Contract`
//! checks at every loop head, dead bindings never hide unsupported constructs, `UInt128`
//! patterns, empty `--int-domain`s, `init`'s contract in the harness, field-label collisions,
//! reserved module names and `sal`-namespaced type names. The live checks run `quint` when it
//! is installed (see [`super::quint`]).

use super::{checked, emit, options, quint, run, scratch};
use sal_emit::{EmitError, QuintEmitOptions, emit_quint_from_module};

/// Loop invariants: the native backends check each one before every iteration and once more
/// at the exit test (`i = max(lo, hi)`, an empty range included).
const INVARIANTS: &str = r"function sumInv(n: Int) returns Int
  var acc = 0
  for i in 0..n
    invariant acc <= 2
    acc = acc + 1
  end
  return acc
end

function explicitI(n: Int) returns Int
  var acc = 0
  for i in 0..n
    invariant i < n
    acc = acc + i
  end
  return acc
end

function scanInv(xs: Array<Int, 4>, k: Int) returns Int
  var c = 0
  for i in 0..4
    invariant c <= 1
    if arrayGet(xs, i) == k
      return i
    end
    c = c + 1
  end
  return -1
end
";

/// A state machine whose `init` has a contract and whose `step` loop has an invariant that
/// breaks once the state reaches 4 (`acc <= 4` fails at the second head).
const MACHINE: &str = r"function limit() returns Int
  return 3
end

function init() returns Int
  requires limit() > 2
  ensures result <= limit()
  return 1
end

function inv(s: Int) returns Bool
  return s >= 0
end

function step(s: Int) returns Int
  var acc = s
  for i in 0..2
    invariant acc <= 4
    acc = acc + 1
  end
  return acc
end
";

/// Escaped labels (`type` -> `type_`, `_x` -> `x`) collide with real labels of the record.
const FIELDS: &str = r"record P
  type: Int
  type_: Int
  _x: Int
  x: Int
end

function mk(a: Int) returns P
  let p = P(type: a, type_: 2, _x: 3, x: 4)
  return P(type: p.type_, type_: p.type, _x: p.x, x: p._x)
end
";

/// `UInt128` match patterns above `i128::MAX` and a `sal`-namespaced record next to a user
/// type shaped like the runtime's `SalR`.
const NAMES: &str = r"namespace sal
  record R
    x: Int
  end

  function mk() returns R
    return R(x: 1)
  end
end

record SalR
  v: Int
end

function big(x: UInt128) returns Int
  return match x
    case 170141183460469231731687303715884105733
      1
    else
      0
  end
end

function inc(r: SalR) returns Int
  return r.v + 1
end
";

fn emit_err(src: &str, opts: &QuintEmitOptions) -> String {
    match emit_quint_from_module(&checked(src), None, opts) {
        Err(e @ EmitError::Unsupported { target: "quint", .. }) => e.to_string(),
        other => panic!("expected a fail-closed quint error, got {other:?}"),
    }
}

/// `exprs` evaluated by the Quint REPL in module `module` of `file` (in `dir`).
fn eval(bin: &str, dir: &std::path::Path, file: &str, module: &str, exprs: &[&str]) -> Vec<String> {
    let input = exprs.join("\n") + "\n";
    let (_, text) = run(bin, dir, &["-r", &format!("{file}::{module}")], Some(&input));
    text.split(">>> ").skip(1).map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect()
}

fn typecheck(bin: &str, dir: &std::path::Path, name: &str, text: &str) {
    let file = format!("{name}.qnt");
    std::fs::write(dir.join(&file), text).unwrap_or_else(|e| panic!("write {file}: {e}"));
    let (out, log) = run(bin, dir, &["typecheck", &file], None);
    assert!(out.status.success(), "quint typecheck {file}:\n{log}\n{text}");
}

#[test]
fn quint_audit_loop_invariants_are_head_checks() {
    let out = emit(INVARIANTS, "inv");
    for needle in [
        "pure def sumInv(n: int): SalR[int] =",
        "range(0, if (n > 0) n + 1 else 0 + 1).foldl(SalOk(acc), (salAcc1, i) =>",
        "if (acc_2 > 2) SalFault(\"Contract@sumInv#s0\") else if (i >= n) SalOk(acc_2) else",
        "SalFault(\"Contract@explicitI#s0\")",
        "SalFault(\"Contract@scanInv#s0\")",
    ] {
        assert!(out.contains(needle), "missing `{needle}` in:\n{out}");
    }
    let Some(bin) = quint() else { return };
    let dir = scratch("audit-inv");
    typecheck(&bin, &dir, "inv", &out);
    // Expected values are `sal run` on the native JIT (a contract trap is the `Contract` fault).
    let cases = [
        ("sumInv(2)", "SalOk(2)"),
        ("sumInv(3)", "SalFault(\"Contract@sumInv#s0\")"),
        ("sumInv(0)", "SalOk(0)"),
        ("explicitI(3)", "SalFault(\"Contract@explicitI#s0\")"),
        ("explicitI(0)", "SalFault(\"Contract@explicitI#s0\")"),
        ("explicitI(-2)", "SalFault(\"Contract@explicitI#s0\")"),
        ("scanInv([1, 2, 3, 4], 2)", "SalOk(1)"),
        ("scanInv([1, 2, 3, 4], 3)", "SalFault(\"Contract@scanInv#s0\")"),
        ("scanInv([1, 2, 3, 4], 9)", "SalFault(\"Contract@scanInv#s0\")"),
    ];
    let got = eval(&bin, &dir, "inv.qnt", "inv", &cases.iter().map(|(q, _)| *q).collect::<Vec<_>>());
    assert_eq!(got, cases.iter().map(|(_, v)| (*v).to_string()).collect::<Vec<_>>());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn quint_audit_harness_checks_init_contract_and_loop_invariants() {
    let out = emit(MACHINE, "mach");
    for needle in [
        "val salPre0 = if (init_requires_0) \"\" else \"Requires@init.requires_0\"",
        "val salPost0 = if (init_ensures_0(salN)) \"\" else \"Ensures@init.ensures_0\"",
        "SalFault(\"Contract@step#s0\")",
    ] {
        assert!(out.contains(needle), "missing `{needle}` in:\n{out}");
    }
    let Some(bin) = quint() else { return };
    let dir = scratch("audit-mach");
    let broken_init = MACHINE.replace("ensures result <= limit()", "ensures result > limit()");
    let holds = MACHINE.replace("invariant acc <= 4", "invariant acc >= s");
    assert!(broken_init != MACHINE && holds != MACHINE, "variants must apply");
    for (name, src) in [("mach", MACHINE), ("mach_init", broken_init.as_str()), ("mach_ok", holds.as_str())] {
        typecheck(&bin, &dir, name, &emit(src, name));
    }
    let sim = |file: &str| run(&bin, &dir, &["run", file, "--invariant=inv", "--max-samples=50", "--max-steps=6", "--seed=0x5a1"], None);
    let (o, text) = sim("mach.qnt");
    assert!(!o.status.success() && text.contains("fault: \"Contract@step#s0\""), "loop invariant fault:\n{text}");
    let (o, text) = sim("mach_init.qnt");
    assert!(!o.status.success() && text.contains("fault: \"Ensures@init.ensures_0\""), "init ensures fault:\n{text}");
    let (o, text) = sim("mach_ok.qnt");
    assert!(o.status.success() && text.contains("[ok] No violation found"), "holding invariant:\n{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn quint_audit_dead_bindings_still_fail_closed() {
    let cases = [
        ("function deadWhile(n: Int) returns Int\n  while n > 0\n    decreases n\n    let t = n\n  end\n  return n\nend\n", "`while` loops"),
        ("function deadUnsupported(xs: Array<Int, 4>) returns Int\n  let d: Decimal = 1.5\n  let s: Slice<Int> = asSlice(xs)\n  return 1\nend\n", "Decimal"),
        ("function deadSlice(xs: Array<Int, 4>) returns Int\n  let s: Slice<Int> = asSlice(xs)\n  return 1\nend\n", "Slice"),
    ];
    for (src, needle) in cases {
        let err = emit_err(src, &options("m"));
        assert!(err.contains(needle), "expected `{needle}`: {err}");
    }
}

#[test]
fn quint_audit_empty_int_domain_fails_closed() {
    let src = "function init() returns UInt8\n  return 0\nend\n\nfunction inv(s: UInt8) returns Bool\n  return true\nend\n\nfunction step(s: UInt8, a: UInt8) returns UInt8\n  return a\nend\n";
    let err = emit_err(src, &QuintEmitOptions { int_domain: (-5, -1), ..options("dom") });
    assert!(err.contains("admits no `UInt8` action payload"), "{err}");
    let ok = emit_quint_from_module(&checked(src), None, &QuintEmitOptions { int_domain: (-5, 0), ..options("dom") });
    assert!(ok.is_ok_and(|t| t.contains("Set[int] = (0).to(0)")), "a one-value domain still works");
}

#[test]
fn quint_audit_names_fields_modules_and_wide_patterns() {
    let fields = emit(FIELDS, "fields");
    for needle in ["type P = { type__: int, type_: int, x_: int, x: int }", "{ type__: p.type_, type_: p.type__, x_: p.x, x: p.x_ }"] {
        assert!(fields.contains(needle), "missing `{needle}` in:\n{fields}");
    }
    let names = emit(NAMES, "names");
    for needle in ["type R = { x: int }", "type U_SalR = { v: int }", "type SalR[a] = | SalOk(a) | SalFault(str)", "if (x == 170141183460469231731687303715884105733) 1 else 0"] {
        assert!(names.contains(needle), "missing `{needle}` in:\n{names}");
    }
    let machine = emit_quint_from_module(&checked(MACHINE), None, &options("match")).unwrap_or_else(|e| panic!("{e}"));
    assert!(machine.contains("module match__sal {") && machine.contains("module match_ {\n  import match__sal as S"), "{machine}");
    let Some(bin) = quint() else { return };
    let dir = scratch("audit-names");
    typecheck(&bin, &dir, "fields", &fields);
    typecheck(&bin, &dir, "names", &names);
    typecheck(&bin, &dir, "match", &machine);
    assert_eq!(eval(&bin, &dir, "fields.qnt", "fields", &["mk(1)"]), ["{ type_: 1, type__: 2, x: 3, x_: 4 }"]);
    let wide = ["big(170141183460469231731687303715884105733)", "big(5)", "inc({ v: 1 })"];
    assert_eq!(eval(&bin, &dir, "names.qnt", "names", &wide), ["1", "0", "SalOk(2)"]);
    let _ = std::fs::remove_dir_all(&dir);
}
