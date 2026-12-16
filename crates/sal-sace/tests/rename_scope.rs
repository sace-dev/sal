use sace_engine::LanguageAdapter;
use sal_core::{check_module, parse_module};
use sal_sace::SalAdapter;

#[test]
fn rename_recursive_definition_preserves_shadowed_param_and_typechecks() {
    let adapter = SalAdapter::new();
    let src = "\
function x(x: Int) returns Int
  effects none
do
  if x == 0
    return 0
  end
  return x + x(x - 1)
end
";
    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "x", "y", true)
        .expect("rename recursive fn definition");
    assert_eq!(count, 2, "{renamed}");
    assert!(renamed.contains("function y(x: Int)"), "{renamed}");
    assert!(renamed.contains("return x + y(x - 1)"), "{renamed}");
    let module = parse_module(&renamed).expect("parse renamed recursive fn");
    check_module(&module).expect("typecheck renamed recursive fn");
}

#[test]
fn rename_type_unit_record_choice_interface_and_contracts() {
    let adapter = SalAdapter::new();
    let unit_def = "unit Cents: Int\n";
    let (unit_out, unit_n) = adapter
        .rename_symbol_body("sal", unit_def, "Cents", "Micros", true)
        .expect("rename unit def");
    assert_eq!(unit_n, 1);
    assert_eq!(unit_out, "unit Micros: Int\n");

    let choice_def = "choice OptCents\n  Present(value: Cents)\n  Absent\nend\n";
    let (choice_out, choice_n) = adapter
        .rename_symbol_body("sal", choice_def, "Cents", "Micros", false)
        .expect("rename unit inside choice variant field type");
    assert_eq!(choice_n, 1, "{choice_out}");
    assert!(choice_out.contains("Present(value: Micros)"), "{choice_out}");

    let caller = "\
function pay(amount: Int, fee: Cents) returns OptCents
  effects none
  requires (fee as Int) >= 0
do
  let total: Cents = amount Cents
  let shifted = (total as Int) Cents
  return Present(value: shifted)
end
";
    let (caller_out, caller_n) = adapter
        .rename_symbol_body("sal", caller, "Cents", "Micros", false)
        .expect("rename unit refs");
    assert_eq!(caller_n, 4, "{caller_out}");
    assert!(caller_out.contains("fee: Micros) returns OptCents"), "{caller_out}");
    assert!(caller_out.contains("let total: Micros = amount Micros"), "{caller_out}");
    assert!(caller_out.contains("(total as Int) Micros"), "{caller_out}");

    let combined = format!("{unit_out}\n{choice_out}\n{caller_out}");
    let module = parse_module(&combined).expect("parse renamed unit module");
    check_module(&module).expect("typecheck renamed unit module");
}

#[test]
fn rename_handles_contracts_old_method_calls_and_interface_methods() {
    let adapter = SalAdapter::new();
    let iface = "\
interface Store
  function x(s: Store) returns Int
end
";
    let (iface_unchanged, iface_n) = adapter
        .rename_symbol_body("sal", iface, "x", "y", false)
        .expect("interface method name must stay intact");
    assert_eq!(iface_n, 0, "{iface_unchanged}");
    assert_eq!(iface_unchanged, iface);

    let (iface_renamed, iface_type_n) = adapter
        .rename_symbol_body("sal", iface, "Store", "Vault", true)
        .expect("rename interface type");
    assert_eq!(iface_type_n, 2, "{iface_renamed}");
    assert!(iface_renamed.contains("interface Vault"), "{iface_renamed}");
    assert!(iface_renamed.contains("function x(s: Vault)"), "{iface_renamed}");

    let fn_with_contracts = "\
-- café x() comment
function check(x: Int, s: Store) returns Int
  effects none
  requires x >= x()
  ensures old(x) <= result and x() >= 0
do
  let v = s.x(x: x())
  if v > 0
    return x + x()
  else if v == 0
    return x
  else
    if x > 0
      return x()
    end
    return 0
  end
end
";
    let (out, count) = adapter
        .rename_symbol_body("sal", fn_with_contracts, "x", "y", false)
        .expect("rename contracts and nested control flow");
    assert_eq!(count, 5, "{out}");
    assert!(out.contains("-- café x() comment"), "{out}");
    assert!(out.contains("requires x >= y()"), "{out}");
    assert!(out.contains("ensures old(x) <= result and y() >= 0"), "{out}");
    assert!(out.contains("let v = s.x(x: y())"), "{out}");
    assert!(out.contains("return x + y()"), "{out}");
    assert!(out.contains("return y()"), "{out}");
}

#[test]
fn rename_record_and_choice_type_headers_and_constructors() {
    let adapter = SalAdapter::new();
    let rec = "record Box\n  Box: Int\nend\n";
    let (rec_out, rec_n) = adapter
        .rename_symbol_body("sal", rec, "Box", "Crate", true)
        .expect("rename record header only");
    assert_eq!(rec_n, 1, "{rec_out}");
    assert_eq!(rec_out, "record Crate\n  Box: Int\nend\n");

    let user = "\
function wrap(b: Box) returns Box
  effects none
do
  return Box(Box: b.Box)
end
";
    let (user_out, user_n) = adapter
        .rename_symbol_body("sal", user, "Box", "Crate", false)
        .expect("rename record refs");
    assert_eq!(user_n, 3, "{user_out}");
    assert!(user_out.contains("function wrap(b: Crate) returns Crate"), "{user_out}");
    assert!(user_out.contains("return Crate(Box: b.Box)"), "{user_out}");

    let combined = format!("{rec_out}\n{user_out}");
    let module = parse_module(&combined).expect("parse renamed record module");
    check_module(&module).expect("typecheck renamed record module");
}

#[test]
fn rename_preserves_fn_param_across_target_overrides_and_renames_target_calls() {
    let adapter = SalAdapter::new();
    // H2a: `cb` is a depth-0 Fn param; `default` also shadows `helper` with a local `let`.
    // Crossing `target(wasm)` must drop `default`'s local `helper` (depth 1) while preserving `cb` (depth 0).
    let with_overrides = "\
function apply(cb: Fn(Int) returns Int, x: Int) returns Int
  effects none
default
  let helper: Fn(Int) returns Int = cb
  return helper(x)
target(wasm)
  return cb(helper(x))
end
";
    let (out_cb, n_cb) = adapter
        .rename_symbol_body("sal", with_overrides, "cb", "globalCb", false)
        .expect("rename global cb must not touch shadowed param cb in target(wasm)");
    assert_eq!(n_cb, 0, "depth-0 param `cb` must stay shadowed in target(wasm):\n{out_cb}");

    let (out_helper, n_helper) = adapter
        .rename_symbol_body("sal", with_overrides, "helper", "helper2", false)
        .expect("rename global helper across target(wasm)");
    assert_eq!(n_helper, 1, "only target(wasm) call to global helper should rename:\n{out_helper}");
    assert!(out_helper.contains("return helper(x)"), "{out_helper}");
    assert!(out_helper.contains("return cb(helper2(x))"), "{out_helper}");

    // H2b: calls to a user function named `target` inside `do..end` and `default` must still rename.
    let call_target = "\
function useTargetDo(c: Int) returns Int
  effects none
do
  target(c)
  return c
end

function useTargetDefault(x: Int) returns Int
  effects none
default
  target(x)
  return x
target(wasm)
  return x + 1
end
";
    let (out_t, n_t) = adapter
        .rename_symbol_body("sal", call_target, "target", "dispatch", false)
        .expect("rename calls to function `target`");
    assert_eq!(n_t, 2, "expected both `target(c)` and `target(x)` calls renamed:\n{out_t}");
    assert!(out_t.contains("dispatch(c)"), "{out_t}");
    assert!(out_t.contains("dispatch(x)"), "{out_t}");
    assert!(out_t.contains("target(wasm)"), "override header must NOT be renamed:\n{out_t}");
}
