//! Phase 1.1.3 closures in SACE: references inside closure literals and `Fn(...)` types emit
//! real dependency edges, closure-bound names shadow top-level symbols (for edges and for
//! rename), and every change to a public `Fn` / `FnOnce` signature is a breaking contract change.

use sace_engine::{CompatClass, LanguageAdapter};
use sace_model::{Contract, Snapshot};
use sal_core::{EffectSet, FnParamType, FnSig, Item, ParamMode, Span, TypeExpr, Visibility, extract_contract, parse_item, parse_module};
use sal_sace::{LANGUAGE, SalAdapter, symbol_refs};
use std::collections::BTreeSet;

const TYPES: &str = "record Account\n  id: Int\nend\nrecord Receipt\n  total: Int\nend\nunit Cents: Int\nfunction audit(a: Account) returns Receipt\n  return Receipt(total: a.id)\nend\n";

fn import(src: &str) -> Snapshot {
    let full = format!("{TYPES}{src}");
    SalAdapter::new().parse_in_memory("closures.sal", &full).unwrap_or_else(|e| panic!("import: {e:?}\n{full}"))
}

fn edges(snap: &Snapshot, id: &str) -> BTreeSet<String> {
    snap.symbols[id].refs.iter().map(|e| e.to.clone()).collect()
}

fn names(src: &str) -> BTreeSet<String> {
    let item = parse_item(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    symbol_refs(&item).into_iter().map(|r| r.name).collect()
}

fn rename(src: &str, old: &str, new: &str) -> (String, usize) {
    SalAdapter::new().rename_symbol_body(LANGUAGE, src, old, new, false).unwrap_or_else(|e| panic!("rename: {e}\n{src}"))
}

#[test]
fn closure_bodies_and_fn_types_emit_dependency_edges() {
    let snap = import(
        "function apply(cb: Fn(Account) returns Receipt, a: Account) returns Receipt\n  return cb(a)\nend\n\
         function run(a: Account) returns Receipt\n  let f = function(x: Account) returns Receipt do\n    let c = 5 Cents\n    return audit(x)\n  end\n  return apply(f, a)\nend\n",
    );
    let run = edges(&snap, "sal:value:run");
    for id in ["sal:type:Account", "sal:type:Receipt", "sal:type:Cents", "sal:value:audit", "sal:value:apply"] {
        assert!(run.contains(id), "{id} missing from {run:?}");
    }
    let apply = edges(&snap, "sal:value:apply");
    assert!(apply.contains("sal:type:Account") && apply.contains("sal:type:Receipt"), "{apply:?}");
    // `cb` is an `Fn`-typed parameter: calling it is a local call, never an (unresolved) edge.
    assert!(!apply.contains("cb"), "{apply:?}");
    // `analyze_symbol` on the stored (pretty-printed) body agrees with import-time edges.
    let adapter = SalAdapter::new();
    let stored = &snap.symbols["sal:value:run"];
    let (analyzed, _) = adapter.analyze_symbol(&snap, stored).unwrap_or_else(|e| panic!("analyze: {e}"));
    assert_eq!(analyzed, stored.refs);
    let (renamed, n) = rename(&stored.body, "audit", "review");
    assert_eq!(n, 1, "{renamed}");
    parse_item(&renamed).unwrap_or_else(|e| panic!("renamed stored body parses: {e}\n{renamed}"));
    // A closure parameter type alone still depends on its record.
    let only_param = names("function g() returns Int\n  let k = function(r: Receipt) returns Int do\n    return 1\n  end\n  return 0\nend\n");
    assert!(only_param.contains("Receipt"), "{only_param:?}");
    // Indirect calls walk their closure callee and every argument.
    let indirect = names("function h() returns Int\n  return function(n: Int) returns Int do\n    return n\n  end(width(Cents(2)))\nend\n");
    assert!(indirect.contains("width") && indirect.contains("Cents"), "{indirect:?}");
}

#[test]
fn closure_bound_names_shadow_top_level_symbols_for_edges() {
    let shadowed = names("function o(v: Int) returns Int\n  let g = function(audit: Fn(Int) returns Int, k: Int) returns Int do\n    return audit(k)\n  end\n  return v\nend\n");
    assert!(!shadowed.contains("audit"), "closure param `audit` is local: {shadowed:?}");
    // As in the checker, only a local of function type shadows a callee: `audit: Int` does not.
    let int_param = names("function o(v: Int) returns Int\n  let g = function(audit: Int) returns Int do\n    return audit(audit)\n  end\n  return v\nend\n");
    assert!(int_param.contains("audit"), "{int_param:?}");
    // A `let` shadows only after its own line, and only to the end of its block.
    let let_scoped = names("function o(v: Int) returns Int\n  let g = function(k: Int) returns Int do\n    let a = audit(k)\n    let audit = function(n: Int) returns Int do\n      return n\n    end\n    if k > 0\n      let refund = function(n: Int) returns Int do\n        return n\n      end\n      return refund(audit(k))\n    end\n    return refund(a)\n  end\n  return v\nend\n");
    assert!(let_scoped.contains("audit"), "call before the `let` is global: {let_scoped:?}");
    assert!(let_scoped.contains("refund"), "`refund` is out of scope after its `if` block: {let_scoped:?}");
    // The enclosing function's own name inside a closure is recursion, never an edge.
    assert!(!names("function rec(n: Int) returns Int\n  let f = function(k: Int) returns Int do\n    return rec(k)\n  end\n  return n\nend\n").contains("rec"));
}

fn sig(params: Vec<FnParamType>, ret: TypeExpr, fx: &[&str], once: bool, outer_fx: &[&str]) -> Item {
    let set = |names: &[&str]| EffectSet { effects: names.iter().map(|n| (*n).to_string()).collect() };
    let ty = TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(set(fx)), once, contracts: Box::default() };
    let param = sal_core::Param { mode: ParamMode::Read, name: "cb".into(), ty, default: None, span: Span::default() };
    Item::ExternFn(FnSig {
        name: "pay".into(), is_unsafe: false, is_ghost: false, gpu_stage: None, link_name: None, type_params: Vec::new(), params: vec![param], ret: TypeExpr::named("Int"),
        effects: set(outer_fx), namespace: Vec::new(), visibility: Visibility::Public, span: Span::default(),
    })
}

#[test]
fn every_fn_signature_change_is_breaking() {
    let adapter = SalAdapter::new();
    let slot = |mode, name: &str| FnParamType { mode, name: None, ty: TypeExpr::named(name) };
    let contract = |item: &Item| Contract::new(LANGUAGE, extract_contract(item).surface);
    let base = sig(vec![slot(ParamMode::Read, "Account")], TypeExpr::named("Receipt"), &[], false, &[]);
    let base_contract = contract(&base);
    assert_eq!(adapter.classify_compat(&base_contract, &contract(&base.clone())), CompatClass::Identical);
    let variants = [
        ("param mode", sig(vec![slot(ParamMode::Edit, "Account")], TypeExpr::named("Receipt"), &[], false, &[])),
        ("param type", sig(vec![slot(ParamMode::Read, "Receipt")], TypeExpr::named("Receipt"), &[], false, &[])),
        ("extra param", sig(vec![slot(ParamMode::Read, "Account"), slot(ParamMode::Take, "Int")], TypeExpr::named("Receipt"), &[], false, &[])),
        ("return type", sig(vec![slot(ParamMode::Read, "Account")], TypeExpr::named("Account"), &[], false, &[])),
        ("effects", sig(vec![slot(ParamMode::Read, "Account")], TypeExpr::named("Receipt"), &["io"], false, &[])),
        ("FnOnce", sig(vec![slot(ParamMode::Read, "Account")], TypeExpr::named("Receipt"), &[], true, &[])),
    ];
    let mut surfaces = BTreeSet::from([base_contract.surface.clone()]);
    for (what, item) in &variants {
        let changed = contract(item);
        assert_eq!(adapter.classify_compat(&base_contract, &changed), CompatClass::Breaking, "{what}: {}", changed.surface);
        assert!(surfaces.insert(changed.surface.clone()), "{what} collides: {}", changed.surface);
    }
    // An effect on the `Fn` parameter type never collides with the function's own effect.
    let inner = contract(&sig(vec![], TypeExpr::named("Int"), &["io"], false, &[]));
    let outer = contract(&sig(vec![], TypeExpr::named("Int"), &[], false, &["io"]));
    assert_ne!(inner.contract_hash, outer.contract_hash, "{} vs {}", inner.surface, outer.surface);
    // Nested function types: an effect on the returned `Fn` differs from one on the outer `Fn`.
    let nested = |inner: &[&str], outer: &[&str]| {
        let set = EffectSet { effects: inner.iter().map(|n| (*n).to_string()).collect() };
        let ret = TypeExpr::Fn { params: Vec::new(), ret: Box::new(TypeExpr::named("Int")), effects: Box::new(set), once: false, contracts: Box::default() };
        contract(&sig(Vec::new(), ret, outer, false, &[]))
    };
    let (on_inner, on_outer) = (nested(&["io"], &[]), nested(&[], &["io"]));
    assert_ne!(on_inner.contract_hash, on_outer.contract_hash, "{} vs {}", on_inner.surface, on_outer.surface);
    // The same holds for a record field, whose surface is not rendered as a signature.
    let record = |item: Item| {
        let Item::ExternFn(sig) = item else { panic!("extern fn") };
        let field = sal_core::Field { name: "cb".into(), ty: sig.params[0].ty.clone(), is_private: false, is_ghost: false, span: Span::default() };
        let decl = sal_core::RecordDecl { name: "Hook".into(), is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None, type_params: Vec::new(), fields: vec![field], invariants: Vec::new(), namespace: Vec::new(), visibility: Visibility::Public, span: Span::default() };
        contract(&Item::Record(decl))
    };
    let curried = |inner: &[&str], outer: &[&str]| {
        let set = EffectSet { effects: inner.iter().map(|n| (*n).to_string()).collect() };
        let ret = TypeExpr::Fn { params: Vec::new(), ret: Box::new(TypeExpr::named("Int")), effects: Box::new(set), once: false, contracts: Box::default() };
        record(sig(Vec::new(), ret, outer, false, &[]))
    };
    let (field_inner, field_outer) = (curried(&["io"], &[]), curried(&[], &["io"]));
    assert_ne!(field_inner.contract_hash, field_outer.contract_hash, "{} vs {}", field_inner.surface, field_outer.surface);
    // Parsed source agrees: `FnOnce` and `Fn` signatures hash differently, bodies do not matter.
    let parsed = |src: &str| adapter.parse_symbol(src).ok().and_then(|p| p.contract).unwrap_or_else(|| panic!("{src}"));
    let fn_src = "function run(cb: Fn(Account) returns Receipt) returns Int\n  return 0\nend\n";
    let body_only = parsed(&fn_src.replace("return 0", "return 1"));
    assert_eq!(adapter.classify_compat(&parsed(fn_src), &body_only), CompatClass::Identical);
    assert_eq!(adapter.classify_compat(&parsed(fn_src), &parsed(&fn_src.replace("Fn(", "FnOnce("))), CompatClass::Breaking);
}

#[test]
fn rename_updates_fn_types_and_closure_bodies_but_not_closure_binders() {
    let src = "function run(cb: Fn(read Account, edit Account) returns Receipt effects [io], a: Account) returns Receipt\n  effects [io]\ndo\n  let r = cb(a, a)\n  let f: FnOnce(Account) returns Receipt = function(x: Account) returns Receipt do\n    return audit(x)\n  end\n  let g = function(audit: Fn(Account) returns Receipt, y: Account) returns Receipt do\n    return audit(y)\n  end\n  return audit(a)\nend\n";
    let (types, n) = rename(src, "Account", "Customer");
    assert_eq!(n, 7, "{types}");
    assert!(types.contains("Fn(read Customer, edit Customer) returns Receipt effects [io], a: Customer)"), "{types}");
    assert!(types.contains("let f: FnOnce(Customer) returns Receipt = function(x: Customer)"), "{types}");
    let (calls, n) = rename(src, "audit", "review");
    assert_eq!(n, 2, "{calls}");
    assert!(calls.contains("    return review(x)\n") && calls.contains("  return review(a)\n"), "{calls}");
    assert!(calls.contains("function(audit: Fn(Account)") && calls.contains("    return audit(y)\n"), "{calls}");
    parse_module(&format!("{TYPES}{calls}")).unwrap_or_else(|e| panic!("renamed source parses: {e}\n{calls}"));
    // `cb` is an `Fn`-typed parameter: renaming a top-level `cb` leaves the local call alone.
    assert_eq!(rename(src, "cb", "hook").1, 0);
    // A non-function local never shadows a callee (the checker resolves `audit(...)` globally).
    let (int_param, n) = rename("function o(v: Int) returns Int\n  let g = function(audit: Int) returns Int do\n    return audit(audit)\n  end\n  return v\nend\n", "audit", "review");
    assert_eq!(n, 1, "{int_param}");
    assert!(int_param.contains("return review(audit)"), "{int_param}");
}

#[test]
fn rename_scopes_closure_lets_and_survives_bodies_without_do() {
    // No `do` on the function: the closure's own `do ... end` must not end the body scan.
    let src = "function o(v: Account) returns Receipt\n  let g = function(k: Account) returns Receipt do\n    let early = audit(k)\n    let audit = function(n: Account) returns Receipt do\n      return Receipt(total: 1)\n    end\n    if true\n      let refund = function(n: Account) returns Receipt do\n        return audit(n)\n      end\n      return refund(k)\n    end\n    return refund(k)\n  end\n  return audit(v)\nend\n";
    let (out, n) = rename(src, "audit", "review");
    assert!(out.contains("let early = review(k)") && out.contains("  return review(v)\n"), "{out}");
    assert!(out.contains("        return audit(n)\n"), "inner `let audit` shadows: {out}");
    assert_eq!(n, 2, "{out}");
    let (out, n) = rename(src, "refund", "rebate");
    assert_eq!(n, 1, "only the call after the `if` block names the top-level `refund`: {out}");
    assert!(out.contains("      return refund(k)\n") && out.contains("    return rebate(k)\n"), "{out}");
    let (out, n) = rename(src, "Receipt", "Slip");
    assert_eq!(n, 5, "{out}");
    assert!(out.ends_with("  return audit(v)\nend\n") && !out.contains("Receipt"), "{out}");
}

const APPLY: &str = "record MyType\n  id: Int\nend\nfunction apply<t>(cb: t) returns Int\n  return 0\nend\n";

#[test]
fn rename_sees_fn_types_inside_call_type_arguments() {
    let src = "function go(cb: Fn(MyType) returns Int) returns Int\n  return apply<Fn(MyType) returns Int>(cb)\nend\n";
    parse_module(&format!("{APPLY}{src}")).unwrap_or_else(|e| panic!("source parses: {e}"));
    let (callee, n) = rename(src, "apply", "run");
    assert_eq!((callee.as_str(), n), ("function go(cb: Fn(MyType) returns Int) returns Int\n  return run<Fn(MyType) returns Int>(cb)\nend\n", 1));
    let (ty, n) = rename(src, "MyType", "Thing");
    assert_eq!((ty.as_str(), n), ("function go(cb: Fn(Thing) returns Int) returns Int\n  return apply<Fn(Thing) returns Int>(cb)\nend\n", 2));
    // Modes, effects and a `>>` closing a nested type argument inside the `Fn(...)`.
    let rich = "function go(cb: Fn(read MyType) returns Box<MyType> effects [io]) returns Int\n  return apply<Fn(read MyType) returns Box<MyType> effects [io]>(cb) + apply<Fn(MyType) returns Box<MyType>>(cb)\nend\n";
    let (out, n) = rename(rich, "MyType", "Thing");
    assert_eq!(n, 6, "{out}");
    assert!(!out.contains("MyType") && out.contains("apply<Fn(Thing) returns Box<Thing>>(cb)"), "{out}");
    assert_eq!(rename(rich, "apply", "run").1, 2);
    // Spaced `<`/`>` stay comparisons: `apply` there is a bare name, never a callee.
    assert_eq!(rename("function f(apply: Int, b: Int) returns Bool\n  return apply < b > (b)\nend\n", "apply", "run").1, 0);
}

#[test]
fn renaming_a_symbol_named_fn_never_rewrites_fn_type_syntax() {
    let src = "function go(cb: Fn(Int) returns Fn(Int) returns Int) returns Int\n  let f: FnOnce(Int) returns Int = function(k: Fn(Int) returns Int) returns Int do\n    return 1\n  end\n  return apply<Fn(Int) returns Int>(cb)\nend\nrecord Hook\n  cb: Fn(Int) returns Int\nend\n";
    assert_eq!(rename(src, "Fn", "Func"), (src.to_string(), 0));
    assert_eq!(rename(src, "FnOnce", "Once"), (src.to_string(), 0));
}

#[test]
fn local_values_never_shadow_type_names() {
    let src = "function go(k: Int) returns Int\n  let Receipt = function(n: Int) returns Int do\n    return n\n  end\n  let r: Receipt = audit(Account(id: k))\n  let c = r as Receipt\n  return Receipt(1)\nend\n";
    let (out, n) = rename(src, "Receipt", "Slip");
    assert_eq!(n, 2, "{out}");
    assert!(out.contains("let r: Slip = ") && out.contains("r as Slip") && out.contains("return Receipt(1)"), "{out}");
    // A postfix unit wrap names the unit type even when a local function value shares its name.
    let unit = "function go(k: Int) returns Int\n  let Cents = function(n: Int) returns Int do\n    return n\n  end\n  let c = 5 Cents\n  return Cents(1)\nend\n";
    let (out, n) = rename(unit, "Cents", "Pennies");
    assert!(n == 1 && out.contains("let c = 5 Pennies") && out.contains("return Cents(1)"), "{out}");
}

#[test]
fn var_bindings_and_callable_aliases_shadow_callees() {
    let top = "function add(a: Int) returns Int\n  return a\nend\n";
    let var_fn = "function go(k: Int) returns Int\n  var add = function(n: Int) returns Int do\n    return n\n  end\n  return add(k)\nend\n";
    let alias = "function go(cb: Fn(Int) returns Int, k: Int) returns Int\n  let add = cb\n  return add(k)\nend\n";
    let var_alias = "function go(cb: Fn(Int) returns Int, k: Int) returns Int\n  var add = cb\n  return add(k)\nend\n";
    for src in [var_fn, alias, var_alias] {
        parse_module(&format!("{top}{src}")).unwrap_or_else(|e| panic!("parses: {e}\n{src}"));
        assert!(!names(src).contains("add"), "local function value: {src}");
        assert_eq!(rename(src, "add", "plus"), (src.to_string(), 0));
    }
    // Controls: a non-function `var` / alias leaves `add(...)` naming the top-level `add`.
    let var_int = "function go(k: Int) returns Int\n  var add = k\n  return add(k)\nend\n";
    let int_alias = "function go(n: Int, k: Int) returns Int\n  let add = n\n  return add(k)\nend\n";
    for src in [var_int, int_alias] {
        assert!(names(src).contains("add"), "{src}");
        let (out, n) = rename(src, "add", "plus");
        assert!(n == 1 && out.contains("return plus(k)"), "{out}");
    }
    // `var` is contextual: elsewhere it is an ordinary name.
    let (out, n) = rename("function go(var: Int) returns Int\n  return add(var)\nend\n", "add", "plus");
    assert!(n == 1 && out.contains("plus(var)"), "{out}");
}

#[test]
fn calls_returning_fn_values_shadow_callees() {
    let decls = "function makeAdder(n: Int) returns Fn(Int) returns Int\n  return function(k: Int) returns Int do\n    return k\n  end\nend\nfunction makeInt(n: Int) returns Int\n  return n\nend\nfunction add(a: Int) returns Int\n  return a\nend\n";
    let shadowed = "function run(k: Int) returns Int\n  let add = makeAdder(1)\n  return add(k)\nend\n";
    let plain = "function plain(k: Int) returns Int\n  let add = makeInt(1)\n  return add(k)\nend\n";
    let src = format!("{decls}{shadowed}{plain}");
    let snap = import(&src);
    let run = edges(&snap, "sal:value:run");
    assert!(run.contains("sal:value:makeAdder") && !run.contains("sal:value:add"), "{run:?}");
    assert!(edges(&snap, "sal:value:plain").contains("sal:value:add"), "an `Int` local never shadows");
    let adapter = SalAdapter::new();
    let stored = &snap.symbols["sal:value:run"];
    let (analyzed, _) = adapter.analyze_symbol(&snap, stored).unwrap_or_else(|e| panic!("analyze: {e}"));
    assert_eq!(analyzed, stored.refs);
    // Rename sees `makeAdder`'s declaration in the same source text.
    let (out, n) = rename(&src, "add", "plus");
    assert_eq!(n, 1, "{out}");
    assert!(out.contains("let add = makeAdder(1)\n  return add(k)") && out.contains("let add = makeInt(1)\n  return plus(k)"), "{out}");
}

#[test]
fn a_let_binds_only_after_its_whole_multi_line_initialiser() {
    let src = "function go(k: Int) returns Int\n  let add: Fn(Int) returns Int =\n    add(1)\n  return add(k)\nend\n";
    let (out, n) = rename(src, "add", "plus");
    assert_eq!((out.as_str(), n), ("function go(k: Int) returns Int\n  let add: Fn(Int) returns Int =\n    plus(1)\n  return add(k)\nend\n", 1));
    // Unclosed brackets, a trailing operator or a leading operator continue the initialiser.
    let spread = "function go(k: Int) returns Int\n  let add: Fn(Int) returns Int = pick(\n    add(1),\n    add(2))\n  let sub: Fn(Int) returns Int = sub(1) +\n    sub(2)\n    + sub(3)\n  return add(sub(k))\nend\n";
    let (out, n) = rename(spread, "add", "plus");
    assert_eq!(n, 2, "{out}");
    assert!(out.contains("plus(1),\n    plus(2))") && out.contains("return add(sub(k))"), "{out}");
    let (out, n) = rename(spread, "sub", "minus");
    assert_eq!(n, 3, "{out}");
    assert!(out.contains("minus(1) +\n    minus(2)\n    + minus(3)") && out.contains("return add(sub(k))"), "{out}");
    // A line ending in a type's `>` / `>>` ends the initialiser: `add(1)` is the local.
    for ty in ["Box<Int>", "Box<Box<Int>>"] {
        let src = format!("function go(cb: Fn(Int) returns {ty}) returns Int\n  let add: Fn(Int) returns {ty} = cb as Fn(Int) returns {ty}\n  return add(1)\nend\n");
        assert_eq!(rename(&src, "add", "plus"), (src.clone(), 0));
    }
    parse_module(&format!("function pick(a: Int, b: Int) returns Fn(Int) returns Int\n  return function(n: Int) returns Int do\n    return n\n  end\nend\n{}", spread.replace("sub(1) +\n    sub(2)\n    + sub(3)", "pick(1, 2)"))).unwrap_or_else(|e| panic!("parses: {e}"));
}

#[test]
fn a_body_without_do_ends_at_its_own_end() {
    let src = "function go(k: Int) returns Int\n  if k > 0\n    return 1\n  else if k < 0\n    return 2\n  else\n    for i in 0..3\n      let x = i\n    end\n  end\n  match k\n    case 0\n      return 0\n    case _\n      return add(k)\n  end\n  return add(k)\nend\nrecord Hold\n  v: Account\nend\nfunction add(a: Account) returns Int\n  return a.id\nend\n";
    parse_module(&format!("{TYPES}{src}")).unwrap_or_else(|e| panic!("parses: {e}"));
    let (out, n) = rename(src, "Account", "Customer");
    assert!(n == 2 && out.contains("  v: Customer\n") && out.contains("function add(a: Customer)"), "{out}");
    // Not a definition rename: the later `function add` header is a declaration, never a call.
    let (out, n) = rename(src, "add", "plus");
    assert!(n == 2 && out.contains("function add(a: Account)") && !out.contains("add(k)"), "{out}");
}
