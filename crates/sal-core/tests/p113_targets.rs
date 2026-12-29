//! Phase 1.1.3 closure target compatibility and semantic contract hashing, on hand-built ASTs.

mod common;

use common::ast;
use sal_core::ast::CallArg;
use sal_core::checker::effects_from;
use sal_core::{
    BinOp, ContractClause, EffectSet, Expr, FnDecl, FnParamType, FnSig, Item, Module,
    Param, ParamMode, RecordDecl, Field, Span, Stmt, SymbolTargetReport, TargetId,
    TargetIncompatibilityReason as Why, TypeExpr, Visibility, analyze_module_targets,
    SymbolRef, SymbolRefKind, extract_contract, extract_refs, parse_module,
};

fn fn_ty(params: &[(ParamMode, &str)], ret: TypeExpr, fx: &[&str], once: bool) -> TypeExpr {
    let params = params.iter().map(|(mode, t)| FnParamType { mode: *mode, name: None, ty: ast::ty(t) }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(effects_from(fx)), once, contracts: Box::default() }
}

fn param(mode: ParamMode, name: &str, param_ty: TypeExpr, span: Span) -> Param {
    Param { mode, name: name.to_string(), ty: param_ty, default: None, span }
}

fn var(name: &str, span: Span) -> Expr {
    Expr::Var(name.to_string(), span)
}

fn call(callee: &str, args: Vec<Expr>, span: Span) -> Expr {
    let args = args.into_iter().map(|expr| CallArg { mode: ParamMode::Read, name: None, expr, span }).collect();
    Expr::Call { callee: callee.to_string(), args, span, type_args: Vec::new() }
}

fn ret(value: Expr, span: Span) -> Stmt {
    Stmt::Return { value: Some(value), span }
}

fn let_(name: &str, var_ty: TypeExpr, value: Expr, span: Span) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty: Some(var_ty), value, span }
}

fn closure(params: Vec<Param>, ret_type: TypeExpr, fx: &[&str], body: Vec<Stmt>, span: Span) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret_type), effects: Box::new(effects_from(fx)), body, span }
}

fn func(name: &str, params: Vec<Param>, ret_ty: TypeExpr, contracts: Vec<ContractClause>, body: Vec<Stmt>) -> Item {
    let sig = FnSig {
        name: name.to_string(),
        is_unsafe: false,
        is_ghost: false, gpu_stage: None, link_name: None,
        type_params: Vec::new(),
        params,
        ret: ret_ty,
        effects: EffectSet::none(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: Span::default(),
    };
    Item::Fn(FnDecl { sig, export_name: None, contracts, body, target_overrides: Vec::new() })
}

const S: Span = Span::new(1, 1);

/// `apply(f: Fn(Int32) returns Int32, x: Int32)` calls `f` by name; `applyIndirect` through `CallExpr`.
fn higher_order_fns() -> Vec<Item> {
    let f = || param(ParamMode::Read, "f", fn_ty(&[(ParamMode::Read, "Int32")], ast::ty("Int32"), &[], false), S);
    let x = || param(ParamMode::Read, "x", ast::ty("Int32"), S);
    let indirect = Expr::CallExpr {
        callee: Box::new(var("f", S)),
        args: vec![CallArg { mode: ParamMode::Read, name: None, expr: var("x", S), span: S }],
        span: S,
    };
    vec![
        func("apply", vec![f(), x()], ast::ty("Int32"), vec![], vec![ret(call("f", vec![var("x", S)], S), S)]),
        func("applyIndirect", vec![f(), x()], ast::ty("Int32"), vec![], vec![ret(indirect, S)]),
    ]
}

/// `user(x: Int32)` passes a closure literal with `body` (over `y: Int32`) straight to `apply`.
fn analyze_user(body: Vec<Stmt>) -> (SymbolTargetReport, SymbolTargetReport) {
    let lambda = closure(vec![param(ParamMode::Read, "y", ast::ty("Int32"), S)], ast::ty("Int32"), &[], body, S);
    let user_body = vec![ret(call("apply", vec![lambda, var("x", S)], S), S)];
    let mut items = higher_order_fns();
    items.push(func("user", vec![param(ParamMode::Read, "x", ast::ty("Int32"), S)], ast::ty("Int32"), vec![], user_body));
    let report = analyze_module_targets(&Module { items });
    (report.functions["user"].clone(), report.functions["apply"].clone())
}

fn add(lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary { op: BinOp::Add, lhs: Box::new(lhs), rhs: Box::new(rhs), span: S }
}

#[test]
fn pure_non_escaping_int32_closure_lowers_on_all_nine_targets() {
    let (user, apply) = analyze_user(vec![ret(add(var("y", S), var("y", S)), S)]);
    assert_eq!(user.facts.compatible_targets, TargetId::ALL.to_vec(), "{user}");
    assert_eq!(apply.facts.compatible_targets, TargetId::ALL.to_vec(), "{apply}");
    let report = analyze_module_targets(&Module { items: higher_order_fns() });
    let indirect = &report.functions["applyIndirect"];
    assert_eq!(indirect.facts.compatible_targets, TargetId::ALL.to_vec(), "{indirect}");
    assert!(!user.facts.is_recursive && !user.facts.may_alloc);
}

#[test]
fn closure_body_features_are_attributed_to_the_enclosing_function() {
    let float = let_("z", ast::ty("Float64"), Expr::FloatLit(1.5, "1.5".to_string(), S), S);
    let (user, _) = analyze_user(vec![float, ret(var("y", S), S)]);
    assert!(!user.is_compatible(TargetId::Wgsl), "{user}");
    assert!(user.reasons(TargetId::Wgsl).contains(&Why::Uses64BitScalar("Float64".to_string())));
    assert!(user.is_compatible(TargetId::St) && user.is_compatible(TargetId::C11), "{user}");

    let own = TypeExpr::Generic { name: "Own".to_string(), args: vec![ast::ty("Int32")] };
    let (user, _) = analyze_user(vec![let_("b", own, var("y", S), S), ret(var("y", S), S)]);
    assert_eq!(user.facts.compatible_targets, vec![TargetId::Native, TargetId::Wasm, TargetId::Wasi], "{user}");

    let effectful = closure(vec![], ast::ty("Unit"), &["io"], vec![], S);
    let (user, _) = analyze_user(vec![Stmt::Expr { expr: call("run", vec![effectful], S), span: S }, ret(var("y", S), S)]);
    assert!(user.reasons(TargetId::Native).contains(&Why::TransitiveCallee("run".to_string())));
    assert!(user.facts.may_suspend && user.reasons(TargetId::St).contains(&Why::UsesEffect("io".to_string())));
}

#[test]
fn string_equality_inside_a_closure_is_attributed_to_its_user() {
    let s = |name: &str| param(ParamMode::Read, name, ast::ty("String"), S);
    let eq = Expr::Binary { op: BinOp::Eq, lhs: Box::new(var("a", S)), rhs: Box::new(var("b", S)), span: S };
    let lambda = closure(vec![s("a"), s("b")], ast::ty("Bool"), &[], vec![ret(eq, S)], S);
    let check_ty = fn_ty(&[(ParamMode::Read, "String"), (ParamMode::Read, "String")], ast::ty("Bool"), &[], false);
    let check = func("check", vec![param(ParamMode::Read, "f", check_ty, S)], ast::ty("Bool"), vec![], vec![
        ret(Expr::BoolLit(true, S), S),
    ]);
    let user = func("same", vec![], ast::ty("Bool"), vec![], vec![ret(call("check", vec![lambda], S), S)]);
    let report = analyze_module_targets(&Module { items: vec![check, user] });
    let same = &report.functions["same"];
    assert!(same.reasons(TargetId::Wgsl).contains(&Why::UsesBuiltin("stringEquals".to_string())), "{same}");
    assert!(same.reasons(TargetId::St).contains(&Why::UsesBuiltin("stringEquals".to_string())), "{same}");
    assert!(same.is_compatible(TargetId::Native) && same.is_compatible(TargetId::Swift) && same.is_compatible(TargetId::C11), "{same}");
}

#[test]
fn recursion_through_a_closure_body_is_detected() {
    let (user, _) = analyze_user(vec![ret(call("user", vec![var("y", S)], S), S)]);
    assert!(user.facts.is_recursive, "{user}");
    assert!(user.reasons(TargetId::St).contains(&Why::UsesRecursion));
}

#[test]
fn escaping_function_values_are_payload_choices_device_targets_reject() {
    let adder = fn_ty(&[(ParamMode::Read, "Int32")], ast::ty("Int32"), &[], false);
    let body = vec![ret(add(var("y", S), var("n", S)), S)];
    let lambda = closure(vec![param(ParamMode::Read, "y", ast::ty("Int32"), S)], ast::ty("Int32"), &[], body, S);
    let make = func("makeAdder", vec![param(ParamMode::Read, "n", ast::ty("Int32"), S)], adder.clone(), vec![], vec![ret(lambda, S)]);
    let handler = Item::Record(RecordDecl {
        name: "Handler".to_string(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".to_string(), ty: adder, is_private: false, is_ghost: false, span: S }],
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: S,
    });
    let report = analyze_module_targets(&Module { items: vec![make, handler] });
    for symbol in [&report.functions["makeAdder"], &report.types["Handler"]] {
        assert_eq!(symbol.facts.compatible_targets, common::CPU_AND_HOSTED.to_vec(), "{symbol}");
        for device in [TargetId::Wgsl, TargetId::St] {
            assert_eq!(symbol.reasons(device), [Why::UsesPayloadChoice], "{symbol}");
        }
    }
}

/// A function whose signature takes a function type and whose `requires` holds a closure.
#[derive(Clone)]
struct Hashed {
    once: bool,
    mode: ParamMode,
    outer_fx: &'static [&'static str],
    inner_fx: &'static [&'static str],
    closure_mode: ParamMode,
    bound: i128,
    span: Span,
}

impl Default for Hashed {
    fn default() -> Self {
        let read = ParamMode::Read;
        Self { once: false, mode: read, outer_fx: &[], inner_fx: &[], closure_mode: read, bound: 0, span: S }
    }
}

fn hash(h: &Hashed) -> String {
    let sp = h.span;
    let inner = fn_ty(&[(ParamMode::Read, "Int32")], ast::ty("Int32"), h.inner_fx, false);
    let curried = fn_ty(&[(h.mode, "Int32")], inner, h.outer_fx, h.once);
    let gt = Expr::Binary { op: BinOp::Gt, lhs: Box::new(var("y", sp)), rhs: Box::new(Expr::IntLit(h.bound, sp)), span: sp };
    let lambda = closure(vec![param(h.closure_mode, "y", ast::ty("Int32"), sp)], ast::ty("Bool"), &[], vec![ret(gt, sp)], sp);
    let indirect = Expr::CallExpr { callee: Box::new(call("pick", vec![lambda], sp)), args: vec![], span: sp };
    let item = func("hof", vec![param(ParamMode::Read, "f", curried, sp)], ast::ty("Int32"), vec![
        ContractClause::Requires(indirect, sp),
    ], vec![ret(Expr::IntLit(0, sp), sp)]);
    extract_contract(&item).hash
}

#[test]
fn function_types_and_closures_hash_canonically_and_distinctly() {
    let base = hash(&Hashed::default());
    let variants = [
        Hashed { once: true, ..Hashed::default() },
        Hashed { mode: ParamMode::Edit, ..Hashed::default() },
        Hashed { mode: ParamMode::Take, ..Hashed::default() },
        Hashed { outer_fx: &["io"], ..Hashed::default() },
        Hashed { inner_fx: &["io"], ..Hashed::default() },
        Hashed { closure_mode: ParamMode::Take, ..Hashed::default() },
        Hashed { bound: 1, ..Hashed::default() },
    ];
    let hashes: Vec<String> = variants.iter().map(hash).collect();
    for (variant, h) in hashes.iter().enumerate() {
        assert_ne!(*h, base, "variant {variant} must change the hash");
    }
    // `Fn(Int32) returns Fn(Int32) returns Int32 effects [io]` displays the same either way.
    assert_ne!(hashes[3], hashes[4], "the effect's nesting level must change the hash");
    assert_eq!(hash(&Hashed { span: Span::new(42, 7), ..Hashed::default() }), base);
    assert_eq!(hash(&Hashed { outer_fx: &["net", "io"], ..Hashed::default() }), hash(&Hashed { outer_fx: &["io", "net"], ..Hashed::default() }));
}

#[test]
fn signatures_without_function_types_keep_their_historical_surface() {
    let plain = func("plain", vec![param(ParamMode::Read, "x", ast::ty("Int32"), S)], ast::ty("Int32"), vec![], vec![]);
    let contract = extract_contract(&plain);
    assert_eq!(contract.surface, "function plain(x: Int32) returns Int32");
}

#[test]
fn calls_inside_a_closure_body_are_symbol_refs() {
    let lambda = closure(vec![], ast::ty("Int32"), &[], vec![ret(call("helper", vec![], S), S)], S);
    let outer = func("outer", vec![], ast::ty("Int32"), vec![], vec![ret(call("apply", vec![lambda], S), S)]);
    let refs = extract_refs(&outer);
    assert!(refs.contains(&SymbolRef { name: "helper".to_string(), kind: SymbolRefKind::Calls }), "{refs:?}");
}

#[test]
fn field_indirect_calls_and_method_calls_hash_distinctly() {
    let one = || vec![CallArg { mode: ParamMode::Read, name: None, expr: Expr::IntLit(1, S), span: S }];
    let field = Expr::FieldAccess { base: Box::new(var("r", S)), field: "cb".to_string(), span: S };
    let indirect = Expr::CallExpr { callee: Box::new(field), args: one(), span: S };
    let method = Expr::MethodCall { receiver: Box::new(var("r", S)), method: "cb".to_string(), args: one(), span: S };
    let hash_of = |call: Expr| {
        let gt = Expr::Binary { op: BinOp::Gt, lhs: Box::new(call), rhs: Box::new(Expr::IntLit(0, S)), span: S };
        let r = param(ParamMode::Read, "r", ast::ty("Handler"), S);
        extract_contract(&func("guarded", vec![r], ast::ty("Int32"), vec![ContractClause::Requires(gt, S)], vec![])).hash
    };
    assert_ne!(hash_of(indirect), hash_of(method), "`(r.cb)(1)` and `r.cb(1)` are different contracts");
}

fn analyze_src(src: &str) -> sal_core::ModuleTargetReport {
    analyze_module_targets(&parse_module(src).expect("parse"))
}

const STORED_FN_VALUES: &str = "record Box<a>\n  value: a\nend\n\nfunction apply(f: Fn(Int32) returns Int32, x: Int32) returns Int32\ndo\n  return f(x)\nend\n\nfunction boxed() returns Int32\ndo\n  let b = Box(value: function(n: Int32) returns Int32 do\n    return n + 1\n  end)\n  return 0\nend\n\nfunction aliased(cb: Fn(Int32) returns Int32, x: Int32) returns Int32\ndo\n  let g = cb\n  return g(x)\nend\n\nfunction chosen(flag: Bool, cb1: Fn(Int32) returns Int32, cb2: Fn(Int32) returns Int32, x: Int32) returns Int32\ndo\n  return (if flag\n    cb1\n  else\n    cb2\n  end)(x)\nend\n\nfunction direct(cb: Fn(Int32) returns Int32, x: Int32) returns Int32\ndo\n  let y = cb(x)\n  let z = (cb)(y)\n  return apply(cb, z)\nend\n";

/// A function value stored in a constructor, bound to an untyped local, or chosen at run time
/// is a defunctionalized payload, which WGSL and ST reject; calls through a `Fn` parameter and
/// passing it on to a `Fn` parameter stay statically specialized.
#[test]
fn stored_aliased_and_chosen_function_values_are_rejected_on_device_targets() {
    let report = analyze_src(STORED_FN_VALUES);
    for name in ["boxed", "aliased", "chosen"] {
        let symbol = &report.functions[name];
        for device in [TargetId::Wgsl, TargetId::St] {
            assert!(symbol.reasons(device).contains(&Why::UsesPayloadChoice), "{name} on {device:?}: {symbol}");
        }
        assert!(symbol.is_compatible(TargetId::Native), "{name}: {symbol}");
    }
    let direct = &report.functions["direct"];
    assert_eq!(direct.facts.compatible_targets, TargetId::ALL.to_vec(), "{direct}");
}

const SCOPED_FN_LOCALS: &str = "function run(h: Fn(Fn(Int) returns Int) returns Int) returns Int\ndo\n  return 0\nend\n\nfunction branch(flag: Bool, cb: Fn(Int) returns Int, x: Int) returns Int\ndo\n  if flag\n    let printInt: Fn(Int) returns Int = cb\n    let y = printInt(x)\n  end\n  let z = printInt(x)\n  return x\nend\n\nfunction lambda(x: Int) returns Int\ndo\n  let a = run(function(printInt: Fn(Int) returns Int) returns Int do\n    return printInt(1)\n  end)\n  return printInt(x)\nend\n";

/// A `Fn` local bound inside a block or a closure ends with it: the later `printInt(x)` is the
/// `io` builtin again, not a call through the vanished local.
#[test]
fn fn_locals_do_not_leak_out_of_blocks_or_closures() {
    let report = analyze_src(SCOPED_FN_LOCALS);
    for name in ["branch", "lambda"] {
        let symbol = &report.functions[name];
        assert!(symbol.facts.may_suspend, "{name}: {symbol}");
        assert!(symbol.reasons(TargetId::St).contains(&Why::UsesEffect("io".to_string())), "{name}: {symbol}");
    }
}

const SHADOWED_CALLEES: &str = "function outer(cb: Fn(Int) returns Int, helper: Int, x: Int) returns Int\ndo\n  let local = function(n: Int) returns Int do\n    return apply(n)\n  end\n  let a = run(function(inner: Fn(Int) returns Int) returns Int do\n    return inner(1)\n  end)\n  if x > 0\n    let typed: Fn(Int) returns Int = cb\n    let b = typed(1)\n  end\n  let c = typed(2) + helper(3)\n  return cb(x) + local(x)\nend\n\nfunction probe(f: Fn(Int) returns Int) returns Int\ndo\n  let g = run(function(f: Int) returns Int do\n    return f(1)\n  end)\n  return f(2)\nend\n";

/// Calls through `Fn` parameters, closure parameters and closure-valued locals are never symbol
/// edges while in scope; a non-`Fn` local (`helper: Int`) leaves the top-level name callable.
#[test]
fn extract_refs_ignores_calls_through_local_function_values() {
    let module = parse_module(SHADOWED_CALLEES).expect("parse");
    let calls = |item: &Item| -> Vec<String> {
        let refs = extract_refs(item);
        refs.into_iter().filter(|r| r.kind == SymbolRefKind::Calls).map(|r| r.name).collect()
    };
    assert_eq!(calls(&module.items[0]), ["apply", "helper", "run", "typed"]);
    assert_eq!(calls(&module.items[1]), ["f", "run"]);
}

const NAMESPACED_HOF: &str = "namespace dsp\n  function apply(f: Fn(Int32) returns Int32, x: Int32) returns Int32\n    return f(x)\n  end\n  function inner(x: Int32) returns Int32\n    return apply(function(y: Int32) returns Int32 do\n      return y + 1\n    end, x)\n  end\nend\nfunction outer(x: Int32) returns Int32\n  return dsp::apply(function(y: Int32) returns Int32 do\n    return y + 1\n  end, x)\nend\n";

/// A closure passed to a namespaced function's `Fn` parameter, by its qualified name or from
/// inside the namespace, is still specialized statically and lowers everywhere.
#[test]
fn closures_passed_to_namespaced_fn_parameters_stay_device_compatible() {
    let report = analyze_src(NAMESPACED_HOF);
    for name in ["inner", "outer"] {
        let (key, symbol) = report.functions.iter().find(|(key, _)| key.ends_with(name)).expect(name);
        assert_eq!(symbol.facts.compatible_targets, TargetId::ALL.to_vec(), "{key}: {symbol}");
    }
}

const EDIT_CAPTURES: &str = "record Acc\n  total: Int32\nend\n\nrecord Handler\n  cb: Fn(Int32) returns Int32\nend\n\nfunction apply(f: Fn(Int32) returns Int32, x: Int32) returns Int32\ndo\n  return f(x)\nend\n\nfunction readCapture(x: Int32) returns Int32\ndo\n  return apply(function(v: Int32) returns Int32 do\n    return v + x\n  end, x)\nend\n\nfunction scalarEdit(x: Int32) returns Int32\ndo\n  var acc: Int32 = 0\n  let r = apply(function(v: Int32) returns Int32 do\n    acc = acc + v + 1\n    return acc\n  end, x)\n  return acc + r\nend\n\nfunction untypedEdit(x: Int32) returns Int32\ndo\n  var acc = 0\n  let r = apply(function(v: Int32) returns Int32 do\n    acc = acc + v\n    return v\n  end, x)\n  return acc + r\nend\n\nfunction localEdit(x: Int32) returns Int32\ndo\n  return apply(function(v: Int32) returns Int32 do\n    var t: Int32 = v\n    t = t + 1\n    return t\n  end, x)\nend\n\nfunction recordEdit(x: Int32) returns Int32\ndo\n  var a = Acc(total: 0)\n  let r = apply(function(v: Int32) returns Int32 do\n    a.total = a.total + v\n    return v\n  end, x)\n  return a.total + r\nend\n\nfunction viaMethod(h: Handler) returns Int32\ndo\n  return h.cb(37)\nend\n\nfunction viaField(h: Handler) returns Int32\ndo\n  return (h.cb)(37)\nend\n";

/// SEAM-1: Mode A lowers a closure's `edit` capture to an `edit` parameter of its lifted helper,
/// so a scalar `edit` capture carries the scalar-`edit` fact Kotlin and JS reject, while `read`
/// captures and `edit` captures of records lower on all nine targets. SEAM-5: `h.cb(x)` through a
/// record's `Fn` field has exactly the target facts of `(h.cb)(x)`.
#[test]
fn edit_captures_carry_the_scalar_edit_fact_of_their_lifted_parameter() {
    let report = analyze_src(EDIT_CAPTURES);
    for name in ["readCapture", "localEdit", "recordEdit"] {
        let symbol = &report.functions[name];
        assert_eq!(symbol.facts.compatible_targets, TargetId::ALL.to_vec(), "{name}: {symbol}");
    }
    let cpu_and_device: Vec<TargetId> = TargetId::ALL.into_iter().filter(|t| !matches!(t, TargetId::Kotlin | TargetId::Js)).collect();
    for name in ["scalarEdit", "untypedEdit"] {
        let symbol = &report.functions[name];
        assert_eq!(symbol.facts.compatible_targets, cpu_and_device, "{name}: {symbol}");
        for hosted in [TargetId::Kotlin, TargetId::Js] {
            assert_eq!(symbol.reasons(hosted), [Why::UsesScalarEdit], "{name} on {hosted:?}: {symbol}");
        }
    }
    let (via_method, via_field) = (&report.functions["viaMethod"], &report.functions["viaField"]);
    assert_eq!(via_method.targets, via_field.targets, "`h.cb(37)` vs `(h.cb)(37)`");
    assert_eq!(via_method.facts.compatible_targets, common::CPU_AND_HOSTED.to_vec(), "{via_method}");
}
