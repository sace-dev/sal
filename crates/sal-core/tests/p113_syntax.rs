//! Phase 1.1.3 syntax: `Fn` / `FnOnce` function-value types, anonymous `function(...)`
//! closures and indirect `Expr::CallExpr` calls through closure values.

use sal_core::{EffectSet, Expr, FnParamType, Item, ParamMode, Stmt, TypeExpr, parse_module, pretty_print_module};

fn items(src: &str) -> Vec<Item> {
    parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}")).items
}

fn param_types(src: &str) -> Vec<TypeExpr> {
    match items(src).into_iter().next() {
        Some(Item::ExternFn(sig)) => sig.params.into_iter().map(|p| p.ty).collect(),
        other => panic!("expected an extern function, got {other:?}"),
    }
}

fn body(src: &str) -> Vec<Stmt> {
    match items(src).into_iter().next() {
        Some(Item::Fn(f)) => f.body,
        other => panic!("expected a function, got {other:?}"),
    }
}

/// The value of `return <expr>` inside a one-statement function.
fn returned(expr: &str) -> Expr {
    let src = format!("function t() returns Int do\n  return {expr}\nend\n");
    match body(&src).into_iter().next() {
        Some(Stmt::Return { value: Some(e), .. }) => e,
        other => panic!("expected `return <expr>`, got {other:?}"),
    }
}

fn parse_err(src: &str) -> String {
    match parse_module(src) {
        Ok(m) => panic!("expected a parse error, got {m:?}\n{src}"),
        Err(e) => e.message,
    }
}

fn effects(names: &[&str]) -> Box<EffectSet> {
    Box::new(EffectSet { effects: names.iter().map(|s| (*s).to_string()).collect() })
}

fn slot(mode: ParamMode, name: &str) -> FnParamType {
    FnParamType { mode, name: None, ty: TypeExpr::named(name) }
}

fn fn_ty(params: Vec<FnParamType>, ret: TypeExpr, effs: &[&str], once: bool) -> TypeExpr {
    TypeExpr::Fn { params, ret: Box::new(ret), effects: effects(effs), once, contracts: Box::default() }
}

#[test]
fn fn_types_parse_modes_effects_and_once() {
    let tys = param_types(
        "extern function apply(f: Fn(Int, edit Bool, take Token) returns Int effects [io, alloc], g: FnOnce() returns Unit, h: Fn(read Int) returns Int effects none) returns Int\n",
    );
    let three = vec![slot(ParamMode::Read, "Int"), slot(ParamMode::Edit, "Bool"), slot(ParamMode::Take, "Token")];
    assert_eq!(tys[0], fn_ty(three, TypeExpr::named("Int"), &["alloc", "io"], false));
    assert_eq!(tys[1], fn_ty(Vec::new(), TypeExpr::unit(), &[], true));
    assert_eq!(tys[2], fn_ty(vec![slot(ParamMode::Read, "Int")], TypeExpr::named("Int"), &[], false));
    assert_eq!(tys[0].to_string(), "Fn(Int, edit Bool, take Token) returns Int effects [alloc, io]");
    assert_eq!(tys[1].to_string(), "FnOnce() returns Unit");
}

#[test]
fn fn_types_work_in_every_type_position_and_nest() {
    let int_to_int = fn_ty(vec![slot(ParamMode::Read, "Int")], TypeExpr::named("Int"), &[], false);
    let tys = param_types(
        "extern function k(a: Option<Fn(Int) returns Int>, b: Fn(Fn(Int) returns Int) returns Int, c: Result<Fn(Int) returns Option<Int>, Int>) returns Int\n",
    );
    assert_eq!(tys[0], TypeExpr::Generic { name: "Option".into(), args: vec![int_to_int.clone()] });
    let nested = fn_ty(vec![FnParamType { mode: ParamMode::Read, name: None, ty: int_to_int.clone() }], TypeExpr::named("Int"), &[], false);
    assert_eq!(tys[1], nested);
    assert_eq!(tys[1].to_string(), "Fn(Fn(Int) returns Int) returns Int");
    assert!(matches!(&tys[2], TypeExpr::Generic { args, .. } if args.len() == 2), "{:?}", tys[2]);

    let src = "record Button\n  onClick: Fn(Int) returns Int\n  label: String\nend\nchoice Event\n  Click(handler: FnOnce(take Token) returns Unit)\n  Idle\nend\nfunction mk() returns Fn(Int) returns Int do\n  let f: Fn(Int) returns Int = function(x: Int) returns Int do return x end\n  return f\nend\n";
    let all = items(src);
    let Item::Record(rec) = &all[0] else { panic!("record") };
    assert_eq!(rec.fields[0].ty, int_to_int);
    assert_eq!(rec.fields.len(), 2);
    let Item::Choice(ch) = &all[1] else { panic!("choice") };
    assert!(matches!(&ch.variants[0].fields[0].ty, TypeExpr::Fn { once: true, .. }));
    let Item::Fn(f) = &all[2] else { panic!("function") };
    assert_eq!(f.sig.ret, int_to_int);
    assert!(matches!(&f.body[0], Stmt::Let { ty: Some(t), value: Expr::Closure { .. }, .. } if *t == int_to_int));
}

#[test]
fn fn_type_effects_bind_innermost_on_the_same_line() {
    let same = items("extern function mk() returns Fn(Int) returns Int effects [io]\n");
    let Some(Item::ExternFn(sig)) = same.first() else { panic!("extern") };
    assert!(sig.effects.is_pure(), "same-line effects belong to the Fn type");
    assert!(matches!(&sig.ret, TypeExpr::Fn { effects, .. } if !effects.is_pure()));

    let src = "extern function mk() returns Fn(Int) returns Int\n  effects [io]\n";
    let printed = pretty_print_module(&parse_module(src).expect("parse"));
    for text in [src, printed.as_str()] {
        let Some(Item::ExternFn(sig)) = items(text).into_iter().next() else { panic!("extern") };
        assert!(!sig.effects.is_pure(), "next-line effects belong to the function: {text:?}");
        assert!(matches!(&sig.ret, TypeExpr::Fn { effects, .. } if effects.is_pure()), "{text:?}");
    }
}

#[test]
fn fn_types_work_as_explicit_call_type_arguments() {
    let Expr::Call { callee, type_args, .. } = returned("id<Fn(edit Int) returns Option<Int> effects [io]>(f)") else {
        panic!("generic call")
    };
    assert_eq!(callee, "id");
    let want = fn_ty(vec![slot(ParamMode::Edit, "Int")], TypeExpr::Generic { name: "Option".into(), args: vec![TypeExpr::named("Int")] }, &["io"], false);
    assert_eq!(type_args, vec![want]);
    assert!(matches!(returned("Box<FnOnce() returns Unit>(value: f)"), Expr::Call { ref type_args, .. } if type_args.len() == 1));
    // Without an `Fn` head, a parenthesised operand keeps `a<b(c)>(d)` a comparison.
    assert!(matches!(returned("a<b(c)>(d)"), Expr::Binary { .. }));
}

#[test]
fn closures_parse_params_modes_returns_and_effects() {
    let Expr::Closure { params, ret_type, effects: effs, body, .. } =
        returned("function(x: Int, edit y: Int, take z: Token) returns Bool effects [io] do return true end")
    else {
        panic!("closure")
    };
    let modes: Vec<ParamMode> = params.iter().map(|p| p.mode).collect();
    assert_eq!(modes, vec![ParamMode::Read, ParamMode::Edit, ParamMode::Take]);
    assert_eq!(params[2].ty, TypeExpr::named("Token"));
    assert_eq!(*ret_type, TypeExpr::named("Bool"));
    assert_eq!(effs, effects(&["io"]));
    assert!(matches!(body.as_slice(), [Stmt::Return { value: Some(Expr::BoolLit(true, _)), .. }]));

    let Expr::Closure { params, ret_type, effects: effs, .. } = returned("function() returns Int do return 1 end") else {
        panic!("empty-param closure")
    };
    assert!(params.is_empty() && *ret_type == TypeExpr::named("Int") && effs.is_pure());
    let Expr::Closure { ret_type, effects: effs, .. } = returned("function(x: Int) effects none do log(x) end") else {
        panic!("unit closure")
    };
    assert!(*ret_type == TypeExpr::unit() && effs.is_pure());
    let Expr::Closure { ret_type, .. } = returned("function(x: Int) do log(x) end") else { panic!("bare closure") };
    assert_eq!(*ret_type, TypeExpr::unit());
}

#[test]
fn closures_nest_span_lines_and_keep_their_own_newline_rules() {
    let src = "function mk(n: Int) returns Fn(Int) returns Fn(Int) returns Int do\n  return function(x: Int) returns Fn(Int) returns Int do\n    return function(y: Int) returns Int do\n      return n + x + y\n    end\n  end\nend\n";
    let Some(Stmt::Return { value: Some(Expr::Closure { body, .. }), .. }) = body(src).into_iter().next() else {
        panic!("outer closure")
    };
    assert!(matches!(body.as_slice(), [Stmt::Return { value: Some(Expr::Closure { .. }), .. }]), "{body:?}");

    // Inside call parentheses, a body line starting with `-` is its own statement.
    let call = returned("apply(function(x: Int) returns Int do\n    let y = x\n    -1\n    return y\n  end, 2)");
    let Expr::Call { args, .. } = call else { panic!("call") };
    let Expr::Closure { body, .. } = &args[0].expr else { panic!("closure argument") };
    assert_eq!(body.len(), 3, "{body:?}");
    assert!(matches!(&body[0], Stmt::Let { value: Expr::Var(..), .. }), "{:?}", body[0]);
}

#[test]
fn indirect_calls_chain_while_method_calls_stay_method_calls() {
    let chain = returned("f(1)(2)(3)");
    let Expr::CallExpr { callee, args, .. } = &chain else { panic!("outer CallExpr: {chain:?}") };
    assert!(matches!(args[0].expr, Expr::IntLit(3, _)));
    let Expr::CallExpr { callee: inner, args: inner_args, .. } = callee.as_ref() else { panic!("inner CallExpr") };
    assert!(matches!(inner_args[0].expr, Expr::IntLit(2, _)));
    assert!(matches!(inner.as_ref(), Expr::Call { callee, .. } if callee == "f"));

    let lit = returned("(function(x: Int) returns Int do return x + 1 end)(41)");
    assert!(matches!(&lit, Expr::CallExpr { callee, .. } if matches!(callee.as_ref(), Expr::Closure { .. })));
    let direct = returned("function() returns Int do return 1 end()");
    assert!(matches!(&direct, Expr::CallExpr { callee, args, .. } if args.is_empty() && matches!(callee.as_ref(), Expr::Closure { .. })));
    let field = returned("(r.cb)(x)");
    assert!(matches!(&field, Expr::CallExpr { callee, .. } if matches!(callee.as_ref(), Expr::FieldAccess { .. })));
    assert!(matches!(returned("getCb(r)(edit x)"), Expr::CallExpr { ref args, .. } if args[0].mode == ParamMode::Edit));
    assert!(matches!(returned("rec.cb(x)"), Expr::MethodCall { .. }));
    assert!(matches!(returned("rec.make(1)(2)"), Expr::CallExpr { ref callee, .. } if matches!(callee.as_ref(), Expr::MethodCall { .. })));
    assert!(matches!(returned("g(x)"), Expr::Call { .. }));

    let split = body("function t() returns Int do\n  f(1)\n  (2)\n  return 0\nend\n");
    assert_eq!(split.len(), 3, "a `(` on the next line never chains: {split:?}");
}

#[test]
fn malformed_closures_and_fn_types_report_clear_errors() {
    let cases = [
        ("extern function k(f: Fn(Int)) returns Int\n", "`returns Type` after `Fn(...)`"),
        ("extern function k(f: FnOnce(Int) Int) returns Int\n", "`returns Type` after `FnOnce(...)`"),
        ("extern function k(f: Fn(Int returns Int) returns Int\n", "`)` to close the function type"),
        ("extern function k(f: Fn(Int) returns Int effects [disk]) returns Int\n", "unknown effect `disk`"),
        ("function t() returns Int do\n  let f = function(x: Int) returns Int return x end\n  return 0\nend\n", "`do` to start the closure body"),
        ("function t() returns Int do\n  let f = function g(x: Int) do return end\n  return 0\nend\n", "expected `(` after `function`"),
        ("function t() returns Int do\n  let f = function(x) returns Int do return x end\n  return 0\nend\n", "expected `:`"),
        ("function t() returns Int do\n  let f = function(x: Int) returns Int do return x\n", "`end`"),
    ];
    for (src, needle) in cases {
        let message = parse_err(src);
        assert!(message.contains(needle), "expected `{needle}` in `{message}`\n{src}");
    }
}

#[test]
fn deep_closures_fn_types_and_call_chains_fail_cleanly_at_the_depth_limit() {
    let open = "function() returns Int do return ".repeat(200);
    let closures = format!("function t() returns Int do\n  return {open}1{}\nend\n", " end".repeat(200));
    let fn_types = format!("extern function k(f: {}Int{}) returns Int\n", "Fn(".repeat(300), ") returns Int".repeat(300));
    let calls = format!("function t() returns Int do\n  return f{}\nend\n", "(1)".repeat(300));
    let nested_args = format!("function t() returns Int do\n  return {}1{}\nend\n", "f(".repeat(300), ")".repeat(300));
    let method_args = format!("function t() returns Int do\n  return {}1{}\nend\n", "x.m(".repeat(300), ")".repeat(300));
    let indirect_args = format!("function t() returns Int do\n  return {}1{}\nend\n", "f(1)(".repeat(300), ")".repeat(300));
    let closure_args = format!("function t() returns Int do\n  return {}1{}\nend\n", "f(function() returns Int do return ".repeat(300), " end)".repeat(300));
    let parens = format!("function t() returns Int do\n  return (function() returns Int do return {}1{} end)()\nend\n", "(".repeat(300), ")".repeat(300));
    for (label, src) in [
        ("closures", closures),
        ("fn_types", fn_types),
        ("calls", calls),
        ("parens", parens),
        ("nested_args", nested_args),
        ("method_args", method_args),
        ("indirect_args", indirect_args),
        ("closure_args", closure_args),
    ] {
        let message = parse_err(&src);
        assert!(message.contains("nesting depth"), "{label}: got `{message}`");
    }
    let shallow = format!("function t() returns Int do\n  return f{}\nend\n", "(1)".repeat(20));
    assert!(parse_module(&shallow).is_ok(), "a 20-call chain stays well inside the limit");
    let args = format!("function t() returns Int do\n  return {}1{}\nend\n", "f(".repeat(30), ")".repeat(30));
    assert!(parse_module(&args).is_ok(), "30 nested call arguments stay inside the limit");
}
