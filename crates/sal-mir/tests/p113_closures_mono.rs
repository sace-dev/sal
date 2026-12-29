//! Phase 1.1.3 closures: `monomorphize_module` eliminates every `Fn` type, closure literal and
//! indirect call before `SAL-MIR`, by direct higher-order specialization (no `choice`) or by
//! whole-program defunctionalization (a payload `choice` plus an `apply` dispatcher), and the
//! output lowers through `lower_module_to_mir` (which runs `verify_mir`).
//!
//! Modules are built as ASTs directly, so the tests do not depend on the closure parser.

mod p113_closures_mono_helpers;

use p113_closures_mono_helpers::{call_args_of, find_fn, lower, names, no_choices};
use sal_core::ast::{
    BinOp, CallArg, EffectSet, Expr, Field, FnDecl, FnParamType, FnSig, Item, Module, Param, ParamMode, RecordDecl,
    Span, Stmt, TypeExpr, Visibility,
};
use sal_mir::{MonoError, lower_module_to_mir, monomorphize_module};

const SP: Span = Span::new(0, 0);

fn ty(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

fn fn_ty(params: &[(ParamMode, TypeExpr)], ret: TypeExpr) -> TypeExpr {
    let params = params.iter().map(|(mode, ty)| FnParamType { mode: *mode, name: None, ty: ty.clone() }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(EffectSet::none()), once: false, contracts: Box::default() }
}

fn param(name: &str, ty: TypeExpr) -> Param {
    Param { mode: ParamMode::Read, name: name.to_string(), ty, default: None, span: SP }
}

fn v(name: &str) -> Expr {
    Expr::Var(name.to_string(), SP)
}

fn int(value: i128) -> Expr {
    Expr::IntLit(value, SP)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), span: SP }
}

fn arg(expr: Expr) -> CallArg {
    CallArg { mode: ParamMode::Read, name: None, expr, span: SP }
}

fn call(callee: &str, args: Vec<Expr>) -> Expr {
    Expr::Call { callee: callee.to_string(), args: args.into_iter().map(arg).collect(), span: SP, type_args: Vec::new() }
}

fn call_expr(callee: Expr, args: Vec<Expr>) -> Expr {
    Expr::CallExpr { callee: Box::new(callee), args: args.into_iter().map(arg).collect(), span: SP }
}

fn closure(params: Vec<Param>, ret: TypeExpr, body: Vec<Stmt>) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(EffectSet::none()), body, span: SP }
}

fn ret(expr: Expr) -> Stmt {
    Stmt::Return { value: Some(expr), span: SP }
}

fn let_(name: &str, mutable: bool, value: Expr) -> Stmt {
    Stmt::Let { mutable, name: name.to_string(), ty: None, value, span: SP }
}

fn expr_stmt(expr: Expr) -> Stmt {
    Stmt::Expr { expr, span: SP }
}

fn func(name: &str, type_params: &[&str], params: Vec<Param>, ret: TypeExpr, body: Vec<Stmt>) -> Item {
    Item::Fn(FnDecl {
        sig: FnSig {
            name: name.to_string(),
            is_unsafe: false,
            is_ghost: false, gpu_stage: None, link_name: None,
            type_params: type_params.iter().map(|t| (*t).to_string()).collect(),
            params,
            ret,
            effects: EffectSet::none(),
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span: SP,
        },
        export_name: None, contracts: Vec::new(),
        body,
        target_overrides: Vec::new(),
    })
}

/// `function twice(x: Int, f: Fn(Int) returns Int) returns Int  return f(f(x))`.
fn twice() -> Item {
    let f = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"));
    func("twice", &[], vec![param("x", ty("Int")), param("f", f)], ty("Int"), vec![ret(call("f", vec![call("f", vec![v("x")])]))])
}

fn double() -> Item {
    func("double", &[], vec![param("n", ty("Int"))], ty("Int"), vec![ret(bin(BinOp::Mul, v("n"), int(2)))])
}

/// Mode A: a `read` capture becomes a leading parameter of the specialization.
#[test]
fn read_capture_specializes_without_a_choice() {
    let lit = closure(vec![param("v", ty("Int"))], ty("Int"), vec![ret(bin(BinOp::Add, v("v"), v("base")))]);
    let entry = func("entry", &[], vec![param("k", ty("Int"))], ty("Int"), vec![
        let_("base", false, bin(BinOp::Mul, v("k"), int(2))),
        ret(call("twice", vec![int(3), lit])),
    ]);
    let (out, mir) = lower(&Module { items: vec![twice(), entry] });
    no_choices(&out, &mir);
    assert!(!names(&out).contains(&"twice"), "the higher-order template must not be emitted: {:?}", names(&out));
    let lifted = find_fn(&out, "__sal_closure_0");
    let modes: Vec<(&str, ParamMode)> = lifted.sig.params.iter().map(|p| (p.name.as_str(), p.mode)).collect();
    assert_eq!(modes, [("base", ParamMode::Read), ("v", ParamMode::Read)]);
    let spec = find_fn(&out, "__sal_ho_0");
    assert_eq!(spec.sig.params.len(), 2, "`f` is replaced by its one capture");
    assert_eq!(call_args_of(&find_fn(&out, "entry").body, "__sal_ho_0").len(), 2);
    assert!(mir.functions.iter().any(|f| f.name == "__sal_closure_0"));
}

/// A specialization calls its bound closures directly, so it has their effects even when its
/// template is pure.
#[test]
fn specializations_carry_their_callbacks_effects() {
    let io = EffectSet { effects: std::iter::once("io".to_string()).collect() };
    let body = vec![ret(bin(BinOp::Add, v("v"), int(1)))];
    let lit = Expr::Closure { params: vec![param("v", ty("Int"))], ret_type: Box::new(ty("Int")), effects: Box::new(io), body, span: SP };
    let entry = func("entry", &[], vec![], ty("Int"), vec![ret(call("twice", vec![int(3), lit]))]);
    let (out, mir) = lower(&Module { items: vec![twice(), entry] });
    assert!(find_fn(&out, "__sal_ho_0").sig.effects.effects.contains("io"));
    assert!(mir.functions.iter().any(|f| f.name == "__sal_ho_0" && !f.pure), "SAL-MIR marks the specialization impure");
}

/// Mode A: an `edit` capture is forwarded by `edit` to the caller's own local.
#[test]
fn edit_capture_updates_the_caller_in_place() {
    let body_ty = fn_ty(&[], TypeExpr::unit());
    let repeat = func("repeat", &[], vec![param("n", ty("Int")), param("body", body_ty)], TypeExpr::unit(), vec![
        Stmt::ForRange { var: "i".into(), start: int(0), end: v("n"), body: vec![expr_stmt(call("body", vec![]))], span: SP },
    ]);
    let bump = Stmt::Assign { target: v("count"), value: bin(BinOp::Add, v("count"), int(1)), span: SP };
    let entry = func("entry", &[], vec![], ty("Int"), vec![
        let_("count", true, int(0)),
        expr_stmt(call("repeat", vec![int(4), closure(vec![], TypeExpr::unit(), vec![bump])])),
        ret(v("count")),
    ]);
    let (out, mir) = lower(&Module { items: vec![repeat, entry] });
    no_choices(&out, &mir);
    let lifted = find_fn(&out, "__sal_closure_0");
    assert_eq!(lifted.sig.params[0].mode, ParamMode::Edit, "`count` is captured by `edit`");
    let args = call_args_of(&find_fn(&out, "entry").body, "__sal_ho_0");
    assert!(matches!(&args[1], CallArg { mode: ParamMode::Edit, expr: Expr::Var(name, _), .. } if name == "count"), "{args:#?}");
    let spec = mir.functions.iter().find(|f| f.name == "__sal_ho_0").unwrap_or_else(|| panic!("no specialization"));
    assert_eq!(spec.params[1].mode, ParamMode::Edit, "the specialization forwards the capture by `edit`");
}

/// Mode A: empty captures, function names and generic higher-order callees.
#[test]
fn empty_captures_functions_and_generic_higher_order_calls_specialize() {
    let item = ty("item");
    let apply = func("apply", &["item"], vec![param("x", item.clone()), param("f", fn_ty(&[(ParamMode::Read, item.clone())], item.clone()))], item, vec![
        ret(call("f", vec![v("x")])),
    ]);
    let triple = closure(vec![param("v", ty("Int"))], ty("Int"), vec![ret(bin(BinOp::Mul, v("v"), int(3)))]);
    let entry = func("entry", &[], vec![], ty("Int"), vec![ret(bin(BinOp::Add, call("apply", vec![int(5), triple]), call("apply", vec![int(2), v("double")])))]);
    let (out, mir) = lower(&Module { items: vec![apply, double(), entry] });
    no_choices(&out, &mir);
    assert_eq!(find_fn(&out, "__sal_closure_0").sig.params.len(), 1, "no environment for an empty capture list");
    assert_eq!(find_fn(&out, "__sal_ho_0").sig.params.len(), 1);
    let by_name = find_fn(&out, "__sal_ho_1");
    assert_eq!(call_args_of(&by_name.body, "double").len(), 1, "a function argument becomes a direct call");
}

/// Mode B: a returned closure is a variant of its family, called through `__sal_apply_<S>`.
#[test]
fn returned_closures_defunctionalize_into_a_choice_and_apply() {
    let adder = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"));
    let lit = closure(vec![param("x", ty("Int"))], ty("Int"), vec![ret(bin(BinOp::Add, v("x"), v("k")))]);
    let make = func("makeAdder", &[], vec![param("k", ty("Int"))], adder, vec![ret(lit)]);
    let entry = func("entry", &[], vec![], ty("Int"), vec![
        let_("add", false, call("makeAdder", vec![int(10)])),
        ret(bin(BinOp::Add, call("add", vec![int(5)]), call_expr(call("makeAdder", vec![int(1)]), vec![int(2)]))),
    ]);
    let (out, mir) = lower(&Module { items: vec![make, entry] });
    let family = "__sal_fn_F0_PrInt_TInt_R";
    let Some(Item::Choice(choice)) = out.items.iter().find(|i| i.name() == family) else { panic!("no `{family}` in {:?}", names(&out)) };
    assert_eq!(choice.variants.len(), 1);
    assert_eq!(choice.variants[0].name, format!("{family}__C0"));
    assert_eq!(choice.variants[0].fields, vec![Field { name: "k".into(), ty: ty("Int"), is_private: false, is_ghost: false, span: SP }]);
    assert_eq!(find_fn(&out, "makeAdder").sig.ret, ty(family));
    let apply = find_fn(&out, "__sal_apply_F0_PrInt_TInt_R");
    assert!(matches!(apply.body.as_slice(), [Stmt::Match { arms, .. }] if arms.len() == 1), "{:#?}", apply.body);
    assert!(mir.choices.contains_key(family), "{:?}", mir.choices.keys().collect::<Vec<_>>());
}

/// Mode B: closures selected by `if`, stored in a record and named functions share a family.
#[test]
fn selected_stored_and_function_values_share_one_family() {
    let cb = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"));
    let handler = Item::Record(RecordDecl {
        name: "Handler".into(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".into(), ty: cb, is_private: false, is_ghost: false, span: SP }],
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    });
    let lit = closure(vec![param("x", ty("Int"))], ty("Int"), vec![ret(bin(BinOp::Add, v("x"), v("k")))]);
    let pick = Expr::If { cond: Box::new(v("flag")), then_body: vec![expr_stmt(lit)], else_body: vec![expr_stmt(v("double"))], span: SP };
    let field = Expr::FieldAccess { base: Box::new(v("h")), field: "cb".into(), span: SP };
    let method = Expr::MethodCall { receiver: Box::new(v("h")), method: "cb".into(), args: vec![arg(int(1))], span: SP };
    let sum = bin(BinOp::Add, bin(BinOp::Add, method, call_expr(field, vec![int(2)])), call("twice", vec![int(3), v("f")]));
    let entry = func("entry", &[], vec![param("flag", ty("Bool")), param("k", ty("Int"))], ty("Int"), vec![
        let_("f", false, pick),
        let_("h", false, Expr::Call { callee: "Handler".into(), args: vec![CallArg { name: Some("cb".into()), ..arg(v("f")) }], span: SP, type_args: Vec::new() }),
        ret(sum),
    ]);
    let (out, mir) = lower(&Module { items: vec![handler, double(), twice(), entry] });
    let family = "__sal_fn_F0_PrInt_TInt_R";
    let Some(Item::Choice(choice)) = out.items.iter().find(|i| i.name() == family) else { panic!("no `{family}` in {:?}", names(&out)) };
    let variants: Vec<&str> = choice.variants.iter().map(|v| v.name.as_str()).collect();
    assert_eq!(variants, [format!("{family}__C0"), format!("{family}__Fdouble")]);
    assert_eq!(find_fn(&out, "twice").sig.params[1].ty, ty(family), "a dynamic `Fn` argument keeps the template");
    assert!(mir.choices.contains_key(family) && mir.functions.iter().any(|f| f.name == "__sal_apply_F0_PrInt_TInt_R"));
}

/// A `let`-bound `edit` closure that is only called is static (see `p113_closures_mono_fixes`);
/// once it escapes as a value, it is rejected.
#[test]
fn edit_captures_cannot_escape_as_values() {
    let bump = Stmt::Assign { target: v("count"), value: bin(BinOp::Add, v("count"), int(1)), span: SP };
    let escape = func("escape", &[], vec![], fn_ty(&[], TypeExpr::unit()), vec![
        let_("count", true, int(0)),
        let_("f", false, closure(vec![], TypeExpr::unit(), vec![bump])),
        expr_stmt(call("f", vec![])),
        ret(v("f")),
    ]);
    let err = monomorphize_module(&Module { items: vec![escape] }).err();
    assert!(matches!(&err, Some(MonoError::Type { message, .. }) if message.contains("by `edit`")), "{err:?}");
}

/// Mode A: a forwarded callback chains specializations, memoized per callee and closure.
#[test]
fn forwarded_closures_chain_specializations_and_memoize() {
    let f = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"));
    let quad = func("quad", &[], vec![param("x", ty("Int")), param("g", f)], ty("Int"), vec![
        ret(call("twice", vec![call("twice", vec![v("x"), v("g")]), v("g")])),
    ]);
    let lit = closure(vec![param("v", ty("Int"))], ty("Int"), vec![ret(bin(BinOp::Add, v("v"), v("base")))]);
    let entry = func("entry", &[], vec![param("base", ty("Int"))], ty("Int"), vec![ret(call("quad", vec![int(1), lit]))]);
    let (out, mir) = lower(&Module { items: vec![twice(), quad, entry] });
    no_choices(&out, &mir);
    let specs: Vec<&str> = names(&out).into_iter().filter(|n| n.starts_with("__sal_ho_")).collect();
    assert_eq!(specs, ["__sal_ho_0", "__sal_ho_1"], "both `twice(.., g)` calls share one specialization");
    let inner = call_args_of(&find_fn(&out, "__sal_ho_0").body, "__sal_ho_1");
    assert!(matches!(&inner[1].expr, Expr::Var(name, _) if name == "__sal_k1_0"), "the capture is forwarded: {inner:#?}");
}

#[test]
fn unused_fn_types_and_self_referential_payloads() {
    let f = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"));
    let holder = Item::Record(RecordDecl {
        name: "Holder".into(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".into(), ty: f.clone(), is_private: false, is_ghost: false, span: SP }],
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    });
    let entry = func("entry", &[], vec![], ty("Int"), vec![ret(int(0))]);
    let (out, _) = lower(&Module { items: vec![holder, entry] });
    assert!(names(&out).contains(&"__sal_fn_F0_PrInt_TInt_R"), "{:?}", names(&out));
    let inner = closure(vec![param("x", ty("Int"))], ty("Int"), vec![ret(call("a", vec![call("b", vec![v("x")])]))]);
    let compose = func("compose", &[], vec![param("a", f.clone()), param("b", f.clone())], f.clone(), vec![ret(inner)]);
    // Dynamic arguments: static ones would specialize `compose` and flatten `a` / `b` away.
    let id = closure(vec![param("x", ty("Int"))], ty("Int"), vec![ret(v("x"))]);
    let ident = func("ident", &[], vec![], f, vec![ret(id)]);
    let entry = func("entry", &[], vec![], ty("Int"), vec![ret(call_expr(call("compose", vec![call("ident", vec![]), call("ident", vec![])]), vec![int(1)]))]);
    let err = monomorphize_module(&Module { items: vec![compose, ident, entry] }).err();
    assert!(matches!(&err, Some(MonoError::Type { message, .. }) if message.contains("of its own type")), "{err:?}");
}

#[test]
fn aliased_edit_captures_and_indirect_recursion_fail_cleanly() {
    let unit_fn = fn_ty(&[], TypeExpr::unit());
    let both = func("both", &[], vec![param("a", unit_fn.clone()), param("b", unit_fn)], TypeExpr::unit(), vec![
        expr_stmt(call("a", vec![])),
        expr_stmt(call("b", vec![])),
    ]);
    let bump = || closure(vec![], TypeExpr::unit(), vec![Stmt::Assign { target: v("count"), value: bin(BinOp::Add, v("count"), int(1)), span: SP }]);
    let entry = func("entry", &[], vec![], ty("Int"), vec![
        let_("count", true, int(0)),
        expr_stmt(call("both", vec![bump(), bump()])),
        ret(v("count")),
    ]);
    let err = monomorphize_module(&Module { items: vec![both, entry] }).err();
    assert!(matches!(&err, Some(MonoError::Type { message, .. }) if message.contains("captured by `edit`")), "{err:?}");
    // A payload that reaches its own `Fn` type through a record is rejected by the SAL-MIR layout.
    let f = fn_ty(&[(ParamMode::Read, ty("Int"))], ty("Int"));
    let holder = Item::Record(RecordDecl {
        name: "Holder".into(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".into(), ty: f.clone(), is_private: false, is_ghost: false, span: SP }],
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    });
    let through = Expr::MethodCall { receiver: Box::new(v("h")), method: "cb".into(), args: vec![arg(v("x"))], span: SP };
    let wrap = func("wrap", &[], vec![param("h", ty("Holder"))], f, vec![ret(closure(vec![param("x", ty("Int"))], ty("Int"), vec![ret(through)]))]);
    let held = Expr::Call { callee: "Holder".into(), args: vec![CallArg { name: Some("cb".into()), ..arg(v("double")) }], span: SP, type_args: Vec::new() };
    let entry = func("entry", &[], vec![], ty("Int"), vec![ret(call_expr(call("wrap", vec![held]), vec![int(1)]))]);
    let module = Module { items: vec![holder, double(), wrap, entry] };
    assert!(monomorphize_module(&module).is_ok());
    assert!(lower_module_to_mir(&module, None).is_err(), "a cyclic closure payload must not lower");
}
