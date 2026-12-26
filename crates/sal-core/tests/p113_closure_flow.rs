//! Phase 1.1.3 checker follow-ups on hand-built ASTs: a re-bound closure local keeps every
//! `edit` capture it may hold on any path (P0-4), call results borrow through polymorphic
//! built-ins and wrapped function values (P0-2), higher-order effects are charged through
//! `CallExpr` and interface methods (P0-1), function subtyping reaches constructor
//! fields and array literals (P1-3), opaque generic parameters, `Fn`-holding records, field
//! reads and `match` bindings never launder a borrowing closure (re-audit P0), and record
//! `Fn`-field sinks see flow-derived `Secret<T>` taint (re-audit P1).

mod common;

use common::ast;
use sal_core::ast::CallArg;
use sal_core::checker::effects_from;
use sal_core::{
    BinOp, Expr, Field, FnParamType, FnSig, InterfaceDecl, Item, MatchArm, Param, ParamMode,
    Pattern, RecordDecl, Stmt, TypeExpr, Visibility,
};

fn fn_ty(ret_ty: TypeExpr, effects: &[&str]) -> TypeExpr {
    TypeExpr::Fn { params: Vec::new(), ret: Box::new(ret_ty), effects: Box::new(effects_from(effects)), once: false }
}

fn option(arg: TypeExpr) -> TypeExpr {
    TypeExpr::Generic { name: "Option".to_string(), args: vec![arg] }
}

fn arg(mode: ParamMode, name: Option<&str>, expr: Expr) -> CallArg {
    CallArg { mode, name: name.map(ToString::to_string), expr, span: ast::SP }
}

fn call(callee: &str, args: Vec<Expr>) -> Expr {
    let args = args.into_iter().map(|expr| arg(ast::READ, None, expr)).collect();
    Expr::Call { callee: callee.to_string(), args, span: ast::SP, type_args: Vec::new() }
}

fn assign(name: &str, value: Expr) -> Stmt {
    Stmt::Assign { target: ast::var(name), value, span: ast::SP }
}

fn bump(target: &str, ret_ty: &str) -> Expr {
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(ast::var(target)), rhs: Box::new(ast::int(1)), span: ast::SP };
    let tail = if ret_ty == "Int" { ast::ret(Some(ast::var(target))) } else { ast::ret(None) };
    ast::closure(Vec::new(), ast::ty(ret_ty), &[], vec![assign(target, sum), tail])
}

/// `function() returns Unit effects [io] do emit(1) end`.
fn io_cb() -> Expr {
    ast::closure(Vec::new(), TypeExpr::unit(), &["io"], vec![ast::run(call("emit", vec![ast::int(1)]))])
}

fn emit() -> Item {
    ast::func(ast::sig("emit", vec![ast::param(ast::READ, "v", ast::ty("Int"))], TypeExpr::unit(), &["io"]), vec![ast::ret(None)])
}

/// P0-4: `f` may still edit-capture `n` after a conditional or looping re-binding.
#[test]
fn rebinding_a_closure_local_keeps_every_edit_capture_it_may_hold() {
    let cb = fn_ty(TypeExpr::unit(), &[]);
    let ho = ast::func(ast::sig("ho", vec![ast::param(ast::READ, "cb", cb.clone()), ast::param(ast::READ, "v", ast::ty("Int"))], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let two = ast::func(ast::sig("two", vec![ast::param(ast::READ, "a", cb.clone()), ast::param(ast::READ, "b", cb.clone())], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let case = |body: Vec<Stmt>| {
        let stmts = [vec![ast::let_(true, "n", None, ast::int(0))], body].concat();
        ast::messages(vec![ho.clone(), two.clone(), ast::func(ast::sig("f", vec![ast::param(ast::READ, "c", ast::ty("Bool"))], TypeExpr::unit(), &[]), stmts)])
    };
    let pure = || ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::ret(None)]);
    let bind_f = |value| ast::let_(true, "f", Some(cb.clone()), value);
    let maybe = |value| Stmt::If { cond: ast::var("c"), then_body: vec![assign("f", value)], else_body: Vec::new(), span: ast::SP };
    let ho_f_n = || ast::run(call("ho", vec![ast::var("f"), ast::var("n")]));
    let aliased = "`n` cannot be passed as `read` while exclusively borrowed via `edit`";

    let msgs = case(vec![bind_f(bump("n", "Unit")), maybe(pure()), ast::run(call("two", vec![ast::var("f"), ast::var("f")]))]);
    assert!(common::mentions(&msgs, "MVS aliasing violation"), "{msgs:?}");
    let msgs = case(vec![bind_f(bump("n", "Unit")), maybe(pure()), ho_f_n()]);
    assert!(common::mentions(&msgs, aliased), "{msgs:?}");
    let msgs = case(vec![bind_f(pure()), maybe(bump("n", "Unit")), ho_f_n()]);
    assert!(common::mentions(&msgs, aliased), "{msgs:?}");
    let looped = Stmt::While { cond: ast::var("c"), body: vec![ho_f_n(), assign("f", bump("n", "Unit"))], span: ast::SP };
    let msgs = case(vec![bind_f(pure()), looped]);
    assert!(common::mentions(&msgs, aliased), "{msgs:?}");
    let arm = MatchArm { pattern: Pattern::Wildcard, body: vec![assign("f", bump("n", "Unit"))], span: ast::SP };
    let matched = Stmt::Match { scrutinee: ast::var("c"), arms: vec![arm], span: ast::SP };
    let msgs = case(vec![bind_f(pure()), Stmt::While { cond: ast::var("c"), body: vec![ho_f_n(), matched], span: ast::SP }]);
    assert!(common::mentions(&msgs, aliased), "{msgs:?}");
    let msgs = case(vec![bind_f(pure()), maybe(pure()), ho_f_n()]);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// P0-2: a borrowing closure escapes neither through `unwrapOr` nor inside an `Option`.
#[test]
fn call_results_borrow_through_builtins_and_wrapped_function_values() {
    let thunk = fn_ty(ast::ty("Int"), &[]);
    let mut wrap = ast::sig("wrap", vec![ast::param(ast::READ, "x", ast::ty("a"))], option(ast::ty("a")), &[]);
    wrap.type_params = vec!["a".to_string()];
    let check = |name: &str, ret_ty: TypeExpr, body: Vec<Stmt>| {
        let params = vec![ast::param(ParamMode::Edit, "x", ast::ty("Int")), ast::param(ast::READ, "o", option(thunk.clone()))];
        let keep = ast::func(ast::sig("keep", vec![ast::param(ast::READ, "f", thunk.clone())], option(thunk.clone()), &[]), vec![ast::ret(Some(ast::var("None")))]);
        ast::messages(vec![ast::func(wrap.clone(), vec![ast::ret(Some(call("Some", vec![ast::var("x")])))]), keep, ast::func(ast::sig(name, params, ret_ty, &[]), body)])
    };
    let g = || ast::let_(false, "g", Some(thunk.clone()), bump("x", "Int"));
    let unwrap_g = || call("unwrapOr", vec![ast::var("o"), ast::var("g")]);

    let msgs = check("direct", thunk.clone(), vec![g(), ast::ret(Some(unwrap_g()))]);
    assert!(common::mentions(&msgs, "escaping closure `call result` is returned"), "{msgs:?}");
    let msgs = check("bound", thunk.clone(), vec![g(), ast::let_(false, "k", None, unwrap_g()), ast::ret(Some(ast::var("k")))]);
    assert!(common::mentions(&msgs, "escaping closure `k` is returned"), "{msgs:?}");
    let wrapped = vec![g(), ast::let_(false, "w", None, call("wrap", vec![ast::var("g")])), ast::ret(Some(ast::var("w")))];
    let msgs = check("wrapped", option(thunk.clone()), wrapped);
    assert!(common::mentions(&msgs, "escaping closure `w` is returned"), "{msgs:?}");
    let kept = vec![g(), ast::let_(false, "w", None, call("keep", vec![ast::var("g")])), ast::ret(Some(ast::var("w")))];
    let msgs = check("kept", option(thunk.clone()), kept);
    assert!(common::mentions(&msgs, "escaping closure `w` is returned"), "{msgs:?}");
    let fallback = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(ast::int(0)))]);
    let msgs = check("launder", thunk.clone(), vec![ast::ret(Some(call("unwrapOr", vec![ast::var("o"), fallback])))]);
    assert!(common::mentions(&msgs, "is a borrowed function parameter"), "{msgs:?}");
    let local = vec![g(), ast::let_(false, "k", None, unwrap_g()), ast::ret(Some(call("k", Vec::new())))];
    let msgs = check("local", ast::ty("Int"), local);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// P0-5: a callee a local shadows stays unqualified; the taint scan resolves its namespace.
#[test]
fn closure_taint_resolves_shadowed_callees_in_their_namespace() {
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ast::ty("Int")] };
    let ns = |mut s: FnSig| {
        s.namespace = vec!["ns".to_string()];
        s
    };
    let extract = Item::ExternFn(ns(ast::sig("extract", vec![ast::param(ast::READ, "v", secret.clone())], ast::ty("Int"), &[])));
    let emit_ns = Item::ExternFn(ns(ast::sig("emit", vec![ast::param(ast::READ, "v", ast::ty("Int"))], TypeExpr::unit(), &["io"])));
    let body = vec![ast::run(call("emit", vec![call("extract", vec![ast::var("s")])]))];
    let leak = Expr::CallExpr { callee: Box::new(ast::closure(Vec::new(), TypeExpr::unit(), &["io"], body)), args: Vec::new(), span: ast::SP };
    let params = vec![ast::param(ast::READ, "s", secret), ast::param(ast::READ, "emit", ast::ty("Int"))];
    let msgs = ast::messages(vec![extract, emit_ns, ast::func(ns(ast::sig("leak", params, TypeExpr::unit(), &["io"])), vec![ast::run(leak)])]);
    assert!(common::mentions(&msgs, "closure passes secret `s` into sink `emit`"), "{msgs:?}");
}

/// P0-1: `ho(cb)` is charged `cb`'s effects through a closure literal and an interface method.
#[test]
fn higher_order_effects_are_charged_through_call_expr_and_interface_methods() {
    let cb = fn_ty(TypeExpr::unit(), &[]);
    let ho = ast::closure(vec![ast::param(ast::READ, "cb", cb.clone())], TypeExpr::unit(), &[], vec![ast::run(call("cb", Vec::new()))]);
    let via_lit = |effects: &[&str]| {
        let call_lit = Expr::CallExpr { callee: Box::new(ho.clone()), args: vec![arg(ast::READ, None, io_cb())], span: ast::SP };
        ast::messages(vec![emit(), ast::func(ast::sig("viaLit", Vec::new(), TypeExpr::unit(), effects), vec![ast::run(call_lit)])])
    };
    let msgs = via_lit(&[]);
    assert!(common::mentions(&msgs, "higher-order effect violation"), "{msgs:?}");
    assert!(via_lit(&["io"]).is_empty(), "{:?}", via_lit(&["io"]));

    let runner = Item::Interface(InterfaceDecl {
        name: "Runner".to_string(),
        methods: vec![ast::sig("run", vec![ast::param(ast::READ, "cb", cb)], TypeExpr::unit(), &[])],
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: ast::SP,
    });
    let method = Expr::MethodCall { receiver: Box::new(ast::var("r")), method: "run".to_string(), args: vec![arg(ast::READ, None, io_cb())], span: ast::SP };
    let caller = ast::func(ast::sig("viaIface", vec![ast::param(ast::READ, "r", ast::ty("Runner"))], TypeExpr::unit(), &[]), vec![ast::run(method)]);
    let msgs = ast::messages(vec![emit(), runner, caller]);
    assert!(common::mentions(&msgs, "higher-order effect violation"), "{msgs:?}");
}

/// P1-3: a pure closure widens into an `io` function-typed record field and array element.
#[test]
fn fn_subtyping_reaches_constructor_fields_and_array_literals() {
    let io_thunk = fn_ty(ast::ty("Int"), &["io"]);
    let pure = || ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(ast::int(0)))]);
    let io = || ast::closure(Vec::new(), ast::ty("Int"), &["io"], vec![ast::run(call("emit", vec![ast::int(1)])), ast::ret(Some(ast::int(1)))]);
    let holder = Item::Record(RecordDecl {
        name: "IoHolder".to_string(),
        is_must: false, is_compact: false, is_c_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".to_string(), ty: io_thunk.clone(), is_private: false, is_ghost: false, span: ast::SP }],
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: ast::SP,
    });
    let ctor = Expr::Call { callee: "IoHolder".to_string(), args: vec![arg(ast::READ, Some("cb"), pure())], span: ast::SP, type_args: Vec::new() };
    let msgs = ast::messages(vec![holder, ast::func(ast::sig("mk", Vec::new(), ast::ty("IoHolder"), &[]), vec![ast::ret(Some(ctor))])]);
    assert!(msgs.is_empty(), "{msgs:?}");

    let array = |elem: TypeExpr| {
        let lit = Expr::ArrayLit { elements: vec![pure(), io()], span: ast::SP, repeat: None };
        let body = vec![ast::let_(false, "fs", Some(TypeExpr::Array { elem: Box::new(elem), size: 2 }), lit), ast::ret(None)];
        ast::messages(vec![emit(), ast::func(ast::sig("arr", Vec::new(), TypeExpr::unit(), &[]), body)])
    };
    assert!(array(io_thunk).is_empty(), "{:?}", array(fn_ty(ast::ty("Int"), &["io"])));
    assert!(!array(fn_ty(ast::ty("Int"), &[])).is_empty());
}

fn generic_sig(name: &str, params: Vec<Param>, ret_ty: TypeExpr, effects: &[&str], type_params: &[&str]) -> FnSig {
    FnSig { type_params: type_params.iter().map(|p| (*p).to_string()).collect(), ..ast::sig(name, params, ret_ty, effects) }
}

fn record(name: &str, type_params: &[&str], fields: Vec<(&str, TypeExpr)>) -> Item {
    Item::Record(RecordDecl {
        name: name.to_string(),
        is_must: false, is_compact: false, is_c_layout: false, align: None,
        type_params: type_params.iter().map(|p| (*p).to_string()).collect(),
        fields: fields.into_iter().map(|(name, ty)| Field { name: name.to_string(), ty, is_private: false, is_ghost: false, span: ast::SP }).collect(),
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: ast::SP,
    })
}

fn ctor(name: &str, fields: Vec<(&str, Expr)>) -> Expr {
    let args = fields.into_iter().map(|(field, e)| arg(ast::READ, Some(field), e)).collect();
    Expr::Call { callee: name.to_string(), args, span: ast::SP, type_args: Vec::new() }
}

fn field(base: Expr, name: &str) -> Expr {
    Expr::FieldAccess { base: Box::new(base), field: name.to_string(), span: ast::SP }
}

/// `function() returns Int do return 0 end` (captures nothing).
fn pure_thunk() -> Expr {
    ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(ast::int(0)))])
}

/// Re-audit P0: a generic callee may store whatever it receives at an opaque type, so a
/// borrowing closure never reaches `x: a` (or `List<a>`), while `f: Fn(a) returns b` still
/// receives one; `.val` reads and `case Some(g)` bindings keep the borrow.
#[test]
fn opaque_generic_parameters_do_not_launder_borrowing_closures() {
    let thunk = fn_ty(ast::ty("Int"), &[]);
    let (a, list) = (|| ast::ty("a"), |t: TypeExpr| TypeExpr::Generic { name: "List".to_string(), args: vec![t] });
    let boxed = TypeExpr::Generic { name: "Box".to_string(), args: vec![a()] };
    let push = ast::run(call("listPush", vec![ast::var("sink"), ast::var("x")]));
    let lib = || {
        vec![
            record("Box", &["a"], vec![("val", a())]),
            record("Holder", &[], vec![("cb", thunk.clone())]),
            ast::func(generic_sig("wrap", vec![ast::param(ast::READ, "x", a())], boxed.clone(), &[], &["a"]), vec![ast::ret(Some(ctor("Box", vec![("val", ast::var("x"))])))]),
            ast::func(generic_sig("wrapOpt", vec![ast::param(ast::READ, "x", a())], option(a()), &[], &["a"]), vec![ast::ret(Some(call("Some", vec![ast::var("x")])))]),
            ast::func(generic_sig("stash", vec![ast::param(ast::READ, "x", a()), ast::param(ParamMode::Edit, "sink", list(a()))], TypeExpr::unit(), &["alloc"], &["a"]), vec![push.clone(), ast::ret(None)]),
        ]
    };
    let check = |ret_ty: TypeExpr, effects: &[&str], leaky: bool, body: Vec<Stmt>| {
        let f = ast::let_(false, "f", Some(thunk.clone()), if leaky { bump("n", "Int") } else { pure_thunk() });
        let caller = ast::func(ast::sig("caller", vec![ast::param(ParamMode::Edit, "n", ast::ty("Int"))], ret_ty, effects), [vec![f], body].concat());
        ast::messages([lib(), vec![caller]].concat())
    };
    let opaque = |callee: &str| format!("escaping closure `f` is passed as opaque `x: a` to generic `{callee}`");

    let boxed_body = || vec![ast::let_(false, "b", None, call("wrap", vec![ast::var("f")])), ast::ret(Some(ctor("Holder", vec![("cb", field(ast::var("b"), "val"))])))];
    let msgs = check(ast::ty("Holder"), &[], true, boxed_body());
    assert!(common::mentions(&msgs, &opaque("wrap")) && common::mentions(&msgs, "escaping closure `.val` is stored"), "{msgs:?}");
    assert!(check(ast::ty("Holder"), &[], false, boxed_body()).is_empty());

    let some = MatchArm { pattern: Pattern::Variant { name: "Some".to_string(), bindings: vec!["g".to_string()] }, body: vec![ast::ret(Some(ast::var("g")))], span: ast::SP };
    let none = MatchArm { pattern: Pattern::Variant { name: "None".to_string(), bindings: Vec::new() }, body: vec![ast::ret(Some(pure_thunk()))], span: ast::SP };
    let matched = Stmt::Match { scrutinee: ast::var("o"), arms: vec![some, none], span: ast::SP };
    let opt_body = || vec![ast::let_(false, "o", None, call("wrapOpt", vec![ast::var("f")])), matched.clone()];
    let msgs = check(thunk.clone(), &[], true, opt_body());
    assert!(common::mentions(&msgs, &opaque("wrapOpt")) && common::mentions(&msgs, "escaping closure `g` is returned"), "{msgs:?}");
    assert!(check(thunk.clone(), &[], false, opt_body()).is_empty());

    let sink = ast::let_(true, "sink", Some(list(thunk.clone())), call("listNew", Vec::new()));
    let stash_body = || vec![sink.clone(), ast::run(Expr::Call { callee: "stash".to_string(), args: vec![arg(ast::READ, None, ast::var("f")), arg(ParamMode::Edit, None, ast::var("sink"))], span: ast::SP, type_args: Vec::new() }), ast::ret(Some(ast::var("sink")))];
    let msgs = check(list(thunk.clone()), &["alloc"], true, stash_body());
    assert!(common::mentions(&msgs, &opaque("stash")), "{msgs:?}");
    let msgs = check(list(thunk.clone()), &["alloc"], false, stash_body());
    assert!(msgs.is_empty(), "{msgs:?}");

    let (b, int_ty) = (ast::ty("b"), ast::ty("Int"));
    let cb_ty = TypeExpr::Fn { params: vec![FnParamType { mode: ast::READ, ty: a() }], ret: Box::new(b.clone()), effects: Box::new(effects_from(&[])), once: false };
    let apply = ast::func(generic_sig("applyGen", vec![ast::param(ast::READ, "x", a()), ast::param(ast::READ, "f", cb_ty)], b, &[], &["a", "b"]), vec![ast::ret(Some(call("f", vec![ast::var("x")])))]);
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(ast::var("n")), rhs: Box::new(ast::var("v")), span: ast::SP };
    let add = ast::closure(vec![ast::param(ast::READ, "v", int_ty.clone())], int_ty.clone(), &[], vec![assign("n", sum), ast::ret(Some(ast::var("n")))]);
    let body = vec![ast::let_(false, "r", Some(int_ty.clone()), call("applyGen", vec![ast::int(1), add])), ast::ret(None)];
    let msgs = ast::messages(vec![apply, ast::func(ast::sig("useIt", vec![ast::param(ParamMode::Edit, "n", int_ty)], TypeExpr::unit(), &[]), body)]);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// Re-audit P0: a record with a `Fn` field holds a function, so a borrowed one stays borrowed
/// through a field read (`h.cb`), while its other fields (`h.count`) escape freely.
#[test]
fn fn_holding_records_keep_their_borrow_through_field_reads() {
    let thunk = fn_ty(ast::ty("Int"), &[]);
    let tally = || record("Tally", &[], vec![("cb", thunk.clone()), ("count", ast::ty("Int"))]);
    let read = |name: &str, ret_ty: TypeExpr, f: &str| {
        let caller = ast::func(ast::sig(name, vec![ast::param(ast::READ, "h", ast::ty("Tally"))], ret_ty, &[]), vec![ast::ret(Some(field(ast::var("h"), f)))]);
        ast::messages(vec![tally(), caller])
    };
    let msgs = read("leak", thunk.clone(), "cb");
    assert!(common::mentions(&msgs, "escaping closure `.cb` is returned"), "{msgs:?}");
    assert!(read("count", ast::ty("Int"), "count").is_empty());

    // Many distinct `Fn`-free field types never add up to a function.
    let names: Vec<(String, String)> = (0..70).map(|i| (format!("f{i}"), format!("R{i}"))).collect();
    let mut items: Vec<Item> = names.iter().map(|(_, n)| record(n, &[], vec![("v", ast::ty("Int"))])).collect();
    items.push(record("Big", &[], names.iter().map(|(f, n)| (f.as_str(), ast::ty(n))).collect()));
    items.push(ast::func(ast::sig("pass", vec![ast::param(ast::READ, "b", ast::ty("Big"))], ast::ty("Big"), &[]), vec![ast::ret(Some(ast::var("b")))]));
    let msgs = ast::messages(items);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// Re-audit P1: a record `Fn`-field sink sees flow-derived secret taint in both call forms.
#[test]
fn record_fn_field_sinks_catch_flow_derived_secret_taint() {
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ast::ty("Int")] };
    let sink_ty = TypeExpr::Fn { params: vec![FnParamType { mode: ast::READ, ty: ast::ty("Int") }], ret: Box::new(TypeExpr::unit()), effects: Box::new(effects_from(&["io"])), once: false };
    let check = |method_form: bool, payload: Expr| {
        let args = vec![arg(ast::READ, None, payload)];
        let call_cb = if method_form {
            Expr::MethodCall { receiver: Box::new(ast::var("h")), method: "cb".to_string(), args, span: ast::SP }
        } else {
            Expr::CallExpr { callee: Box::new(field(ast::var("h"), "cb")), args, span: ast::SP }
        };
        let lit = ast::closure(Vec::new(), TypeExpr::unit(), &["io"], vec![ast::run(call_cb)]);
        let body = vec![ast::run(Expr::CallExpr { callee: Box::new(lit), args: Vec::new(), span: ast::SP })];
        let params = vec![ast::param(ast::READ, "s", secret.clone()), ast::param(ast::READ, "h", ast::ty("SinkHolder"))];
        let extract = ast::func(ast::sig("extract", vec![ast::param(ast::READ, "v", secret.clone())], ast::ty("Int"), &[]), vec![ast::ret(Some(ast::int(0)))]);
        let holder = record("SinkHolder", &[], vec![("cb", sink_ty.clone())]);
        ast::messages(vec![extract, holder, ast::func(ast::sig("leak", params, TypeExpr::unit(), &["io"]), body)])
    };
    let leaked = || call("extract", vec![ast::var("s")]);
    let msgs = check(true, leaked());
    assert!(common::mentions(&msgs, "closure passes secret `s` into sink `cb`"), "{msgs:?}");
    let msgs = check(false, leaked());
    assert!(common::mentions(&msgs, "closure passes secret `s` into sink `closure value`"), "{msgs:?}");
    assert!(check(true, ast::int(1)).is_empty(), "{:?}", check(true, ast::int(1)));
    assert!(check(false, ast::int(1)).is_empty(), "{:?}", check(false, ast::int(1)));
}
