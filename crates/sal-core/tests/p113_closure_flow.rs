//! Phase 1.1.3 checker follow-ups on hand-built ASTs: a re-bound closure local keeps every
//! `edit` capture it may hold on any path (P0-4), call results borrow through polymorphic
//! built-ins and wrapped function values (P0-2), higher-order effects are charged through
//! `CallExpr` and interface methods (P0-1), function subtyping reaches constructor
//! fields and array literals (P1-3), opaque generic parameters, `Fn`-holding records, field
//! reads and `match` bindings never launder a borrowing closure (re-audit P0), and record
//! `Fn`-field sinks see flow-derived `Secret<T>` taint (re-audit P1).

use sal_core::ast::CallArg;
use sal_core::checker::effects_from;
use sal_core::{
    BinOp, Expr, Field, FnDecl, FnParamType, FnSig, InterfaceDecl, Item, MatchArm, Module, Param, ParamMode,
    Pattern, RecordDecl, Span, Stmt, TypeExpr, Visibility, check_module,
};

const SP: Span = Span::new(1, 1);
const READ: ParamMode = ParamMode::Read;

fn ty(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

fn fn_ty(ret: TypeExpr, effects: &[&str]) -> TypeExpr {
    TypeExpr::Fn { params: Vec::new(), ret: Box::new(ret), effects: Box::new(effects_from(effects)), once: false }
}

fn option(arg: TypeExpr) -> TypeExpr {
    TypeExpr::Generic { name: "Option".to_string(), args: vec![arg] }
}

fn var(name: &str) -> Expr {
    Expr::Var(name.to_string(), SP)
}

fn int(n: i128) -> Expr {
    Expr::IntLit(n, SP)
}

fn arg(mode: ParamMode, name: Option<&str>, expr: Expr) -> CallArg {
    CallArg { mode, name: name.map(str::to_string), expr, span: SP }
}

fn call(callee: &str, args: Vec<Expr>) -> Expr {
    let args = args.into_iter().map(|e| arg(READ, None, e)).collect();
    Expr::Call { callee: callee.to_string(), args, span: SP, type_args: Vec::new() }
}

fn param(mode: ParamMode, name: &str, ty: TypeExpr) -> Param {
    Param { mode, name: name.to_string(), ty, span: SP }
}

fn closure(params: Vec<Param>, ret: TypeExpr, effects: &[&str], body: Vec<Stmt>) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(effects_from(effects)), body, span: SP }
}

fn let_(mutable: bool, name: &str, ty: Option<TypeExpr>, value: Expr) -> Stmt {
    Stmt::Let { mutable, name: name.to_string(), ty, value, span: SP }
}

fn assign(name: &str, value: Expr) -> Stmt {
    Stmt::Assign { target: var(name), value, span: SP }
}

fn ret(value: Option<Expr>) -> Stmt {
    Stmt::Return { value, span: SP }
}

fn run(expr: Expr) -> Stmt {
    Stmt::Expr { expr, span: SP }
}

fn sig(name: &str, params: Vec<Param>, ret: TypeExpr, effects: &[&str]) -> FnSig {
    FnSig {
        name: name.to_string(),
        type_params: Vec::new(),
        params,
        ret,
        effects: effects_from(effects),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    }
}

fn func(sig: FnSig, body: Vec<Stmt>) -> Item {
    Item::Fn(FnDecl { sig, contracts: Vec::new(), body })
}

fn messages(items: Vec<Item>) -> Vec<String> {
    match check_module(&Module { items }) {
        Ok(()) => Vec::new(),
        Err(err) => err.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

fn mentions(msgs: &[String], needle: &str) -> bool {
    msgs.iter().any(|m| m.contains(needle))
}

/// `function() returns T do target = target + 1; return target end` (an `edit` capture).
fn bump(target: &str, ret_ty: &str) -> Expr {
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(var(target)), rhs: Box::new(int(1)), span: SP };
    let tail = if ret_ty == "Int" { ret(Some(var(target))) } else { ret(None) };
    closure(Vec::new(), ty(ret_ty), &[], vec![assign(target, sum), tail])
}

/// `function() returns Unit effects [io] do emit(1) end`.
fn io_cb() -> Expr {
    closure(Vec::new(), TypeExpr::unit(), &["io"], vec![run(call("emit", vec![int(1)]))])
}

fn emit() -> Item {
    func(sig("emit", vec![param(READ, "v", ty("Int"))], TypeExpr::unit(), &["io"]), vec![ret(None)])
}

/// P0-4: `f` may still edit-capture `n` after a conditional or looping re-binding.
#[test]
fn rebinding_a_closure_local_keeps_every_edit_capture_it_may_hold() {
    let cb = fn_ty(TypeExpr::unit(), &[]);
    let ho = func(sig("ho", vec![param(READ, "cb", cb.clone()), param(READ, "v", ty("Int"))], TypeExpr::unit(), &[]), vec![ret(None)]);
    let two = func(sig("two", vec![param(READ, "a", cb.clone()), param(READ, "b", cb.clone())], TypeExpr::unit(), &[]), vec![ret(None)]);
    let case = |body: Vec<Stmt>| {
        let stmts = [vec![let_(true, "n", None, int(0))], body].concat();
        messages(vec![ho.clone(), two.clone(), func(sig("f", vec![param(READ, "c", ty("Bool"))], TypeExpr::unit(), &[]), stmts)])
    };
    let pure = || closure(Vec::new(), TypeExpr::unit(), &[], vec![ret(None)]);
    let bind_f = |value| let_(true, "f", Some(cb.clone()), value);
    let maybe = |value| Stmt::If { cond: var("c"), then_body: vec![assign("f", value)], else_body: Vec::new(), span: SP };
    let ho_f_n = || run(call("ho", vec![var("f"), var("n")]));
    let aliased = "`n` cannot be passed as `read` while exclusively borrowed via `edit`";

    let msgs = case(vec![bind_f(bump("n", "Unit")), maybe(pure()), run(call("two", vec![var("f"), var("f")]))]);
    assert!(mentions(&msgs, "MVS aliasing violation"), "{msgs:?}");
    let msgs = case(vec![bind_f(bump("n", "Unit")), maybe(pure()), ho_f_n()]);
    assert!(mentions(&msgs, aliased), "{msgs:?}");
    let msgs = case(vec![bind_f(pure()), maybe(bump("n", "Unit")), ho_f_n()]);
    assert!(mentions(&msgs, aliased), "{msgs:?}");
    let looped = Stmt::While { cond: var("c"), body: vec![ho_f_n(), assign("f", bump("n", "Unit"))], span: SP };
    let msgs = case(vec![bind_f(pure()), looped]);
    assert!(mentions(&msgs, aliased), "{msgs:?}");
    let arm = MatchArm { pattern: Pattern::Wildcard, body: vec![assign("f", bump("n", "Unit"))], span: SP };
    let matched = Stmt::Match { scrutinee: var("c"), arms: vec![arm], span: SP };
    let msgs = case(vec![bind_f(pure()), Stmt::While { cond: var("c"), body: vec![ho_f_n(), matched], span: SP }]);
    assert!(mentions(&msgs, aliased), "{msgs:?}");
    let msgs = case(vec![bind_f(pure()), maybe(pure()), ho_f_n()]);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// P0-2: a borrowing closure escapes neither through `unwrapOr` nor inside an `Option`.
#[test]
fn call_results_borrow_through_builtins_and_wrapped_function_values() {
    let thunk = fn_ty(ty("Int"), &[]);
    let mut wrap = sig("wrap", vec![param(READ, "x", ty("a"))], option(ty("a")), &[]);
    wrap.type_params = vec!["a".to_string()];
    let check = |name: &str, ret_ty: TypeExpr, body: Vec<Stmt>| {
        let params = vec![param(ParamMode::Edit, "x", ty("Int")), param(READ, "o", option(thunk.clone()))];
        let keep = func(sig("keep", vec![param(READ, "f", thunk.clone())], option(thunk.clone()), &[]), vec![ret(Some(var("None")))]);
        messages(vec![func(wrap.clone(), vec![ret(Some(call("Some", vec![var("x")])))]), keep, func(sig(name, params, ret_ty, &[]), body)])
    };
    let g = || let_(false, "g", Some(thunk.clone()), bump("x", "Int"));
    let unwrap_g = || call("unwrapOr", vec![var("o"), var("g")]);

    let msgs = check("direct", thunk.clone(), vec![g(), ret(Some(unwrap_g()))]);
    assert!(mentions(&msgs, "escaping closure `call result` is returned"), "{msgs:?}");
    let msgs = check("bound", thunk.clone(), vec![g(), let_(false, "k", None, unwrap_g()), ret(Some(var("k")))]);
    assert!(mentions(&msgs, "escaping closure `k` is returned"), "{msgs:?}");
    let wrapped = vec![g(), let_(false, "w", None, call("wrap", vec![var("g")])), ret(Some(var("w")))];
    let msgs = check("wrapped", option(thunk.clone()), wrapped);
    assert!(mentions(&msgs, "escaping closure `w` is returned"), "{msgs:?}");
    let kept = vec![g(), let_(false, "w", None, call("keep", vec![var("g")])), ret(Some(var("w")))];
    let msgs = check("kept", option(thunk.clone()), kept);
    assert!(mentions(&msgs, "escaping closure `w` is returned"), "{msgs:?}");
    let fallback = closure(Vec::new(), ty("Int"), &[], vec![ret(Some(int(0)))]);
    let msgs = check("launder", thunk.clone(), vec![ret(Some(call("unwrapOr", vec![var("o"), fallback])))]);
    assert!(mentions(&msgs, "is a borrowed function parameter"), "{msgs:?}");
    let local = vec![g(), let_(false, "k", None, unwrap_g()), ret(Some(call("k", Vec::new())))];
    let msgs = check("local", ty("Int"), local);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// P0-5: a callee a local shadows stays unqualified; the taint scan resolves its namespace.
#[test]
fn closure_taint_resolves_shadowed_callees_in_their_namespace() {
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ty("Int")] };
    let ns = |mut s: FnSig| {
        s.namespace = vec!["ns".to_string()];
        s
    };
    let extract = Item::ExternFn(ns(sig("extract", vec![param(READ, "v", secret.clone())], ty("Int"), &[])));
    let emit_ns = Item::ExternFn(ns(sig("emit", vec![param(READ, "v", ty("Int"))], TypeExpr::unit(), &["io"])));
    let body = vec![run(call("emit", vec![call("extract", vec![var("s")])]))];
    let leak = Expr::CallExpr { callee: Box::new(closure(Vec::new(), TypeExpr::unit(), &["io"], body)), args: Vec::new(), span: SP };
    let params = vec![param(READ, "s", secret), param(READ, "emit", ty("Int"))];
    let msgs = messages(vec![extract, emit_ns, func(ns(sig("leak", params, TypeExpr::unit(), &["io"])), vec![run(leak)])]);
    assert!(mentions(&msgs, "closure passes secret `s` into sink `emit`"), "{msgs:?}");
}

/// P0-1: `ho(cb)` is charged `cb`'s effects through a closure literal and an interface method.
#[test]
fn higher_order_effects_are_charged_through_call_expr_and_interface_methods() {
    let cb = fn_ty(TypeExpr::unit(), &[]);
    let ho = closure(vec![param(READ, "cb", cb.clone())], TypeExpr::unit(), &[], vec![run(call("cb", Vec::new()))]);
    let via_lit = |effects: &[&str]| {
        let call_lit = Expr::CallExpr { callee: Box::new(ho.clone()), args: vec![arg(READ, None, io_cb())], span: SP };
        messages(vec![emit(), func(sig("viaLit", Vec::new(), TypeExpr::unit(), effects), vec![run(call_lit)])])
    };
    let msgs = via_lit(&[]);
    assert!(mentions(&msgs, "higher-order effect violation"), "{msgs:?}");
    assert!(via_lit(&["io"]).is_empty(), "{:?}", via_lit(&["io"]));

    let runner = Item::Interface(InterfaceDecl {
        name: "Runner".to_string(),
        methods: vec![sig("run", vec![param(READ, "cb", cb)], TypeExpr::unit(), &[])],
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    });
    let method = Expr::MethodCall { receiver: Box::new(var("r")), method: "run".to_string(), args: vec![arg(READ, None, io_cb())], span: SP };
    let caller = func(sig("viaIface", vec![param(READ, "r", ty("Runner"))], TypeExpr::unit(), &[]), vec![run(method)]);
    let msgs = messages(vec![emit(), runner, caller]);
    assert!(mentions(&msgs, "higher-order effect violation"), "{msgs:?}");
}

/// P1-3: a pure closure widens into an `io` function-typed record field and array element.
#[test]
fn fn_subtyping_reaches_constructor_fields_and_array_literals() {
    let io_thunk = fn_ty(ty("Int"), &["io"]);
    let pure = || closure(Vec::new(), ty("Int"), &[], vec![ret(Some(int(0)))]);
    let io = || closure(Vec::new(), ty("Int"), &["io"], vec![run(call("emit", vec![int(1)])), ret(Some(int(1)))]);
    let holder = Item::Record(RecordDecl {
        name: "IoHolder".to_string(),
        is_must: false,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".to_string(), ty: io_thunk.clone(), span: SP }],
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    });
    let ctor = Expr::Call { callee: "IoHolder".to_string(), args: vec![arg(READ, Some("cb"), pure())], span: SP, type_args: Vec::new() };
    let msgs = messages(vec![holder, func(sig("mk", Vec::new(), ty("IoHolder"), &[]), vec![ret(Some(ctor))])]);
    assert!(msgs.is_empty(), "{msgs:?}");

    let array = |elem: TypeExpr| {
        let lit = Expr::ArrayLit { elements: vec![pure(), io()], span: SP, repeat: None };
        let body = vec![let_(false, "fs", Some(TypeExpr::Array { elem: Box::new(elem), size: 2 }), lit), ret(None)];
        messages(vec![emit(), func(sig("arr", Vec::new(), TypeExpr::unit(), &[]), body)])
    };
    assert!(array(io_thunk).is_empty(), "{:?}", array(fn_ty(ty("Int"), &["io"])));
    assert!(!array(fn_ty(ty("Int"), &[])).is_empty());
}

fn generic_sig(name: &str, params: Vec<Param>, ret: TypeExpr, effects: &[&str], type_params: &[&str]) -> FnSig {
    FnSig { type_params: type_params.iter().map(|p| (*p).to_string()).collect(), ..sig(name, params, ret, effects) }
}

fn record(name: &str, type_params: &[&str], fields: Vec<(&str, TypeExpr)>) -> Item {
    Item::Record(RecordDecl {
        name: name.to_string(),
        is_must: false,
        type_params: type_params.iter().map(|p| (*p).to_string()).collect(),
        fields: fields.into_iter().map(|(name, ty)| Field { name: name.to_string(), ty, span: SP }).collect(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    })
}

fn ctor(name: &str, fields: Vec<(&str, Expr)>) -> Expr {
    let args = fields.into_iter().map(|(field, e)| arg(READ, Some(field), e)).collect();
    Expr::Call { callee: name.to_string(), args, span: SP, type_args: Vec::new() }
}

fn field(base: Expr, name: &str) -> Expr {
    Expr::FieldAccess { base: Box::new(base), field: name.to_string(), span: SP }
}

/// `function() returns Int do return 0 end` (captures nothing).
fn pure_thunk() -> Expr {
    closure(Vec::new(), ty("Int"), &[], vec![ret(Some(int(0)))])
}

/// Re-audit P0: a generic callee may store whatever it receives at an opaque type, so a
/// borrowing closure never reaches `x: a` (or `List<a>`), while `f: Fn(a) returns b` still
/// receives one; `.val` reads and `case Some(g)` bindings keep the borrow.
#[test]
fn opaque_generic_parameters_do_not_launder_borrowing_closures() {
    let thunk = fn_ty(ty("Int"), &[]);
    let (a, list) = (|| ty("a"), |t: TypeExpr| TypeExpr::Generic { name: "List".to_string(), args: vec![t] });
    let boxed = TypeExpr::Generic { name: "Box".to_string(), args: vec![a()] };
    let push = run(call("listPush", vec![var("sink"), var("x")]));
    let lib = || {
        vec![
            record("Box", &["a"], vec![("val", a())]),
            record("Holder", &[], vec![("cb", thunk.clone())]),
            func(generic_sig("wrap", vec![param(READ, "x", a())], boxed.clone(), &[], &["a"]), vec![ret(Some(ctor("Box", vec![("val", var("x"))])))]),
            func(generic_sig("wrapOpt", vec![param(READ, "x", a())], option(a()), &[], &["a"]), vec![ret(Some(call("Some", vec![var("x")])))]),
            func(generic_sig("stash", vec![param(READ, "x", a()), param(ParamMode::Edit, "sink", list(a()))], TypeExpr::unit(), &["alloc"], &["a"]), vec![push.clone(), ret(None)]),
        ]
    };
    let check = |ret_ty: TypeExpr, effects: &[&str], leaky: bool, body: Vec<Stmt>| {
        let f = let_(false, "f", Some(thunk.clone()), if leaky { bump("n", "Int") } else { pure_thunk() });
        let caller = func(sig("caller", vec![param(ParamMode::Edit, "n", ty("Int"))], ret_ty, effects), [vec![f], body].concat());
        messages([lib(), vec![caller]].concat())
    };
    let opaque = |callee: &str| format!("escaping closure `f` is passed as opaque `x: a` to generic `{callee}`");

    let boxed_body = || vec![let_(false, "b", None, call("wrap", vec![var("f")])), ret(Some(ctor("Holder", vec![("cb", field(var("b"), "val"))])))];
    let msgs = check(ty("Holder"), &[], true, boxed_body());
    assert!(mentions(&msgs, &opaque("wrap")) && mentions(&msgs, "escaping closure `.val` is stored"), "{msgs:?}");
    assert!(check(ty("Holder"), &[], false, boxed_body()).is_empty());

    let some = MatchArm { pattern: Pattern::Variant { name: "Some".to_string(), bindings: vec!["g".to_string()] }, body: vec![ret(Some(var("g")))], span: SP };
    let none = MatchArm { pattern: Pattern::Variant { name: "None".to_string(), bindings: Vec::new() }, body: vec![ret(Some(pure_thunk()))], span: SP };
    let matched = Stmt::Match { scrutinee: var("o"), arms: vec![some, none], span: SP };
    let opt_body = || vec![let_(false, "o", None, call("wrapOpt", vec![var("f")])), matched.clone()];
    let msgs = check(thunk.clone(), &[], true, opt_body());
    assert!(mentions(&msgs, &opaque("wrapOpt")) && mentions(&msgs, "escaping closure `g` is returned"), "{msgs:?}");
    assert!(check(thunk.clone(), &[], false, opt_body()).is_empty());

    let sink = let_(true, "sink", Some(list(thunk.clone())), call("listNew", Vec::new()));
    let stash_body = || vec![sink.clone(), run(Expr::Call { callee: "stash".to_string(), args: vec![arg(READ, None, var("f")), arg(ParamMode::Edit, None, var("sink"))], span: SP, type_args: Vec::new() }), ret(Some(var("sink")))];
    let msgs = check(list(thunk.clone()), &["alloc"], true, stash_body());
    assert!(mentions(&msgs, &opaque("stash")), "{msgs:?}");
    let msgs = check(list(thunk.clone()), &["alloc"], false, stash_body());
    assert!(msgs.is_empty(), "{msgs:?}");

    let (b, int_ty) = (ty("b"), ty("Int"));
    let cb_ty = TypeExpr::Fn { params: vec![FnParamType { mode: READ, ty: a() }], ret: Box::new(b.clone()), effects: Box::new(effects_from(&[])), once: false };
    let apply = func(generic_sig("applyGen", vec![param(READ, "x", a()), param(READ, "f", cb_ty)], b, &[], &["a", "b"]), vec![ret(Some(call("f", vec![var("x")])))]);
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(var("n")), rhs: Box::new(var("v")), span: SP };
    let add = closure(vec![param(READ, "v", int_ty.clone())], int_ty.clone(), &[], vec![assign("n", sum), ret(Some(var("n")))]);
    let body = vec![let_(false, "r", Some(int_ty.clone()), call("applyGen", vec![int(1), add])), ret(None)];
    let msgs = messages(vec![apply, func(sig("useIt", vec![param(ParamMode::Edit, "n", int_ty)], TypeExpr::unit(), &[]), body)]);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// Re-audit P0: a record with a `Fn` field holds a function, so a borrowed one stays borrowed
/// through a field read (`h.cb`), while its other fields (`h.count`) escape freely.
#[test]
fn fn_holding_records_keep_their_borrow_through_field_reads() {
    let thunk = fn_ty(ty("Int"), &[]);
    let tally = || record("Tally", &[], vec![("cb", thunk.clone()), ("count", ty("Int"))]);
    let read = |name: &str, ret_ty: TypeExpr, f: &str| {
        let caller = func(sig(name, vec![param(READ, "h", ty("Tally"))], ret_ty, &[]), vec![ret(Some(field(var("h"), f)))]);
        messages(vec![tally(), caller])
    };
    let msgs = read("leak", thunk.clone(), "cb");
    assert!(mentions(&msgs, "escaping closure `.cb` is returned"), "{msgs:?}");
    assert!(read("count", ty("Int"), "count").is_empty());

    // Many distinct `Fn`-free field types never add up to a function.
    let names: Vec<(String, String)> = (0..70).map(|i| (format!("f{i}"), format!("R{i}"))).collect();
    let mut items: Vec<Item> = names.iter().map(|(_, n)| record(n, &[], vec![("v", ty("Int"))])).collect();
    items.push(record("Big", &[], names.iter().map(|(f, n)| (f.as_str(), ty(n))).collect()));
    items.push(func(sig("pass", vec![param(READ, "b", ty("Big"))], ty("Big"), &[]), vec![ret(Some(var("b")))]));
    let msgs = messages(items);
    assert!(msgs.is_empty(), "{msgs:?}");
}

/// Re-audit P1: a record `Fn`-field sink sees flow-derived secret taint in both call forms.
#[test]
fn record_fn_field_sinks_catch_flow_derived_secret_taint() {
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ty("Int")] };
    let sink_ty = TypeExpr::Fn { params: vec![FnParamType { mode: READ, ty: ty("Int") }], ret: Box::new(TypeExpr::unit()), effects: Box::new(effects_from(&["io"])), once: false };
    let check = |method_form: bool, payload: Expr| {
        let args = vec![arg(READ, None, payload)];
        let call_cb = if method_form {
            Expr::MethodCall { receiver: Box::new(var("h")), method: "cb".to_string(), args, span: SP }
        } else {
            Expr::CallExpr { callee: Box::new(field(var("h"), "cb")), args, span: SP }
        };
        let lit = closure(Vec::new(), TypeExpr::unit(), &["io"], vec![run(call_cb)]);
        let body = vec![run(Expr::CallExpr { callee: Box::new(lit), args: Vec::new(), span: SP })];
        let params = vec![param(READ, "s", secret.clone()), param(READ, "h", ty("SinkHolder"))];
        let extract = func(sig("extract", vec![param(READ, "v", secret.clone())], ty("Int"), &[]), vec![ret(Some(int(0)))]);
        let holder = record("SinkHolder", &[], vec![("cb", sink_ty.clone())]);
        messages(vec![extract, holder, func(sig("leak", params, TypeExpr::unit(), &["io"]), body)])
    };
    let leaked = || call("extract", vec![var("s")]);
    let msgs = check(true, leaked());
    assert!(mentions(&msgs, "closure passes secret `s` into sink `cb`"), "{msgs:?}");
    let msgs = check(false, leaked());
    assert!(mentions(&msgs, "closure passes secret `s` into sink `closure value`"), "{msgs:?}");
    assert!(check(true, int(1)).is_empty(), "{:?}", check(true, int(1)));
    assert!(check(false, int(1)).is_empty(), "{:?}", check(false, int(1)));
}
