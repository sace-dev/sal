//! Phase 1.1.3: function-type well-formedness, `Fn` / `FnOnce` linearity, canonicalization,
//! closure escape rules, higher-order effect (`SuspendPoly`) polymorphism and `Secret<T>`
//! capture taint, all on hand-built ASTs (no parser dependency).

mod common;

use common::ast;
use sal_core::ast::CallArg;
use sal_core::checker::{SymbolTable, effects_from};
use sal_core::{
    BinOp, Expr, Field, FnParamType, Item, Param, ParamMode, RecordDecl, Stmt, TypeExpr, Visibility,
};

fn generic(name: &str, arg: TypeExpr) -> TypeExpr {
    TypeExpr::Generic { name: name.to_string(), args: vec![arg] }
}

fn fn_ty(params: Vec<(ParamMode, TypeExpr)>, ret: TypeExpr, effects: &[&str], once: bool) -> TypeExpr {
    let params = params.into_iter().map(|(mode, param_ty)| FnParamType { mode, name: None, ty: param_ty }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(effects_from(effects)), once, contracts: Box::default() }
}

fn call(callee: &str, args: Vec<(&str, Expr)>) -> Expr {
    let args = args
        .into_iter()
        .map(|(name, expr)| CallArg { mode: ParamMode::Read, name: Some(name.to_string()), expr, span: ast::SP })
        .collect();
    Expr::Call { callee: callee.to_string(), args, span: ast::SP, type_args: Vec::new() }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Return { value: Some(value), span: ast::SP }
}

fn let_fn(name: &str, ty: TypeExpr, value: Expr) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty: Some(ty), value, span: ast::SP }
}

/// `x = x + 1; return x`: an `edit` capture of `x`.
fn bump_body() -> Vec<Stmt> {
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(ast::var("x")), rhs: Box::new(Expr::IntLit(1, ast::SP)), span: ast::SP };
    vec![Stmt::Assign { target: ast::var("x"), value: sum, span: ast::SP }, ret(ast::var("x"))]
}

fn thunk() -> TypeExpr {
    fn_ty(Vec::new(), ast::ty("Int"), &[], false)
}

/// `record Holder { cb: Fn() returns Int }`.
fn holder() -> Item {
    Item::Record(RecordDecl {
        name: "Holder".to_string(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".to_string(), ty: thunk(), is_private: false, is_ghost: false, span: ast::SP }],
        invariants: Vec::new(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: ast::SP,
    })
}

fn edit_x() -> Vec<Param> {
    vec![ast::param(ParamMode::Edit, "x", ast::ty("Int"))]
}

fn tail(expr: Expr) -> Vec<Stmt> {
    vec![Stmt::Expr { expr, span: ast::SP }]
}

#[test]
fn function_types_are_well_formed_or_cleanly_rejected() {
    let table = SymbolTable::default();
    let ok = fn_ty(vec![(ParamMode::Read, ast::ty("Int")), (ParamMode::Edit, ast::ty("Bool"))], ast::ty("String"), &["io"], false);
    assert!(table.is_valid_type(&ok));
    assert_eq!(table.type_wf_violation(&ok), None);
    assert_eq!(table.type_wf_violation(&fn_ty(Vec::new(), ast::ty("Unit"), &[], true)), None);
    let view_param = fn_ty(vec![(ParamMode::Read, generic("Slice", ast::ty("Int")))], ast::ty("Int"), &[], false);
    assert_eq!(table.type_wf_violation(&view_param), None);
    assert!(table.type_may_escape(&view_param), "a `read` view parameter does not make a callback a view");

    let bad_effect = fn_ty(Vec::new(), ast::ty("Unit"), &["bogus"], false);
    assert!(!table.is_valid_type(&bad_effect));
    let why = table.type_wf_violation(&bad_effect).unwrap_or_default();
    assert!(why.contains("unknown effect `bogus`"), "{why}");
    let unknown = fn_ty(vec![(ParamMode::Read, ast::ty("Nope"))], ast::ty("Int"), &[], false);
    assert!(table.type_wf_violation(&unknown).is_some_and(|w| w.contains("unknown parameter type")));
    let returns_view = fn_ty(Vec::new(), generic("Slice", ast::ty("Int")), &[], false);
    assert!(table.type_wf_violation(&returns_view).is_some());
    let edit_view = fn_ty(vec![(ParamMode::Edit, generic("Slice", ast::ty("Int")))], ast::ty("Int"), &[], false);
    assert!(table.type_wf_violation(&edit_view).is_some_and(|w| w.contains("`read` parameter")));
    let once_list = generic("List", fn_ty(Vec::new(), ast::ty("Unit"), &[], true));
    assert!(table.type_wf_violation(&once_list).is_some_and(|w| w.contains("linear `must`")));

    // A higher-order signature is accepted end to end (`checker::ffi` keeps callbacks out of externs).
    let ho = ast::sig("ho", vec![ast::param(ParamMode::Read, "cb", fn_ty(vec![(ParamMode::Read, ast::ty("Int"))], ast::ty("Int"), &[], false))], ast::ty("Int"), &[]);
    assert_eq!(ast::messages(vec![ast::func(ho, vec![ret(Expr::IntLit(0, ast::SP))])]), Vec::<String>::new());
}

#[test]
fn only_fn_once_is_linear_and_canon_reaches_inside_fn() {
    let table = SymbolTable::default();
    assert!(!table.is_must_type(&thunk()));
    assert!(table.is_must_type(&fn_ty(Vec::new(), ast::ty("Int"), &[], true)));
    let raw = fn_ty(vec![(ParamMode::Edit, ast::ty("Int64"))], generic("Option", ast::ty("Float64")), &["net", "io"], true);
    let canon = fn_ty(vec![(ParamMode::Edit, ast::ty("Int"))], generic("Option", ast::ty("Float")), &["io", "net"], true);
    assert_eq!(SymbolTable::canon_type(&raw), canon);
}

#[test]
fn escaping_closures_cannot_borrow_edit_or_slice_captures() {
    let returned = ast::messages(vec![ast::func(ast::sig("bump", edit_x(), thunk(), &[]), vec![ret(ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body()))])]);
    assert!(common::mentions(&returned, "escaping closure") && common::mentions(&returned, "by `edit` borrow"), "{returned:?}");

    let via_local = vec![let_fn("f", thunk(), ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body())), ret(ast::var("f"))];
    let local = ast::messages(vec![ast::func(ast::sig("bumpLocal", edit_x(), thunk(), &[]), via_local)]);
    assert!(common::mentions(&local, "escaping closure `f` is returned"), "{local:?}");

    let stored = call("Holder", vec![("cb", ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body()))]);
    let store = ast::messages(vec![holder(), ast::func(ast::sig("store", edit_x(), ast::ty("Holder"), &[]), vec![ret(stored)])]);
    assert!(common::mentions(&store, "is stored in a record, choice or container"), "{store:?}");

    let s = vec![ast::param(ParamMode::Read, "s", generic("Slice", ast::ty("Int")))];
    let read_s = vec![Stmt::Expr { expr: ast::var("s"), span: ast::SP }, ret(Expr::IntLit(0, ast::SP))];
    let view = ast::messages(vec![ast::func(ast::sig("view", s, thunk(), &[]), vec![ret(ast::closure(Vec::new(), ast::ty("Int"), &[], read_s))])]);
    assert!(common::mentions(&view, "captures borrowed view `s"), "{view:?}");
}

#[test]
fn value_captures_escape_and_borrowing_closures_may_stay_local() {
    let y = vec![ast::param(ParamMode::Read, "y", ast::ty("Int"))];
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(ast::var("n")), rhs: Box::new(ast::var("y")), span: ast::SP };
    let adder = ast::closure(y, ast::ty("Int"), &[], vec![ret(sum)]);
    let add_ty = fn_ty(vec![(ParamMode::Read, ast::ty("Int"))], ast::ty("Int"), &[], false);
    let msgs = ast::messages(vec![ast::func(ast::sig("makeAdder", vec![ast::param(ParamMode::Read, "n", ast::ty("Int"))], add_ty, &[]), vec![ret(adder)])]);
    assert!(!common::mentions(&msgs, "escaping closure"), "{msgs:?}");

    let ho = ast::sig("ho", vec![ast::param(ParamMode::Read, "cb", thunk())], ast::ty("Int"), &[]);
    let local = call("ho", vec![("cb", ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body()))]);
    let msgs = ast::messages(vec![Item::ExternFn(ho), ast::func(ast::sig("useLocal", edit_x(), ast::ty("Int"), &[]), vec![ret(local)])]);
    assert!(!common::mentions(&msgs, "escaping closure"), "{msgs:?}");
}

#[test]
fn higher_order_calls_are_charged_the_callback_effects() {
    let both = SymbolTable::inst_ho_effects(&effects_from(&["log"]), &effects_from(&["io"]));
    assert_eq!(both, effects_from(&["io", "log"]));
    assert!(SymbolTable::may_suspend(&both) && !SymbolTable::may_suspend(&effects_from(&["log", "alloc"])));

    let int_cb = fn_ty(vec![(ParamMode::Read, ast::ty("Int"))], ast::ty("Int"), &[], false);
    let ho = || Item::ExternFn(ast::sig("ho", vec![ast::param(ParamMode::Read, "cb", int_cb.clone())], ast::ty("Int"), &[]));
    let x = || vec![ast::param(ParamMode::Read, "x", ast::ty("Int"))];
    let body = || vec![ret(call("ho", vec![("cb", ast::closure(x(), ast::ty("Int"), &["io"], vec![ret(ast::var("x"))]))]))];
    let pure = ast::messages(vec![ho(), ast::func(ast::sig("outer", Vec::new(), ast::ty("Int"), &[]), body())]);
    assert!(common::mentions(&pure, "higher-order effect violation") && common::mentions(&pure, "may suspend"), "{pure:?}");
    let declared = ast::messages(vec![ho(), ast::func(ast::sig("outer", Vec::new(), ast::ty("Int"), &["io"]), body())]);
    assert!(!common::mentions(&declared, "higher-order effect violation"), "{declared:?}");
}

#[test]
fn closures_never_leak_captured_or_parameter_secrets() {
    let secret = || generic("Secret", ast::ty("Int"));
    let emit = || Item::ExternFn(ast::sig("emit", vec![ast::param(ParamMode::Read, "v", secret())], ast::ty("Unit"), &["log"]));
    let s = || vec![ast::param(ParamMode::Read, "s", secret())];
    let unit_fn = fn_ty(Vec::new(), ast::ty("Unit"), &["log"], false);
    let check = |cb: Expr, cb_ty: TypeExpr| {
        let body = vec![let_fn("f", cb_ty, cb), ret(Expr::IntLit(0, ast::SP))];
        ast::messages(vec![emit(), ast::func(ast::sig("leak", s(), ast::ty("Int"), &["log"]), body)])
    };
    let sink = |v: &str| vec![Stmt::Expr { expr: call("emit", vec![("v", ast::var(v))]), span: ast::SP }];
    let captured = check(ast::closure(Vec::new(), ast::ty("Unit"), &["log"], sink("s")), unit_fn.clone());
    assert!(common::mentions(&captured, "closure passes secret `s` into sink `emit`"), "{captured:?}");
    let t_fn = fn_ty(vec![(ParamMode::Read, secret())], ast::ty("Unit"), &["log"], false);
    let by_param = check(ast::closure(vec![ast::param(ParamMode::Read, "t", secret())], ast::ty("Unit"), &["log"], sink("t")), t_fn);
    assert!(common::mentions(&by_param, "closure passes secret `t`"), "{by_param:?}");
    let exposed = check(ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ret(ast::var("s"))]), thunk());
    assert!(common::mentions(&exposed, "closure exposes secret `s`"), "{exposed:?}");
    let wrapped = check(ast::closure(Vec::new(), secret(), &[], vec![ret(ast::var("s"))]), fn_ty(Vec::new(), secret(), &[], false));
    assert!(!common::mentions(&wrapped, "exposes secret"), "{wrapped:?}");
}

#[test]
fn borrowed_callbacks_and_branch_values_cannot_launder_an_escape() {
    let wrap = |mode| {
        let keep = ret(call("Holder", vec![("cb", ast::var("cb"))]));
        ast::func(ast::sig("wrap", vec![ast::param(mode, "cb", thunk())], ast::ty("Holder"), &[]), vec![keep])
    };
    let read_cb = ast::messages(vec![holder(), wrap(ParamMode::Read)]);
    assert!(common::mentions(&read_cb, "escaping closure `cb` is stored in a record, choice or container, but it is a borrowed function parameter"), "{read_cb:?}");
    let take_cb = ast::messages(vec![holder(), wrap(ParamMode::Take)]);
    assert!(!common::mentions(&take_cb, "escaping closure"), "{take_cb:?}");

    // Moving an `edit`-capturing closure into a callee that keeps it is itself an escape.
    let moved = CallArg { mode: ParamMode::Take, name: Some("cb".to_string()), expr: ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body()), span: ast::SP };
    let launder = Expr::Call { callee: "wrap".to_string(), args: vec![moved], span: ast::SP, type_args: Vec::new() };
    let msgs = ast::messages(vec![holder(), wrap(ParamMode::Take), ast::func(ast::sig("launder", edit_x(), ast::ty("Holder"), &[]), vec![ret(launder)])]);
    assert!(common::mentions(&msgs, "is moved (`take`) into a callee that may keep it"), "{msgs:?}");

    // A closure escapes with the `if` branch that produces it, directly or through a `let`.
    let branch = || Expr::If {
        cond: Box::new(ast::var("c")),
        then_body: tail(ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body())),
        else_body: tail(ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ret(Expr::IntLit(0, ast::SP))])),
        span: ast::SP,
    };
    let params = || vec![ast::param(ParamMode::Read, "c", ast::ty("Bool")), ast::param(ParamMode::Edit, "x", ast::ty("Int"))];
    let direct = ast::messages(vec![ast::func(ast::sig("pick", params(), thunk(), &[]), vec![ret(branch())])]);
    assert!(common::mentions(&direct, "escaping closure `branch value` is returned"), "{direct:?}");
    let via_let = ast::messages(vec![ast::func(ast::sig("pickLet", params(), thunk(), &[]), vec![let_fn("g", thunk(), branch()), ret(ast::var("g"))])]);
    assert!(common::mentions(&via_let, "escaping closure `g` is returned"), "{via_let:?}");
}

#[test]
fn local_borrowing_closures_lock_their_captures_and_forwarding_is_polymorphic() {
    // While a local closure borrows `x` by `edit`, `x` itself cannot be reassigned (MVS exclusivity).
    let assign = Stmt::Assign { target: ast::var("x"), value: Expr::IntLit(5, ast::SP), span: ast::SP };
    let body = vec![let_fn("f", thunk(), ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body())), assign, ret(Expr::IntLit(0, ast::SP))];
    let msgs = ast::messages(vec![ast::func(ast::sig("lock", edit_x(), ast::ty("Int"), &[]), body)]);
    assert!(common::mentions(&msgs, "cannot assign to `x` while closure `f` captures it"), "{msgs:?}");

    // Forwarding one's own callback parameter is charged where the callback is created.
    let io_cb = fn_ty(vec![(ParamMode::Read, ast::ty("Int"))], ast::ty("Int"), &["io"], false);
    let ho = Item::ExternFn(ast::sig("ho", vec![ast::param(ParamMode::Read, "cb", io_cb.clone())], ast::ty("Int"), &[]));
    let twice = ast::func(ast::sig("twice", vec![ast::param(ParamMode::Read, "cb", io_cb)], ast::ty("Int"), &[]), vec![ret(call("ho", vec![("cb", ast::var("cb"))]))]);
    let msgs = ast::messages(vec![ho, twice]);
    assert!(!common::mentions(&msgs, "higher-order effect violation"), "{msgs:?}");
}

/// P1-5: function values have no structural `Eq` / `Ord` / `Hash` (nor container keys).
#[test]
fn function_values_have_no_structural_eq_ord_or_hash() {
    let fg = || vec![ast::param(ParamMode::Read, "f", thunk()), ast::param(ParamMode::Read, "g", thunk())];
    for op in [BinOp::Eq, BinOp::Lt] {
        let cmp = Expr::Binary { op, lhs: Box::new(ast::var("f")), rhs: Box::new(ast::var("g")), span: ast::SP };
        let msgs = ast::messages(vec![ast::func(ast::sig("cmp", fg(), ast::ty("Bool"), &[]), vec![ret(cmp)])]);
        assert!(common::mentions(&msgs, "function type `Fn() returns Int` has no structural"), "{msgs:?}");
    }
    let hashed = ast::messages(vec![ast::func(ast::sig("h", fg(), ast::ty("UInt64"), &[]), vec![ret(call("hash", vec![("value", ast::var("f"))]))])]);
    assert!(common::mentions(&hashed, "has no structural `hash`"), "{hashed:?}");
    let table = SymbolTable::default();
    let set = table.type_wf_violation(&generic("Set", thunk())).unwrap_or_default();
    assert!(set.contains("has no structural `hash`"), "{set}");
    let map = TypeExpr::Generic { name: "Map".to_string(), args: vec![thunk(), ast::ty("Int")] };
    assert!(table.type_wf_violation(&map).is_some_and(|w| w.contains("function type")));
    assert_eq!(table.type_wf_violation(&generic("List", thunk())), None, "a `List<Fn>` needs no key trait");
}

/// `apply<a, b>(f: Fn(a) returns b, x: a) returns b`, which calls `f(x)`.
fn generic_apply() -> Item {
    let f = fn_ty(vec![(ParamMode::Read, ast::ty("a"))], ast::ty("b"), &[], false);
    let mut apply = ast::sig("apply", vec![ast::param(ParamMode::Read, "f", f), ast::param(ParamMode::Read, "x", ast::ty("a"))], ast::ty("b"), &[]);
    apply.type_params = vec!["a".to_string(), "b".to_string()];
    ast::func(apply, vec![ret(call("f", vec![("arg1", ast::var("x"))]))])
}

/// P1-4: inference unifies through `Fn` types, strictly on effects and `FnOnce`.
#[test]
fn generic_inference_unifies_function_types() {
    let is_pos = || ast::closure(vec![ast::param(ParamMode::Read, "n", ast::ty("Int"))], ast::ty("Bool"), &[], vec![ret(Expr::BoolLit(true, ast::SP))]);
    let user = ast::func(ast::sig("user", Vec::new(), ast::ty("Bool"), &[]), vec![ret(call("apply", vec![("f", is_pos()), ("x", Expr::IntLit(1, ast::SP))]))]);
    let msgs = ast::messages(vec![generic_apply(), user]);
    assert!(msgs.is_empty(), "{msgs:?}");
    let wrong = ast::func(ast::sig("wrong", Vec::new(), ast::ty("Bool"), &[]), vec![ret(call("apply", vec![("f", is_pos()), ("x", Expr::BoolLit(true, ast::SP))]))]);
    let msgs = ast::messages(vec![generic_apply(), wrong]);
    assert!(common::mentions(&msgs, "argument `x` to `apply` expects"), "{msgs:?}");

    // A generic record field `cb: Fn() returns a` infers `a`, but never widens effects.
    let boxed = Item::Record(RecordDecl {
        name: "Box".to_string(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: vec!["a".to_string()],
        fields: vec![Field { name: "cb".to_string(), ty: fn_ty(Vec::new(), ast::ty("a"), &[], false), is_private: false, is_ghost: false, span: ast::SP }],
        invariants: Vec::new(),
        namespace: Vec::new(), visibility: Visibility::Public, span: ast::SP,
    });
    let make = |name: &str, effs: &'static [&'static str]| {
        let cb = ast::closure(Vec::new(), ast::ty("Int"), effs, vec![ret(Expr::IntLit(1, ast::SP))]);
        let body = vec![let_untyped("b", call("Box", vec![("cb", cb)])), ret(Expr::IntLit(0, ast::SP))];
        ast::func(ast::sig(name, Vec::new(), ast::ty("Int"), &["io"]), body)
    };
    let msgs = ast::messages(vec![boxed.clone(), make("pureBox", &[])]);
    assert!(msgs.is_empty(), "{msgs:?}");
    let msgs = ast::messages(vec![boxed, make("ioBox", &["io"])]);
    assert!(common::mentions(&msgs, "field `cb` of `Box` expects"), "{msgs:?}");

    let table = SymbolTable::default();
    assert!(table.contains_type_param(&fn_ty(vec![(ParamMode::Read, ast::ty("a"))], ast::ty("Int"), &[], false)));
    assert!(table.contains_type_param(&generic("Option", fn_ty(Vec::new(), ast::ty("b"), &[], false))));
    assert!(!table.contains_type_param(&thunk()));
}

fn let_untyped(name: &str, value: Expr) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty: None, value, span: ast::SP }
}

/// `apply(f: Fn(Int) returns Int, x: Int) returns Int`, a pure higher-order function.
fn int_apply() -> Item {
    let f = fn_ty(vec![(ParamMode::Read, ast::ty("Int"))], ast::ty("Int"), &[], false);
    let body = vec![ret(call("f", vec![("arg1", ast::var("x"))]))];
    ast::func(ast::sig("apply", vec![ast::param(ParamMode::Read, "f", f), ast::param(ParamMode::Read, "x", ast::ty("Int"))], ast::ty("Int"), &[]), body)
}

fn int_cb(effs: &[&str]) -> Expr {
    ast::closure(vec![ast::param(ParamMode::Read, "n", ast::ty("Int"))], ast::ty("Int"), effs, vec![ret(ast::var("n"))])
}

/// P0-1: a non-escaping `read` callback may exceed its declared effects when the caller pays.
#[test]
fn suspend_poly_charges_callback_effects_to_the_caller() {
    let caller = |name: &str, effs: &[&str], arg: Expr, callee: fn() -> Item| {
        let body = vec![ret(call("apply", vec![("f", arg), ("x", Expr::IntLit(1, ast::SP))]))];
        ast::messages(vec![callee(), ast::func(ast::sig(name, vec![ast::param(ParamMode::Read, "c", ast::ty("Bool"))], ast::ty("Int"), effs), body)])
    };
    for callee in [int_apply as fn() -> Item, generic_apply] {
        assert!(caller("ioCaller", &["io"], int_cb(&["io"]), callee).is_empty());
        let pure = caller("pureCaller", &[], int_cb(&["io"]), callee);
        assert!(common::mentions(&pure, "higher-order effect violation") && common::mentions(&pure, "missing [\"io\"]"), "{pure:?}");
    }
    let branch = || Expr::If { cond: Box::new(ast::var("c")), then_body: tail(int_cb(&[])), else_body: tail(int_cb(&["io"])), span: ast::SP };
    assert!(caller("ioBranch", &["io"], branch(), int_apply).is_empty());
    assert!(common::mentions(&caller("pureBranch", &[], branch(), int_apply), "higher-order effect violation"));

    // A local higher-order closure and a `CallExpr` callee are charged the same way.
    let thunk_param = vec![ast::param(ParamMode::Read, "g", thunk())];
    let ap = ast::closure(thunk_param, ast::ty("Int"), &[], vec![ret(call("g", Vec::new()))]);
    let io_thunk = ast::closure(Vec::new(), ast::ty("Int"), &["io"], vec![ret(Expr::IntLit(2, ast::SP))]);
    let local = |effs: &[&str]| {
        let body = vec![let_fn("ap", fn_ty(vec![(ParamMode::Read, thunk())], ast::ty("Int"), &[], false), ap.clone()), ret(call("ap", vec![("g", io_thunk.clone())]))];
        ast::messages(vec![ast::func(ast::sig("viaLocal", Vec::new(), ast::ty("Int"), effs), body)])
    };
    assert!(local(&["io"]).is_empty(), "{:?}", local(&["io"]));
    assert!(common::mentions(&local(&[]), "higher-order effect violation"));

    // Escaping (`take`) callbacks and opaque generics keep strict effect subtyping.
    let keep = Item::ExternFn(ast::sig("keep", vec![ast::param(ParamMode::Take, "f", thunk())], ast::ty("Unit"), &[]));
    let moved = CallArg { mode: ParamMode::Take, name: Some("f".to_string()), expr: io_thunk.clone(), span: ast::SP };
    let store = vec![Stmt::Expr { expr: Expr::Call { callee: "keep".to_string(), args: vec![moved], span: ast::SP, type_args: Vec::new() }, span: ast::SP }];
    let msgs = ast::messages(vec![keep, ast::func(ast::sig("store", Vec::new(), ast::ty("Unit"), &["io"]), store)]);
    assert!(common::mentions(&msgs, "argument `f` to `keep` expects"), "{msgs:?}");
    let mut id = ast::sig("id", vec![ast::param(ParamMode::Read, "x", ast::ty("a"))], ast::ty("a"), &[]);
    id.type_params = vec!["a".to_string()];
    let id = ast::func(id, vec![ret(ast::var("x"))]);
    let held = vec![let_untyped("g", call("id", vec![("x", io_thunk.clone())])), ret(call("g", Vec::new()))];
    let msgs = ast::messages(vec![id, ast::func(ast::sig("viaId", Vec::new(), ast::ty("Int"), &[]), held)]);
    assert!(common::mentions(&msgs, "effect violation") && !common::mentions(&msgs, "higher-order"), "{msgs:?}");
}

fn generic_id() -> Item {
    let mut id = ast::sig("id", vec![ast::param(ParamMode::Read, "x", ast::ty("a"))], ast::ty("a"), &[]);
    id.type_params = vec!["a".to_string()];
    ast::func(id, vec![ret(ast::var("x"))])
}

/// P0-2 / P0-3: borrows survive parameter laundering, nested closures, call results, array
/// stores and `CallExpr` moves. A `take` callback is no borrow, but (P1-19) a returned closure of its own type cannot capture it.
#[test]
fn borrowing_closures_cannot_escape_through_launders_or_containers() {
    let bump = || ast::closure(Vec::new(), ast::ty("Int"), &[], bump_body());
    let calls_cb = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ret(call("cb", Vec::new()))]);
    let launder = |mode| ast::func(ast::sig("launder", vec![ast::param(mode, "cb", thunk())], thunk(), &[]), vec![ret(calls_cb.clone())]);
    let msgs = ast::messages(vec![launder(ParamMode::Read)]);
    assert!(common::mentions(&msgs, "captures borrowed function parameter `cb`"), "{msgs:?}");
    let m = ast::messages(vec![launder(ParamMode::Take)]); assert!(!m.is_empty() && m.iter().all(|m| m.contains("holds a closure of its own type")), "{m:?}");

    let inner = ast::closure(Vec::new(), thunk(), &[], vec![ret(ast::var("g"))]);
    let nested = vec![let_fn("g", thunk(), bump()), let_fn("h", fn_ty(Vec::new(), thunk(), &[], false), inner), ret(Expr::IntLit(0, ast::SP))];
    let msgs = ast::messages(vec![ast::func(ast::sig("nest", edit_x(), ast::ty("Int"), &[]), nested)]);
    assert!(common::mentions(&msgs, "escaping closure `g` is returned"), "{msgs:?}");

    let via_id = vec![let_fn("g", thunk(), bump()), let_untyped("k", call("id", vec![("x", ast::var("g"))])), ret(ast::var("k"))];
    let msgs = ast::messages(vec![generic_id(), ast::func(ast::sig("viaId", edit_x(), thunk(), &[]), via_id)]);
    assert!(common::mentions(&msgs, "escaping closure `k` is returned"), "{msgs:?}");
    let int_result = vec![
        let_untyped("r", call("apply", vec![("f", ast::closure(vec![ast::param(ParamMode::Read, "n", ast::ty("Int"))], ast::ty("Int"), &[], bump_body())), ("x", Expr::IntLit(1, ast::SP))])),
        Stmt::Assign { target: ast::var("x"), value: ast::var("r"), span: ast::SP },
        Stmt::Return { value: None, span: ast::SP },
    ];
    let msgs = ast::messages(vec![generic_apply(), ast::func(ast::sig("intResult", edit_x(), ast::ty("Unit"), &[]), int_result)]);
    assert!(!common::mentions(&msgs, "borrows it"), "{msgs:?}");

    let fs = TypeExpr::Array { elem: Box::new(thunk()), size: 1 };
    let set = CallArg { mode: ParamMode::Edit, name: None, expr: ast::var("fs"), span: ast::SP };
    let at = |expr| CallArg { mode: ParamMode::Read, name: None, expr, span: ast::SP };
    let stash = Expr::Call { callee: "arraySet".to_string(), args: vec![set, at(Expr::IntLit(0, ast::SP)), at(bump())], span: ast::SP, type_args: Vec::new() };
    let params = vec![ast::param(ParamMode::Edit, "x", ast::ty("Int")), ast::param(ParamMode::Edit, "fs", fs)];
    let msgs = ast::messages(vec![ast::func(ast::sig("stash", params, ast::ty("Unit"), &[]), tail(stash))]);
    assert!(common::mentions(&msgs, "is stored in a record, choice or container"), "{msgs:?}");

    let keeper = ast::closure(vec![ast::param(ParamMode::Take, "f", thunk())], ast::ty("Unit"), &[], vec![Stmt::Return { value: None, span: ast::SP }]);
    let moved = CallArg { mode: ParamMode::Take, name: None, expr: bump(), span: ast::SP };
    let call_expr = Expr::CallExpr { callee: Box::new(keeper), args: vec![moved], span: ast::SP };
    let msgs = ast::messages(vec![ast::func(ast::sig("moveInto", edit_x(), ast::ty("Unit"), &[]), tail(call_expr))]);
    assert!(common::mentions(&msgs, "is moved (`take`) into a callee that may keep it"), "{msgs:?}");
}

/// P2-1: a shadowing parameter is no secret, and a nested closure's leak is reported once.
#[test]
fn closure_taint_respects_shadowing_and_reports_nested_leaks_once() {
    let (secret, s) = (|| generic("Secret", ast::ty("Int")), || vec![ast::param(ParamMode::Read, "s", generic("Secret", ast::ty("Int")))]);
    let shadow = ast::closure(vec![ast::param(ParamMode::Read, "s", ast::ty("Int"))], ast::ty("Int"), &[], vec![ret(ast::var("s"))]);
    let keeps = vec![let_fn("f", fn_ty(Vec::new(), secret(), &[], false), ast::closure(Vec::new(), secret(), &[], [tail(shadow), vec![ret(ast::var("s"))]].concat()))];
    assert!(ast::messages(vec![ast::func(ast::sig("shadow", s(), ast::ty("Unit"), &[]), keeps)]).is_empty());
    let emit = Item::ExternFn(ast::sig("emit", s(), ast::ty("Unit"), &["log"]));
    let inner = ast::closure(Vec::new(), ast::ty("Unit"), &["log"], tail(call("emit", vec![("s", ast::var("s"))])));
    let msgs = ast::messages(vec![emit, ast::func(ast::sig("twice", s(), ast::ty("Unit"), &["log"]), tail(ast::closure(Vec::new(), ast::ty("Unit"), &["log"], tail(inner))))]);
    assert_eq!(msgs.iter().filter(|m| m.contains("closure passes secret `s` into sink `emit`")).count(), 1, "{msgs:?}");
}
