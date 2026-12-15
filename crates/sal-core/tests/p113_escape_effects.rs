//! Phase 1.1.3: function-type well-formedness, `Fn` / `FnOnce` linearity, canonicalization,
//! closure escape rules, higher-order effect (`SuspendPoly`) polymorphism and `Secret<T>`
//! capture taint, all on hand-built ASTs (no parser dependency).

use sal_core::ast::CallArg;
use sal_core::checker::{SymbolTable, effects_from};
use sal_core::{
    BinOp, Expr, Field, FnDecl, FnParamType, FnSig, Item, Module, Param, ParamMode, RecordDecl, Span,
    Stmt, TypeExpr, Visibility, check_module,
};

const SP: Span = Span::new(1, 1);

fn ty(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

fn generic(name: &str, arg: TypeExpr) -> TypeExpr {
    TypeExpr::Generic { name: name.to_string(), args: vec![arg] }
}

fn fn_ty(params: Vec<(ParamMode, TypeExpr)>, ret: TypeExpr, effects: &[&str], once: bool) -> TypeExpr {
    let params = params.into_iter().map(|(mode, ty)| FnParamType { mode, ty }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(effects_from(effects)), once }
}

fn param(mode: ParamMode, name: &str, ty: TypeExpr) -> Param {
    Param { mode, name: name.to_string(), ty, span: SP }
}

fn var(name: &str) -> Expr {
    Expr::Var(name.to_string(), SP)
}

fn call(callee: &str, args: Vec<(&str, Expr)>) -> Expr {
    let args = args
        .into_iter()
        .map(|(name, expr)| CallArg { mode: ParamMode::Read, name: Some(name.to_string()), expr, span: SP })
        .collect();
    Expr::Call { callee: callee.to_string(), args, span: SP, type_args: Vec::new() }
}

fn closure(params: Vec<Param>, ret: TypeExpr, effects: &[&str], body: Vec<Stmt>) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(effects_from(effects)), body, span: SP }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Return { value: Some(value), span: SP }
}

fn let_fn(name: &str, ty: TypeExpr, value: Expr) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty: Some(ty), value, span: SP }
}

/// `x = x + 1; return x`: an `edit` capture of `x`.
fn bump_body() -> Vec<Stmt> {
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(var("x")), rhs: Box::new(Expr::IntLit(1, SP)), span: SP };
    vec![Stmt::Assign { target: var("x"), value: sum, span: SP }, ret(var("x"))]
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

/// Every diagnostic message of checking `items` as one module.
fn messages(items: Vec<Item>) -> Vec<String> {
    match check_module(&Module { items }) {
        Ok(()) => Vec::new(),
        Err(err) => err.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

fn mentions(msgs: &[String], needle: &str) -> bool {
    msgs.iter().any(|m| m.contains(needle))
}

fn thunk() -> TypeExpr {
    fn_ty(Vec::new(), ty("Int"), &[], false)
}

/// `record Holder { cb: Fn() returns Int }`.
fn holder() -> Item {
    Item::Record(RecordDecl {
        name: "Holder".to_string(),
        is_must: false,
        type_params: Vec::new(),
        fields: vec![Field { name: "cb".to_string(), ty: thunk(), span: SP }],
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    })
}

fn edit_x() -> Vec<Param> {
    vec![param(ParamMode::Edit, "x", ty("Int"))]
}

fn tail(expr: Expr) -> Vec<Stmt> {
    vec![Stmt::Expr { expr, span: SP }]
}

#[test]
fn function_types_are_well_formed_or_cleanly_rejected() {
    let table = SymbolTable::default();
    let ok = fn_ty(vec![(ParamMode::Read, ty("Int")), (ParamMode::Edit, ty("Bool"))], ty("String"), &["io"], false);
    assert!(table.is_valid_type(&ok));
    assert_eq!(table.type_wf_violation(&ok), None);
    assert_eq!(table.type_wf_violation(&fn_ty(Vec::new(), ty("Unit"), &[], true)), None);
    let view_param = fn_ty(vec![(ParamMode::Read, generic("Slice", ty("Int")))], ty("Int"), &[], false);
    assert_eq!(table.type_wf_violation(&view_param), None);
    assert!(table.type_may_escape(&view_param), "a `read` view parameter does not make a callback a view");

    let bad_effect = fn_ty(Vec::new(), ty("Unit"), &["bogus"], false);
    assert!(!table.is_valid_type(&bad_effect));
    let why = table.type_wf_violation(&bad_effect).unwrap_or_default();
    assert!(why.contains("unknown effect `bogus`"), "{why}");
    let unknown = fn_ty(vec![(ParamMode::Read, ty("Nope"))], ty("Int"), &[], false);
    assert!(table.type_wf_violation(&unknown).is_some_and(|w| w.contains("unknown parameter type")));
    let returns_view = fn_ty(Vec::new(), generic("Slice", ty("Int")), &[], false);
    assert!(table.type_wf_violation(&returns_view).is_some());
    let edit_view = fn_ty(vec![(ParamMode::Edit, generic("Slice", ty("Int")))], ty("Int"), &[], false);
    assert!(table.type_wf_violation(&edit_view).is_some_and(|w| w.contains("`read` parameter")));
    let once_list = generic("List", fn_ty(Vec::new(), ty("Unit"), &[], true));
    assert!(table.type_wf_violation(&once_list).is_some_and(|w| w.contains("linear `must`")));

    // A higher-order signature is accepted end to end (`checker::ffi` keeps callbacks out of externs).
    let ho = sig("ho", vec![param(ParamMode::Read, "cb", fn_ty(vec![(ParamMode::Read, ty("Int"))], ty("Int"), &[], false))], ty("Int"), &[]);
    assert_eq!(messages(vec![func(ho, vec![ret(Expr::IntLit(0, SP))])]), Vec::<String>::new());
}

#[test]
fn only_fn_once_is_linear_and_canon_reaches_inside_fn() {
    let table = SymbolTable::default();
    assert!(!table.is_must_type(&thunk()));
    assert!(table.is_must_type(&fn_ty(Vec::new(), ty("Int"), &[], true)));
    let raw = fn_ty(vec![(ParamMode::Edit, ty("Int64"))], generic("Option", ty("Float64")), &["net", "io"], true);
    let canon = fn_ty(vec![(ParamMode::Edit, ty("Int"))], generic("Option", ty("Float")), &["io", "net"], true);
    assert_eq!(SymbolTable::canon_type(&raw), canon);
}

#[test]
fn escaping_closures_cannot_borrow_edit_or_slice_captures() {
    let returned = messages(vec![func(sig("bump", edit_x(), thunk(), &[]), vec![ret(closure(Vec::new(), ty("Int"), &[], bump_body()))])]);
    assert!(mentions(&returned, "escaping closure") && mentions(&returned, "by `edit` borrow"), "{returned:?}");

    let via_local = vec![let_fn("f", thunk(), closure(Vec::new(), ty("Int"), &[], bump_body())), ret(var("f"))];
    let local = messages(vec![func(sig("bumpLocal", edit_x(), thunk(), &[]), via_local)]);
    assert!(mentions(&local, "escaping closure `f` is returned"), "{local:?}");

    let stored = call("Holder", vec![("cb", closure(Vec::new(), ty("Int"), &[], bump_body()))]);
    let store = messages(vec![holder(), func(sig("store", edit_x(), ty("Holder"), &[]), vec![ret(stored)])]);
    assert!(mentions(&store, "is stored in a record, choice or container"), "{store:?}");

    let s = vec![param(ParamMode::Read, "s", generic("Slice", ty("Int")))];
    let read_s = vec![Stmt::Expr { expr: var("s"), span: SP }, ret(Expr::IntLit(0, SP))];
    let view = messages(vec![func(sig("view", s, thunk(), &[]), vec![ret(closure(Vec::new(), ty("Int"), &[], read_s))])]);
    assert!(mentions(&view, "captures borrowed view `s"), "{view:?}");
}

#[test]
fn value_captures_escape_and_borrowing_closures_may_stay_local() {
    let y = vec![param(ParamMode::Read, "y", ty("Int"))];
    let sum = Expr::Binary { op: BinOp::Add, lhs: Box::new(var("n")), rhs: Box::new(var("y")), span: SP };
    let adder = closure(y, ty("Int"), &[], vec![ret(sum)]);
    let add_ty = fn_ty(vec![(ParamMode::Read, ty("Int"))], ty("Int"), &[], false);
    let msgs = messages(vec![func(sig("makeAdder", vec![param(ParamMode::Read, "n", ty("Int"))], add_ty, &[]), vec![ret(adder)])]);
    assert!(!mentions(&msgs, "escaping closure"), "{msgs:?}");

    let ho = sig("ho", vec![param(ParamMode::Read, "cb", thunk())], ty("Int"), &[]);
    let local = call("ho", vec![("cb", closure(Vec::new(), ty("Int"), &[], bump_body()))]);
    let msgs = messages(vec![Item::ExternFn(ho), func(sig("useLocal", edit_x(), ty("Int"), &[]), vec![ret(local)])]);
    assert!(!mentions(&msgs, "escaping closure"), "{msgs:?}");
}

#[test]
fn higher_order_calls_are_charged_the_callback_effects() {
    let both = SymbolTable::inst_ho_effects(&effects_from(&["log"]), &effects_from(&["io"]));
    assert_eq!(both, effects_from(&["io", "log"]));
    assert!(SymbolTable::may_suspend(&both) && !SymbolTable::may_suspend(&effects_from(&["log", "alloc"])));

    let int_cb = fn_ty(vec![(ParamMode::Read, ty("Int"))], ty("Int"), &[], false);
    let ho = || Item::ExternFn(sig("ho", vec![param(ParamMode::Read, "cb", int_cb.clone())], ty("Int"), &[]));
    let x = || vec![param(ParamMode::Read, "x", ty("Int"))];
    let body = || vec![ret(call("ho", vec![("cb", closure(x(), ty("Int"), &["io"], vec![ret(var("x"))]))]))];
    let pure = messages(vec![ho(), func(sig("outer", Vec::new(), ty("Int"), &[]), body())]);
    assert!(mentions(&pure, "higher-order effect violation") && mentions(&pure, "may suspend"), "{pure:?}");
    let declared = messages(vec![ho(), func(sig("outer", Vec::new(), ty("Int"), &["io"]), body())]);
    assert!(!mentions(&declared, "higher-order effect violation"), "{declared:?}");
}

#[test]
fn closures_never_leak_captured_or_parameter_secrets() {
    let secret = || generic("Secret", ty("Int"));
    let emit = || Item::ExternFn(sig("emit", vec![param(ParamMode::Read, "v", secret())], ty("Unit"), &["log"]));
    let s = || vec![param(ParamMode::Read, "s", secret())];
    let unit_fn = fn_ty(Vec::new(), ty("Unit"), &["log"], false);
    let check = |cb: Expr, cb_ty: TypeExpr| {
        let body = vec![let_fn("f", cb_ty, cb), ret(Expr::IntLit(0, SP))];
        messages(vec![emit(), func(sig("leak", s(), ty("Int"), &["log"]), body)])
    };
    let sink = |v: &str| vec![Stmt::Expr { expr: call("emit", vec![("v", var(v))]), span: SP }];
    let captured = check(closure(Vec::new(), ty("Unit"), &["log"], sink("s")), unit_fn.clone());
    assert!(mentions(&captured, "closure passes secret `s` into sink `emit`"), "{captured:?}");
    let t_fn = fn_ty(vec![(ParamMode::Read, secret())], ty("Unit"), &["log"], false);
    let by_param = check(closure(vec![param(ParamMode::Read, "t", secret())], ty("Unit"), &["log"], sink("t")), t_fn);
    assert!(mentions(&by_param, "closure passes secret `t`"), "{by_param:?}");
    let exposed = check(closure(Vec::new(), ty("Int"), &[], vec![ret(var("s"))]), thunk());
    assert!(mentions(&exposed, "closure exposes secret `s`"), "{exposed:?}");
    let wrapped = check(closure(Vec::new(), secret(), &[], vec![ret(var("s"))]), fn_ty(Vec::new(), secret(), &[], false));
    assert!(!mentions(&wrapped, "exposes secret"), "{wrapped:?}");
}

#[test]
fn borrowed_callbacks_and_branch_values_cannot_launder_an_escape() {
    let wrap = |mode| {
        let keep = ret(call("Holder", vec![("cb", var("cb"))]));
        func(sig("wrap", vec![param(mode, "cb", thunk())], ty("Holder"), &[]), vec![keep])
    };
    let read_cb = messages(vec![holder(), wrap(ParamMode::Read)]);
    assert!(mentions(&read_cb, "escaping closure `cb` is stored in a record, choice or container, but it is a borrowed function parameter"), "{read_cb:?}");
    let take_cb = messages(vec![holder(), wrap(ParamMode::Take)]);
    assert!(!mentions(&take_cb, "escaping closure"), "{take_cb:?}");

    // Moving an `edit`-capturing closure into a callee that keeps it is itself an escape.
    let moved = CallArg { mode: ParamMode::Take, name: Some("cb".to_string()), expr: closure(Vec::new(), ty("Int"), &[], bump_body()), span: SP };
    let launder = Expr::Call { callee: "wrap".to_string(), args: vec![moved], span: SP, type_args: Vec::new() };
    let msgs = messages(vec![holder(), wrap(ParamMode::Take), func(sig("launder", edit_x(), ty("Holder"), &[]), vec![ret(launder)])]);
    assert!(mentions(&msgs, "is moved (`take`) into a callee that may keep it"), "{msgs:?}");

    // A closure escapes with the `if` branch that produces it, directly or through a `let`.
    let branch = || Expr::If {
        cond: Box::new(var("c")),
        then_body: tail(closure(Vec::new(), ty("Int"), &[], bump_body())),
        else_body: tail(closure(Vec::new(), ty("Int"), &[], vec![ret(Expr::IntLit(0, SP))])),
        span: SP,
    };
    let params = || vec![param(ParamMode::Read, "c", ty("Bool")), param(ParamMode::Edit, "x", ty("Int"))];
    let direct = messages(vec![func(sig("pick", params(), thunk(), &[]), vec![ret(branch())])]);
    assert!(mentions(&direct, "escaping closure `branch value` is returned"), "{direct:?}");
    let via_let = messages(vec![func(sig("pickLet", params(), thunk(), &[]), vec![let_fn("g", thunk(), branch()), ret(var("g"))])]);
    assert!(mentions(&via_let, "escaping closure `g` is returned"), "{via_let:?}");
}

#[test]
fn local_borrowing_closures_lock_their_captures_and_forwarding_is_polymorphic() {
    // While a local closure borrows `x` by `edit`, `x` itself cannot be reassigned (MVS exclusivity).
    let assign = Stmt::Assign { target: var("x"), value: Expr::IntLit(5, SP), span: SP };
    let body = vec![let_fn("f", thunk(), closure(Vec::new(), ty("Int"), &[], bump_body())), assign, ret(Expr::IntLit(0, SP))];
    let msgs = messages(vec![func(sig("lock", edit_x(), ty("Int"), &[]), body)]);
    assert!(mentions(&msgs, "cannot assign to `x` while closure `f` captures it"), "{msgs:?}");

    // Forwarding one's own callback parameter is charged where the callback is created.
    let io_cb = fn_ty(vec![(ParamMode::Read, ty("Int"))], ty("Int"), &["io"], false);
    let ho = Item::ExternFn(sig("ho", vec![param(ParamMode::Read, "cb", io_cb.clone())], ty("Int"), &[]));
    let twice = func(sig("twice", vec![param(ParamMode::Read, "cb", io_cb)], ty("Int"), &[]), vec![ret(call("ho", vec![("cb", var("cb"))]))]);
    let msgs = messages(vec![ho, twice]);
    assert!(!mentions(&msgs, "higher-order effect violation"), "{msgs:?}");
}

/// P1-5: function values have no structural `Eq` / `Ord` / `Hash` (nor container keys).
#[test]
fn function_values_have_no_structural_eq_ord_or_hash() {
    let fg = || vec![param(ParamMode::Read, "f", thunk()), param(ParamMode::Read, "g", thunk())];
    for op in [BinOp::Eq, BinOp::Lt] {
        let cmp = Expr::Binary { op, lhs: Box::new(var("f")), rhs: Box::new(var("g")), span: SP };
        let msgs = messages(vec![func(sig("cmp", fg(), ty("Bool"), &[]), vec![ret(cmp)])]);
        assert!(mentions(&msgs, "function type `Fn() returns Int` has no structural"), "{msgs:?}");
    }
    let hashed = messages(vec![func(sig("h", fg(), ty("UInt64"), &[]), vec![ret(call("hash", vec![("value", var("f"))]))])]);
    assert!(mentions(&hashed, "has no structural `hash`"), "{hashed:?}");
    let table = SymbolTable::default();
    let set = table.type_wf_violation(&generic("Set", thunk())).unwrap_or_default();
    assert!(set.contains("has no structural `hash`"), "{set}");
    let map = TypeExpr::Generic { name: "Map".to_string(), args: vec![thunk(), ty("Int")] };
    assert!(table.type_wf_violation(&map).is_some_and(|w| w.contains("function type")));
    assert_eq!(table.type_wf_violation(&generic("List", thunk())), None, "a `List<Fn>` needs no key trait");
}

/// `apply<a, b>(f: Fn(a) returns b, x: a) returns b`, which calls `f(x)`.
fn generic_apply() -> Item {
    let f = fn_ty(vec![(ParamMode::Read, ty("a"))], ty("b"), &[], false);
    let mut apply = sig("apply", vec![param(ParamMode::Read, "f", f), param(ParamMode::Read, "x", ty("a"))], ty("b"), &[]);
    apply.type_params = vec!["a".to_string(), "b".to_string()];
    func(apply, vec![ret(call("f", vec![("arg1", var("x"))]))])
}

/// P1-4: inference unifies through `Fn` types, strictly on effects and `FnOnce`.
#[test]
fn generic_inference_unifies_function_types() {
    let is_pos = || closure(vec![param(ParamMode::Read, "n", ty("Int"))], ty("Bool"), &[], vec![ret(Expr::BoolLit(true, SP))]);
    let user = func(sig("user", Vec::new(), ty("Bool"), &[]), vec![ret(call("apply", vec![("f", is_pos()), ("x", Expr::IntLit(1, SP))]))]);
    let msgs = messages(vec![generic_apply(), user]);
    assert!(msgs.is_empty(), "{msgs:?}");
    let wrong = func(sig("wrong", Vec::new(), ty("Bool"), &[]), vec![ret(call("apply", vec![("f", is_pos()), ("x", Expr::BoolLit(true, SP))]))]);
    let msgs = messages(vec![generic_apply(), wrong]);
    assert!(mentions(&msgs, "argument `x` to `apply` expects"), "{msgs:?}");

    // A generic record field `cb: Fn() returns a` infers `a`, but never widens effects.
    let boxed = Item::Record(RecordDecl {
        name: "Box".to_string(),
        is_must: false,
        type_params: vec!["a".to_string()],
        fields: vec![Field { name: "cb".to_string(), ty: fn_ty(Vec::new(), ty("a"), &[], false), span: SP }],
        namespace: Vec::new(), visibility: Visibility::Public, span: SP,
    });
    let make = |name: &str, effs: &'static [&'static str]| {
        let cb = closure(Vec::new(), ty("Int"), effs, vec![ret(Expr::IntLit(1, SP))]);
        let body = vec![let_untyped("b", call("Box", vec![("cb", cb)])), ret(Expr::IntLit(0, SP))];
        func(sig(name, Vec::new(), ty("Int"), &["io"]), body)
    };
    let msgs = messages(vec![boxed.clone(), make("pureBox", &[])]);
    assert!(msgs.is_empty(), "{msgs:?}");
    let msgs = messages(vec![boxed, make("ioBox", &["io"])]);
    assert!(mentions(&msgs, "field `cb` of `Box` expects"), "{msgs:?}");

    let table = SymbolTable::default();
    assert!(table.contains_type_param(&fn_ty(vec![(ParamMode::Read, ty("a"))], ty("Int"), &[], false)));
    assert!(table.contains_type_param(&generic("Option", fn_ty(Vec::new(), ty("b"), &[], false))));
    assert!(!table.contains_type_param(&thunk()));
}

fn let_untyped(name: &str, value: Expr) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty: None, value, span: SP }
}

/// `apply(f: Fn(Int) returns Int, x: Int) returns Int`, a pure higher-order function.
fn int_apply() -> Item {
    let f = fn_ty(vec![(ParamMode::Read, ty("Int"))], ty("Int"), &[], false);
    let body = vec![ret(call("f", vec![("arg1", var("x"))]))];
    func(sig("apply", vec![param(ParamMode::Read, "f", f), param(ParamMode::Read, "x", ty("Int"))], ty("Int"), &[]), body)
}

fn int_cb(effs: &[&str]) -> Expr {
    closure(vec![param(ParamMode::Read, "n", ty("Int"))], ty("Int"), effs, vec![ret(var("n"))])
}

/// P0-1: a non-escaping `read` callback may exceed its declared effects when the caller pays.
#[test]
fn suspend_poly_charges_callback_effects_to_the_caller() {
    let caller = |name: &str, effs: &[&str], arg: Expr, callee: fn() -> Item| {
        let body = vec![ret(call("apply", vec![("f", arg), ("x", Expr::IntLit(1, SP))]))];
        messages(vec![callee(), func(sig(name, vec![param(ParamMode::Read, "c", ty("Bool"))], ty("Int"), effs), body)])
    };
    for callee in [int_apply as fn() -> Item, generic_apply] {
        assert!(caller("ioCaller", &["io"], int_cb(&["io"]), callee).is_empty());
        let pure = caller("pureCaller", &[], int_cb(&["io"]), callee);
        assert!(mentions(&pure, "higher-order effect violation") && mentions(&pure, "missing [\"io\"]"), "{pure:?}");
    }
    let branch = || Expr::If { cond: Box::new(var("c")), then_body: tail(int_cb(&[])), else_body: tail(int_cb(&["io"])), span: SP };
    assert!(caller("ioBranch", &["io"], branch(), int_apply).is_empty());
    assert!(mentions(&caller("pureBranch", &[], branch(), int_apply), "higher-order effect violation"));

    // A local higher-order closure and a `CallExpr` callee are charged the same way.
    let thunk_param = vec![param(ParamMode::Read, "g", thunk())];
    let ap = closure(thunk_param, ty("Int"), &[], vec![ret(call("g", Vec::new()))]);
    let io_thunk = closure(Vec::new(), ty("Int"), &["io"], vec![ret(Expr::IntLit(2, SP))]);
    let local = |effs: &[&str]| {
        let body = vec![let_fn("ap", fn_ty(vec![(ParamMode::Read, thunk())], ty("Int"), &[], false), ap.clone()), ret(call("ap", vec![("g", io_thunk.clone())]))];
        messages(vec![func(sig("viaLocal", Vec::new(), ty("Int"), effs), body)])
    };
    assert!(local(&["io"]).is_empty(), "{:?}", local(&["io"]));
    assert!(mentions(&local(&[]), "higher-order effect violation"));

    // Escaping (`take`) callbacks and opaque generics keep strict effect subtyping.
    let keep = Item::ExternFn(sig("keep", vec![param(ParamMode::Take, "f", thunk())], ty("Unit"), &[]));
    let moved = CallArg { mode: ParamMode::Take, name: Some("f".to_string()), expr: io_thunk.clone(), span: SP };
    let store = vec![Stmt::Expr { expr: Expr::Call { callee: "keep".to_string(), args: vec![moved], span: SP, type_args: Vec::new() }, span: SP }];
    let msgs = messages(vec![keep, func(sig("store", Vec::new(), ty("Unit"), &["io"]), store)]);
    assert!(mentions(&msgs, "argument `f` to `keep` expects"), "{msgs:?}");
    let mut id = sig("id", vec![param(ParamMode::Read, "x", ty("a"))], ty("a"), &[]);
    id.type_params = vec!["a".to_string()];
    let id = func(id, vec![ret(var("x"))]);
    let held = vec![let_untyped("g", call("id", vec![("x", io_thunk.clone())])), ret(call("g", Vec::new()))];
    let msgs = messages(vec![id, func(sig("viaId", Vec::new(), ty("Int"), &[]), held)]);
    assert!(mentions(&msgs, "effect violation") && !mentions(&msgs, "higher-order"), "{msgs:?}");
}

fn generic_id() -> Item {
    let mut id = sig("id", vec![param(ParamMode::Read, "x", ty("a"))], ty("a"), &[]);
    id.type_params = vec!["a".to_string()];
    func(id, vec![ret(var("x"))])
}

/// P0-2 / P0-3: borrows survive parameter laundering, nested closures, call results, array
/// stores and `CallExpr` moves. A `take` callback is no borrow, but (P1-19) a returned closure of its own type cannot capture it.
#[test]
fn borrowing_closures_cannot_escape_through_launders_or_containers() {
    let bump = || closure(Vec::new(), ty("Int"), &[], bump_body());
    let calls_cb = closure(Vec::new(), ty("Int"), &[], vec![ret(call("cb", Vec::new()))]);
    let launder = |mode| func(sig("launder", vec![param(mode, "cb", thunk())], thunk(), &[]), vec![ret(calls_cb.clone())]);
    let msgs = messages(vec![launder(ParamMode::Read)]);
    assert!(mentions(&msgs, "captures borrowed function parameter `cb`"), "{msgs:?}");
    let m = messages(vec![launder(ParamMode::Take)]); assert!(!m.is_empty() && m.iter().all(|m| m.contains("holds a closure of its own type")), "{m:?}");

    let inner = closure(Vec::new(), thunk(), &[], vec![ret(var("g"))]);
    let nested = vec![let_fn("g", thunk(), bump()), let_fn("h", fn_ty(Vec::new(), thunk(), &[], false), inner), ret(Expr::IntLit(0, SP))];
    let msgs = messages(vec![func(sig("nest", edit_x(), ty("Int"), &[]), nested)]);
    assert!(mentions(&msgs, "escaping closure `g` is returned"), "{msgs:?}");

    let via_id = vec![let_fn("g", thunk(), bump()), let_untyped("k", call("id", vec![("x", var("g"))])), ret(var("k"))];
    let msgs = messages(vec![generic_id(), func(sig("viaId", edit_x(), thunk(), &[]), via_id)]);
    assert!(mentions(&msgs, "escaping closure `k` is returned"), "{msgs:?}");
    let int_result = vec![
        let_untyped("r", call("apply", vec![("f", closure(vec![param(ParamMode::Read, "n", ty("Int"))], ty("Int"), &[], bump_body())), ("x", Expr::IntLit(1, SP))])),
        Stmt::Assign { target: var("x"), value: var("r"), span: SP },
        Stmt::Return { value: None, span: SP },
    ];
    let msgs = messages(vec![generic_apply(), func(sig("intResult", edit_x(), ty("Unit"), &[]), int_result)]);
    assert!(!mentions(&msgs, "borrows it"), "{msgs:?}");

    let fs = TypeExpr::Array { elem: Box::new(thunk()), size: 1 };
    let set = CallArg { mode: ParamMode::Edit, name: None, expr: var("fs"), span: SP };
    let at = |expr| CallArg { mode: ParamMode::Read, name: None, expr, span: SP };
    let stash = Expr::Call { callee: "arraySet".to_string(), args: vec![set, at(Expr::IntLit(0, SP)), at(bump())], span: SP, type_args: Vec::new() };
    let params = vec![param(ParamMode::Edit, "x", ty("Int")), param(ParamMode::Edit, "fs", fs)];
    let msgs = messages(vec![func(sig("stash", params, ty("Unit"), &[]), tail(stash))]);
    assert!(mentions(&msgs, "is stored in a record, choice or container"), "{msgs:?}");

    let keeper = closure(vec![param(ParamMode::Take, "f", thunk())], ty("Unit"), &[], vec![Stmt::Return { value: None, span: SP }]);
    let moved = CallArg { mode: ParamMode::Take, name: None, expr: bump(), span: SP };
    let call_expr = Expr::CallExpr { callee: Box::new(keeper), args: vec![moved], span: SP };
    let msgs = messages(vec![func(sig("moveInto", edit_x(), ty("Unit"), &[]), tail(call_expr))]);
    assert!(mentions(&msgs, "is moved (`take`) into a callee that may keep it"), "{msgs:?}");
}

/// P2-1: a shadowing parameter is no secret, and a nested closure's leak is reported once.
#[test]
fn closure_taint_respects_shadowing_and_reports_nested_leaks_once() {
    let (secret, s) = (|| generic("Secret", ty("Int")), || vec![param(ParamMode::Read, "s", generic("Secret", ty("Int")))]);
    let shadow = closure(vec![param(ParamMode::Read, "s", ty("Int"))], ty("Int"), &[], vec![ret(var("s"))]);
    let keeps = vec![let_fn("f", fn_ty(Vec::new(), secret(), &[], false), closure(Vec::new(), secret(), &[], [tail(shadow), vec![ret(var("s"))]].concat()))];
    assert!(messages(vec![func(sig("shadow", s(), ty("Unit"), &[]), keeps)]).is_empty());
    let emit = Item::ExternFn(sig("emit", s(), ty("Unit"), &["log"]));
    let inner = closure(Vec::new(), ty("Unit"), &["log"], tail(call("emit", vec![("s", var("s"))])));
    let msgs = messages(vec![emit, func(sig("twice", s(), ty("Unit"), &["log"]), tail(closure(Vec::new(), ty("Unit"), &["log"], tail(inner))))]);
    assert_eq!(msgs.iter().filter(|m| m.contains("closure passes secret `s` into sink `emit`")).count(), 1, "{msgs:?}");
}
