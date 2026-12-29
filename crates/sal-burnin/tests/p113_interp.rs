//! Reference-interpreter semantics for Phase 1.1.3 closures, on hand-built ASTs (independent
//! of the parser): value captures in higher-order calls, `edit` captures that update the
//! caller, escaping closures called through `Expr::CallExpr`, `edit` parameters, nested
//! closures, single-use traps, and the fuel budget.

use sal_burnin::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module};
use sal_core::ast::CallArg;
use sal_core::{BinOp, EffectSet, Expr, Field, FnDecl, FnParamType, FnSig, Item, Module, Param, ParamMode, RecordDecl, Span, Stmt, TypeExpr, Visibility};

const S: Span = Span::new(1, 1);

fn int() -> TypeExpr {
    TypeExpr::named("Int")
}

fn ints4() -> TypeExpr {
    TypeExpr::Array { elem: Box::new(int()), size: 4 }
}

fn fn_ty(params: Vec<TypeExpr>, ret: TypeExpr, once: bool) -> TypeExpr {
    let params = params.into_iter().map(|ty| FnParamType { mode: ParamMode::Read, name: None, ty }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(EffectSet::none()), once, contracts: Box::default() }
}

fn var(name: &str) -> Expr {
    Expr::Var(name.into(), S)
}

fn lit(n: i128) -> Expr {
    Expr::IntLit(n, S)
}

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), span: S }
}

fn arg_as(mode: ParamMode, expr: Expr) -> CallArg {
    CallArg { mode, name: None, expr, span: S }
}

fn call_with(callee: &str, args: Vec<CallArg>) -> Expr {
    Expr::Call { callee: callee.into(), args, span: S, type_args: Vec::new() }
}

fn call(callee: &str, args: Vec<Expr>) -> Expr {
    call_with(callee, args.into_iter().map(|e| arg_as(ParamMode::Read, e)).collect())
}

fn call_expr(callee: Expr, args: Vec<Expr>) -> Expr {
    let args = args.into_iter().map(|e| arg_as(ParamMode::Read, e)).collect();
    Expr::CallExpr { callee: Box::new(callee), args, span: S }
}

fn param_as(mode: ParamMode, name: &str, ty: TypeExpr) -> Param {
    Param { mode, name: name.into(), ty, default: None, span: S }
}

fn param(name: &str, ty: TypeExpr) -> Param {
    param_as(ParamMode::Read, name, ty)
}

fn closure(params: Vec<Param>, ret: TypeExpr, body: Vec<Stmt>) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(EffectSet::none()), body, span: S }
}

fn bind(mutable: bool, name: &str, ty: Option<TypeExpr>, value: Expr) -> Stmt {
    Stmt::Let { mutable, name: name.into(), ty, value, span: S }
}

fn let_(name: &str, value: Expr) -> Stmt {
    bind(false, name, None, value)
}

fn var_(name: &str, value: Expr) -> Stmt {
    bind(true, name, None, value)
}

fn assign(name: &str, value: Expr) -> Stmt {
    Stmt::Assign { target: var(name), value, span: S }
}

fn ret(value: Expr) -> Stmt {
    Stmt::Return { value: Some(value), span: S }
}

fn run_stmt(expr: Expr) -> Stmt {
    Stmt::Expr { expr, span: S }
}

fn for_range(var: &str, end: Expr, body: Vec<Stmt>) -> Stmt {
    Stmt::ForRange { var: var.into(), start: lit(0), end, body, span: S }
}

fn function(name: &str, params: Vec<Param>, ret: TypeExpr, body: Vec<Stmt>) -> Item {
    let sig = FnSig {
        name: name.into(),
        is_unsafe: false,
        is_ghost: false, gpu_stage: None, link_name: None,
        type_params: Vec::new(),
        params,
        ret,
        effects: EffectSet::none(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: S,
    };
    Item::Fn(FnDecl { sig, export_name: None, contracts: Vec::new(), body, target_overrides: Vec::new() })
}

fn run(mut items: Vec<Item>, body: Vec<Stmt>, fuel: u64) -> EvalOutcome {
    items.push(function("entry", Vec::new(), int(), body));
    eval_checked_module(&Module { items }, "entry", fuel).unwrap_or_else(|e| panic!("{e}"))
}

fn value(items: Vec<Item>, body: Vec<Stmt>) -> EvalValue {
    match run(items, body, 100_000) {
        EvalOutcome::Value(v) => v,
        EvalOutcome::Fault(f) => panic!("unexpected fault {f:?}"),
    }
}

/// `apply(f, x)`, `fold(xs, init, f)` and `map(xs, f)` over `Array<Int, 4>`.
fn higher_order() -> Vec<Item> {
    let unary = || fn_ty(vec![int()], int(), false);
    let get = || call("arrayGet", vec![var("xs"), var("i")]);
    vec![
        function("apply", vec![param("f", unary()), param("x", int())], int(), vec![ret(call("f", vec![var("x")]))]),
        function(
            "fold",
            vec![param("xs", ints4()), param("init", int()), param("f", fn_ty(vec![int(), int()], int(), false))],
            int(),
            vec![var_("acc", var("init")), for_range("i", lit(4), vec![assign("acc", call("f", vec![var("acc"), get()]))]), ret(var("acc"))],
        ),
        function(
            "map",
            vec![param("xs", ints4()), param("f", unary())],
            ints4(),
            vec![var_("out", var("xs")), for_range("i", lit(4), vec![run_stmt(call("arraySet", vec![var("out"), var("i"), call("f", vec![get()])]))]), ret(var("out"))],
        ),
    ]
}

/// `repeat(n, f)` calls `f()` `n` times.
fn repeat() -> Item {
    let f = fn_ty(Vec::new(), TypeExpr::unit(), false);
    function("repeat", vec![param("n", int()), param("f", f)], TypeExpr::unit(), vec![for_range("i", var("n"), vec![run_stmt(call("f", Vec::new()))])])
}

/// `function() returns Unit do <name> = <name> <op> <by> end`
fn mutate(name: &str, op: BinOp, by: i128) -> Expr {
    closure(Vec::new(), TypeExpr::unit(), vec![assign(name, bin(op, var(name), lit(by)))])
}

#[test]
fn read_captures_copy_values_into_higher_order_functions() {
    let scale = closure(vec![param("x", int())], int(), vec![ret(bin(BinOp::Mul, var("x"), var("k")))]);
    let add = closure(vec![param("a", int()), param("b", int())], int(), vec![ret(bin(BinOp::Add, var("a"), var("b")))]);
    let body = vec![
        var_("k", lit(3)),
        let_("scale", scale),
        // Value capture: the closure keeps `k == 3`.
        assign("k", lit(100)),
        let_("ys", call("map", vec![Expr::ArrayLit { elements: (1..=4).map(lit).collect(), span: S, repeat: None }, var("scale")])),
        ret(bin(BinOp::Add, bin(BinOp::Add, call("apply", vec![var("scale"), lit(14)]), call("fold", vec![var("ys"), lit(0), add])), var("k"))),
    ];
    assert_eq!(value(higher_order(), body), EvalValue::Int(42 + 30 + 100));
}

#[test]
fn edit_capture_mutates_the_caller_counter_across_calls() {
    let body = vec![
        var_("count", lit(0)),
        let_("inc", mutate("count", BinOp::Add, 1)),
        run_stmt(call("inc", Vec::new())),
        run_stmt(call("inc", Vec::new())),
        run_stmt(call("repeat", vec![lit(3), var("inc")])),
        assign("count", bin(BinOp::Add, var("count"), lit(10))),
        run_stmt(call("inc", Vec::new())),
        // A closure literal passed straight to a call writes back too.
        run_stmt(call("repeat", vec![lit(2), mutate("count", BinOp::Mul, 2)])),
        ret(var("count")),
    ];
    assert_eq!(value(vec![repeat()], body.clone()), EvalValue::Int((2 + 3 + 10 + 1) * 4));
    // Every call and statement spends fuel: a tiny budget traps deterministically.
    assert_eq!(run(vec![repeat()], body, 40), EvalOutcome::Fault(SalFault::FuelExhausted));
}

#[test]
fn escaping_closures_are_called_through_call_expr_and_locals() {
    let adder = closure(vec![param("x", int())], int(), vec![ret(bin(BinOp::Add, var("x"), var("k")))]);
    let make_adder = function("makeAdder", vec![param("k", int())], fn_ty(vec![int()], int(), false), vec![ret(adder)]);
    let tick = closure(Vec::new(), int(), vec![assign("n", bin(BinOp::Add, var("n"), lit(1))), ret(var("n"))]);
    let make_counter = function("makeCounter", Vec::new(), fn_ty(Vec::new(), int(), false), vec![var_("n", lit(0)), ret(tick)]);
    let items = || vec![make_adder.clone(), make_counter.clone()];
    assert_eq!(value(items(), vec![ret(call_expr(call("makeAdder", vec![lit(10)]), vec![lit(32)]))]), EvalValue::Int(42));
    assert_eq!(value(items(), vec![let_("add10", call("makeAdder", vec![lit(10)])), ret(call("add10", vec![lit(32)]))]), EvalValue::Int(42));
    // An escaped `edit` capture is private state; copying the closure copies that state.
    let counter = vec![
        let_("c", call("makeCounter", Vec::new())),
        let_("a", call("c", Vec::new())),
        let_("b", call_expr(var("c"), Vec::new())),
        let_("copy", var("c")),
        let_("d", call("copy", Vec::new())),
        let_("e", call("c", Vec::new())),
        ret(bin(BinOp::Add, bin(BinOp::Add, bin(BinOp::Mul, var("a"), lit(1000)), bin(BinOp::Mul, var("b"), lit(100))), bin(BinOp::Add, bin(BinOp::Mul, var("d"), lit(10)), var("e")))),
    ];
    assert_eq!(value(items(), counter), EvalValue::Int(1233));
}

#[test]
fn edit_parameters_and_nested_closures() {
    let bump = closure(vec![param_as(ParamMode::Edit, "c", int()), param("by", int())], TypeExpr::unit(), vec![assign("c", bin(BinOp::Add, var("c"), var("by")))]);
    let edit_n = |by| call_with("bump", vec![arg_as(ParamMode::Edit, var("n")), arg_as(ParamMode::Read, lit(by))]);
    let body = vec![var_("n", lit(1)), let_("bump", bump), run_stmt(edit_n(4)), run_stmt(edit_n(5)), ret(var("n"))];
    assert_eq!(value(Vec::new(), body), EvalValue::Int(10));
    // The inner closure's `edit` capture of `total` is an `edit` capture of the outer one.
    let add = closure(vec![param("y", int())], TypeExpr::unit(), vec![assign("total", bin(BinOp::Add, var("total"), var("y")))]);
    let twice = closure(vec![param("x", int())], TypeExpr::unit(), vec![let_("add", add), run_stmt(call("add", vec![var("x")])), run_stmt(call("add", vec![var("x")]))]);
    let body = vec![var_("total", lit(0)), let_("addTwice", twice), run_stmt(call("addTwice", vec![lit(5)])), run_stmt(call("addTwice", vec![lit(1)])), ret(var("total"))];
    assert_eq!(value(Vec::new(), body), EvalValue::Int(12));
    // A closure returned from a closure keeps its value capture.
    let inner = closure(vec![param("b", int())], int(), vec![ret(bin(BinOp::Mul, var("a"), var("b")))]);
    let outer = closure(vec![param("a", int())], fn_ty(vec![int()], int(), false), vec![ret(inner)]);
    let body = vec![let_("outer", outer), ret(call_expr(call("outer", vec![lit(6)]), vec![lit(7)]))];
    assert_eq!(value(Vec::new(), body), EvalValue::Int(42));
}

#[test]
fn single_use_closures_trap_on_a_second_call() {
    let trap = EvalOutcome::Fault(SalFault::Runtime("single-use closure called twice".into()));
    let seven = closure(Vec::new(), int(), vec![ret(lit(7))]);
    let once = fn_ty(Vec::new(), int(), true);
    let call_f = || call("f", Vec::new());
    let one = vec![bind(false, "f", Some(once.clone()), seven.clone()), ret(call_f())];
    assert_eq!(run(Vec::new(), one, 10_000), EvalOutcome::Value(EvalValue::Int(7)));
    let two = vec![bind(false, "f", Some(once), seven), let_("a", call_f()), ret(bin(BinOp::Add, var("a"), call_f()))];
    assert_eq!(run(Vec::new(), two.clone(), 10_000), trap);
    assert_eq!(run(Vec::new(), two, 10_000), trap, "the trap is deterministic");
    // Capturing by `take` makes a closure single-use.
    let consume = function("consume", vec![param_as(ParamMode::Take, "v", int())], int(), vec![ret(var("v"))]);
    let g = closure(Vec::new(), int(), vec![ret(bin(BinOp::Add, call("consume", vec![var("token")]), lit(1)))]);
    let once_taken = vec![let_("token", lit(41)), let_("g", g.clone()), ret(call("g", Vec::new()))];
    assert_eq!(run(vec![consume.clone()], once_taken, 10_000), EvalOutcome::Value(EvalValue::Int(42)));
    let twice_taken = vec![let_("token", lit(41)), let_("g", g), let_("first", call("g", Vec::new())), ret(bin(BinOp::Add, var("first"), call("g", Vec::new())))];
    assert_eq!(run(vec![consume], twice_taken, 10_000), trap);
}

/// `Fn() returns Int`, optionally single-use.
fn thunk(once: bool) -> TypeExpr {
    fn_ty(Vec::new(), int(), once)
}

fn generic(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::Generic { name: name.into(), args }
}

/// `function() returns Int do x = x + 1 return x end`: an `edit` capture of `x`.
fn bump_x() -> Expr {
    closure(Vec::new(), int(), vec![assign("x", bin(BinOp::Add, var("x"), lit(1))), ret(var("x"))])
}

/// `make` returns its `bump_x` closure wrapped by `wrap` (so the closure escapes inside a
/// container); `victim` binds its own `x = 999` and calls the escaped closure through
/// `unwrap(held)()`. Both run from `entry` at the same call depth.
fn escape_case(holder: TypeExpr, wrap: Vec<Stmt>, unwrap: Expr) -> EvalValue {
    let mut make_body = vec![var_("x", lit(0)), let_("f", bump_x())];
    make_body.extend(wrap);
    let make = function("make", Vec::new(), holder.clone(), make_body);
    let victim_body = vec![
        bind(true, "x", Some(int()), lit(999)),
        let_("r", call_expr(unwrap, Vec::new())),
        ret(bin(BinOp::Add, bin(BinOp::Mul, var("x"), lit(10)), var("r"))),
    ];
    let victim = function("victim", vec![param("held", holder)], int(), victim_body);
    value(vec![make, victim], vec![let_("held", call("make", Vec::new())), ret(call("victim", vec![var("held")]))])
}

#[test]
fn escaped_closures_in_containers_cannot_write_into_an_unrelated_frame() {
    // The victim keeps `x == 999`; the escaped closure counts its own private `x` from 0.
    let untouched = EvalValue::Int(999 * 10 + 1);
    let array = TypeExpr::Array { elem: Box::new(thunk(false)), size: 1 };
    let in_array = vec![ret(Expr::ArrayLit { elements: vec![var("f")], span: S, repeat: None })];
    assert_eq!(escape_case(array, in_array, call("arrayGet", vec![var("held"), lit(0)])), untouched);
    let list = generic("List", vec![thunk(false)]);
    let new_list = Expr::Call { callee: "listNew".into(), args: Vec::new(), span: S, type_args: vec![thunk(false)] };
    let in_list = vec![let_("l", new_list), run_stmt(call("listPush", vec![var("l"), var("f")])), ret(var("l"))];
    assert_eq!(escape_case(list, in_list, call("listGet", vec![var("held"), lit(0)])), untouched);
    let owned = generic("Own", vec![thunk(false)]);
    let in_own = vec![ret(call("own", vec![var("f")]))];
    assert_eq!(escape_case(owned, in_own, call("unbox", vec![var("held")])), untouched);
}

#[test]
fn a_closure_calling_an_edit_closure_argument_writes_back_to_the_creator() {
    let unit_fn = fn_ty(Vec::new(), TypeExpr::unit(), false);
    let calls_f = || run_stmt(call("f", Vec::new()));
    let twice = closure(vec![param("f", unit_fn)], TypeExpr::unit(), vec![calls_f(), calls_f()]);
    let body = vec![var_("x", lit(0)), let_("inc", mutate("x", BinOp::Add, 1)), let_("twice", twice), run_stmt(call("twice", vec![var("inc")])), ret(var("x"))];
    assert_eq!(value(Vec::new(), body), EvalValue::Int(2));
}

#[test]
fn a_closure_capturing_an_edit_closure_writes_back_to_the_creator() {
    let calls_inc = || run_stmt(call("inc", Vec::new()));
    let run_twice = closure(Vec::new(), TypeExpr::unit(), vec![calls_inc(), calls_inc()]);
    let body = vec![
        var_("x", lit(0)),
        let_("inc", mutate("x", BinOp::Add, 1)),
        let_("run", run_twice),
        run_stmt(call("run", Vec::new())),
        calls_inc(),
        // The captured `inc` sees the creator's current `x` (3), not its stale copy.
        run_stmt(call("run", Vec::new())),
        ret(var("x")),
    ];
    assert_eq!(value(Vec::new(), body), EvalValue::Int(5));
}

#[test]
fn single_use_state_is_shared_by_every_copy_of_a_closure() {
    let trap = EvalOutcome::Fault(SalFault::Runtime("single-use closure called twice".into()));
    let seven = || closure(Vec::new(), int(), vec![ret(lit(7))]);
    let held = TypeExpr::Array { elem: Box::new(thunk(true)), size: 1 };
    let first = || call_expr(call("arrayGet", vec![var("arr"), lit(0)]), Vec::new());
    let stored = || bind(false, "arr", Some(held.clone()), Expr::ArrayLit { elements: vec![seven()], span: S, repeat: None });
    assert_eq!(run(Vec::new(), vec![stored(), ret(first())], 10_000), EvalOutcome::Value(EvalValue::Int(7)));
    let twice = vec![stored(), let_("a", first()), ret(bin(BinOp::Add, var("a"), first()))];
    assert_eq!(run(Vec::new(), twice.clone(), 10_000), trap);
    assert_eq!(run(Vec::new(), twice, 10_000), trap, "the trap is deterministic");
    // A copy made before the first call shares the single use.
    let copied = vec![bind(false, "f", Some(thunk(true)), seven()), let_("g", var("f")), let_("a", call("f", Vec::new())), ret(bin(BinOp::Add, var("a"), call("g", Vec::new())))];
    assert_eq!(run(Vec::new(), copied, 10_000), trap);
}

#[test]
fn stale_copies_of_uncalled_closures_never_overwrite_fresh_values() {
    let unit_fn = || fn_ty(Vec::new(), TypeExpr::unit(), false);
    let calls = |name: &str| run_stmt(call(name, Vec::new()));
    let branch = |cond: Expr, then_body: Vec<Stmt>, else_body: Vec<Stmt>| Stmt::If { cond, then_body, else_body, span: S };
    // `step` captures `reset` but never calls it: `reset`'s copy of `x` is stale.
    let reset = closure(Vec::new(), TypeExpr::unit(), vec![assign("x", lit(0))]);
    let step = closure(Vec::new(), TypeExpr::unit(), vec![assign("x", bin(BinOp::Add, var("x"), lit(1))), branch(Expr::BoolLit(false, S), vec![calls("reset")], Vec::new())]);
    let body = vec![var_("x", lit(5)), let_("reset", reset), let_("step", step), calls("step"), ret(var("x"))];
    assert_eq!(value(Vec::new(), body), EvalValue::Int(6));
    // Only the called one of two captured closures writes back, whatever their name order.
    let run_one = closure(Vec::new(), TypeExpr::unit(), vec![branch(Expr::BoolLit(true, S), vec![calls("inc")], vec![calls("dec")])]);
    let setup = || vec![var_("x", lit(0)), let_("inc", mutate("x", BinOp::Add, 1)), let_("dec", mutate("x", BinOp::Sub, 1))];
    let mut body = setup();
    body.extend([let_("run", run_one), calls("run"), ret(var("x"))]);
    assert_eq!(value(Vec::new(), body), EvalValue::Int(1));
    // The same holds for closures passed as arguments to a function that calls only one.
    let first = function("first", vec![param("f", unit_fn()), param("g", unit_fn())], TypeExpr::unit(), vec![calls("f")]);
    let mut body = setup();
    body.extend([run_stmt(call("first", vec![var("inc"), var("dec")])), ret(var("x"))]);
    assert_eq!(value(vec![first], body), EvalValue::Int(1));
}

/// SEAM-5: `h.cb(x)` through a record's `Fn`-typed field evaluates exactly like `(h.cb)(x)`: for a
/// local receiver, a call-result receiver, and a stateful escaped counter stored in a field.
#[test]
fn record_fn_field_method_calls_evaluate_like_field_indirect_calls() {
    let record = |name: &str, field: &str, ty: TypeExpr| {
        let fields = vec![Field { name: field.into(), ty, is_private: false, is_ghost: false, span: S }];
        Item::Record(RecordDecl { name: name.into(), is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None, type_params: Vec::new(), fields, invariants: Vec::new(), namespace: Vec::new(), visibility: Visibility::Public, span: S })
    };
    let named = |name: &str, expr: Expr| CallArg { mode: ParamMode::Read, name: Some(name.into()), expr, span: S };
    let adder = closure(vec![param("x", int())], int(), vec![ret(bin(BinOp::Add, var("x"), var("k")))]);
    let make_handler = function("mkHandler", vec![param("k", int())], TypeExpr::named("Handler"), vec![ret(call_with("Handler", vec![named("cb", adder)]))]);
    let tick = closure(Vec::new(), int(), vec![assign("n", bin(BinOp::Add, var("n"), lit(1))), ret(var("n"))]);
    let make_counter = function("mkCounter", Vec::new(), TypeExpr::named("Counter"), vec![var_("n", lit(0)), ret(call_with("Counter", vec![named("tick", tick)]))]);
    let items = || {
        let (handler, counter) = (record("Handler", "cb", fn_ty(vec![int()], int(), false)), record("Counter", "tick", fn_ty(Vec::new(), int(), false)));
        vec![handler, counter, make_handler.clone(), make_counter.clone()]
    };
    let call_field = |via_method: bool, recv: Expr, field: &str, args: Vec<Expr>| {
        let args: Vec<CallArg> = args.into_iter().map(|e| arg_as(ParamMode::Read, e)).collect();
        if via_method {
            return Expr::MethodCall { receiver: Box::new(recv), method: field.into(), args, span: S };
        }
        Expr::CallExpr { callee: Box::new(Expr::FieldAccess { base: Box::new(recv), field: field.into(), span: S }), args, span: S }
    };
    for via_method in [true, false] {
        let local = vec![let_("h", call("mkHandler", vec![lit(5)])), ret(call_field(via_method, var("h"), "cb", vec![lit(37)]))];
        assert_eq!(value(items(), local), EvalValue::Int(42), "local receiver, via_method = {via_method}");
        let temp = vec![ret(call_field(via_method, call("mkHandler", vec![lit(5)]), "cb", vec![lit(37)]))];
        assert_eq!(value(items(), temp), EvalValue::Int(42), "call-result receiver, via_method = {via_method}");
        let tick = || call_field(via_method, var("c"), "tick", Vec::new());
        let twice = vec![let_("c", call("mkCounter", Vec::new())), let_("a", tick()), let_("b", tick()), ret(bin(BinOp::Add, bin(BinOp::Mul, var("a"), lit(10)), var("b")))];
        assert_eq!(value(items(), twice), EvalValue::Int(12), "stateful field closure, via_method = {via_method}");
    }
}
