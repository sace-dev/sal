//! Phase 1.1.3: closure capture inference (`read` / `edit` / `take`), `Fn` / `FnOnce` calls,
//! linear `must` captures and closure anti-aliasing (`proofs/SAL/Phase1/ClosuresModel.lean`).
//! Every module is built as an AST directly, independent of the parser.

use sal_core::ast::{
    BinOp, CallArg, EffectSet, Expr, Field, FnDecl, FnParamType, FnSig, Item, Module, Param, ParamMode, RecordDecl,
    Span, Stmt, TypeExpr, Visibility,
};
use sal_core::check_module;

const SP: Span = Span::new(1, 1);
const READ: ParamMode = ParamMode::Read;
const EDIT: ParamMode = ParamMode::Edit;
const TAKE: ParamMode = ParamMode::Take;

fn ty(name: &str) -> TypeExpr { TypeExpr::named(name) }
fn effects(names: &[&str]) -> EffectSet { EffectSet { effects: names.iter().map(|s| (*s).to_string()).collect() } }

fn fn_ty(params: &[(ParamMode, TypeExpr)], ret: TypeExpr, effs: &[&str], once: bool) -> TypeExpr {
    let params = params.iter().map(|(mode, ty)| FnParamType { mode: *mode, ty: ty.clone() }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(effects(effs)), once }
}

fn var(name: &str) -> Expr { Expr::Var(name.to_string(), SP) }
fn int(n: i128) -> Expr { Expr::IntLit(n, SP) }
fn add(lhs: Expr, rhs: Expr) -> Expr { Expr::Binary { op: BinOp::Add, lhs: Box::new(lhs), rhs: Box::new(rhs), span: SP } }
fn arg(mode: ParamMode, expr: Expr) -> CallArg { CallArg { mode, name: None, expr, span: SP } }
fn call(callee: &str, args: Vec<CallArg>) -> Expr { Expr::Call { callee: callee.to_string(), args, span: SP, type_args: Vec::new() } }
fn call_expr(callee: Expr, args: Vec<CallArg>) -> Expr { Expr::CallExpr { callee: Box::new(callee), args, span: SP } }
fn param(mode: ParamMode, name: &str, ty: TypeExpr) -> Param { Param { mode, name: name.to_string(), ty, span: SP } }
fn closure(params: Vec<Param>, ret: TypeExpr, effs: &[&str], body: Vec<Stmt>) -> Expr { Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(effects(effs)), body, span: SP } }
fn let_(mutable: bool, name: &str, ty: Option<TypeExpr>, value: Expr) -> Stmt { Stmt::Let { mutable, name: name.to_string(), ty, value, span: SP } }
fn assign(target: Expr, value: Expr) -> Stmt { Stmt::Assign { target, value, span: SP } }
fn ret(value: Option<Expr>) -> Stmt { Stmt::Return { value, span: SP } }
fn run(expr: Expr) -> Stmt { Stmt::Expr { expr, span: SP } }

fn sig(name: &str, params: Vec<Param>, ret: TypeExpr, effs: &[&str]) -> FnSig {
    FnSig {
        name: name.to_string(),
        type_params: Vec::new(),
        params,
        ret,
        effects: effects(effs),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    }
}

fn func(sig: FnSig, body: Vec<Stmt>) -> Item { Item::Fn(FnDecl { sig, contracts: Vec::new(), body }) }

/// `must record Token { id: Int }`, `consume(take Token)`, `bump(edit Int)` and an `io` sink
/// (bodied stubs: `consume` discharges its token by recursing, never run by these checker tests).
fn prelude() -> Vec<Item> {
    vec![
        Item::Record(RecordDecl {
            name: "Token".to_string(),
            is_must: true,
            type_params: Vec::new(),
            fields: vec![Field { name: "id".to_string(), ty: ty("Int"), span: SP }],
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span: SP,
        }),
        func(sig("consume", vec![param(TAKE, "t", ty("Token"))], TypeExpr::unit(), &[]), vec![run(call("consume", vec![arg(TAKE, var("t"))])), ret(None)]),
        func(sig("bump", vec![param(EDIT, "v", ty("Int"))], TypeExpr::unit(), &[]), vec![assign(var("v"), add(var("v"), int(1))), ret(None)]),
        func(sig("emit", vec![param(READ, "v", ty("Int"))], TypeExpr::unit(), &["io"]), vec![ret(None)]),
    ]
}

fn messages(items: Vec<Item>) -> Vec<String> {
    match check_module(&Module { items }) {
        Ok(()) => Vec::new(),
        Err(e) => e.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

fn with_prelude(item: Item) -> Vec<Item> {
    let mut items = prelude();
    items.push(item);
    items
}

fn assert_ok(item: Item) {
    let found = messages(with_prelude(item));
    assert!(found.is_empty(), "expected no diagnostics, got {found:?}");
}

fn assert_err(item: Item, needle: &str) {
    let found = messages(with_prelude(item));
    assert!(found.iter().any(|m| m.contains(needle)), "expected `{needle}` in {found:?}");
}

/// `let c = function() returns Unit do consume(take t) end` inside `f(take t: Token)`.
fn take_token_closure() -> Stmt {
    let body = vec![run(call("consume", vec![arg(TAKE, var("t"))]))];
    let_(false, "c", None, closure(Vec::new(), TypeExpr::unit(), &[], body))
}

fn takes_token(body: Vec<Stmt>) -> Item { func(sig("f", vec![param(TAKE, "t", ty("Token"))], TypeExpr::unit(), &[]), body) }
fn inc_closure(target: &str) -> Expr { closure(Vec::new(), TypeExpr::unit(), &[], vec![assign(var(target), add(var(target), int(1)))]) }

#[test]
fn read_capture_is_a_reusable_fn() {
    let c = closure(Vec::new(), ty("Int"), &[], vec![ret(Some(add(var("x"), int(1))))]);
    let declared = fn_ty(&[], ty("Int"), &[], false);
    let body = vec![let_(false, "c", Some(declared), c), run(call("c", Vec::new())), ret(Some(call("c", Vec::new())))];
    assert_ok(func(sig("f", vec![param(READ, "x", ty("Int"))], ty("Int"), &[]), body));
}

#[test]
fn edit_capture_mutates_a_mutable_local() {
    let body = vec![
        let_(true, "n", None, int(0)),
        let_(false, "inc", None, inc_closure("n")),
        run(call("inc", Vec::new())),
        run(call("inc", Vec::new())),
        ret(Some(var("n"))),
    ];
    assert_ok(func(sig("f", Vec::new(), ty("Int"), &[]), body));
}

#[test]
fn inline_edit_capture_is_accepted() {
    let body = vec![let_(true, "n", None, int(0)), run(call_expr(inc_closure("n"), Vec::new())), ret(Some(var("n")))];
    assert_ok(func(sig("f", Vec::new(), ty("Int"), &[]), body));
}

#[test]
fn edit_capture_of_immutable_bindings_is_rejected() {
    let assign_param = vec![run(call_expr(inc_closure("x"), Vec::new()))];
    assert_err(
        func(sig("f", vec![param(READ, "x", ty("Int"))], TypeExpr::unit(), &[]), assign_param),
        "cannot capture immutable binding `x` by `edit`",
    );
    let bump = closure(Vec::new(), TypeExpr::unit(), &[], vec![run(call("bump", vec![arg(EDIT, var("n"))]))]);
    let edit_let = vec![let_(false, "n", None, int(0)), run(call_expr(bump, Vec::new()))];
    assert_err(func(sig("g", Vec::new(), TypeExpr::unit(), &[]), edit_let), "cannot capture immutable binding `n` by `edit`");
}

#[test]
fn must_capture_moves_the_outer_binding() {
    let body = vec![take_token_closure(), run(call("consume", vec![arg(TAKE, var("t"))])), run(call("c", Vec::new()))];
    assert_err(takes_token(body), "use of moved value `t`");
}

#[test]
fn fn_once_called_exactly_once_is_accepted() {
    assert_ok(takes_token(vec![take_token_closure(), run(call("c", Vec::new()))]));
}

#[test]
fn fn_once_called_twice_is_rejected() {
    let body = vec![take_token_closure(), run(call("c", Vec::new())), run(call("c", Vec::new()))];
    assert_err(takes_token(body), "use of moved value `c`");
}

#[test]
fn fn_once_dropped_unused_is_rejected() {
    assert_err(takes_token(vec![take_token_closure(), ret(None)]), "linear `must` value `c:");
}

#[test]
fn fn_once_moves_through_take_parameters() {
    let once = fn_ty(&[], TypeExpr::unit(), &[], true);
    let callee = |name: &str, mode: ParamMode, calls: usize| {
        let body = (0..calls).map(|_| run(call("cb", Vec::new()))).collect();
        func(sig(name, vec![param(mode, "cb", once.clone())], TypeExpr::unit(), &[]), body)
    };
    let caller = takes_token(vec![take_token_closure(), run(call("callOnce", vec![arg(TAKE, var("c"))]))]);
    let mut items = prelude();
    items.extend([callee("callOnce", TAKE, 1), caller]);
    let found = messages(items);
    assert!(found.is_empty(), "{found:?}");
    assert_err(callee("callTwice", TAKE, 2), "use of moved value `cb`");
    assert_err(callee("callBorrowed", READ, 1), "cannot call single-use `cb: FnOnce() returns Unit` through a borrowed binding");
}

#[test]
fn must_capture_infers_fn_once_type() {
    let Stmt::Let { value, .. } = take_token_closure() else { unreachable!() };
    let typed = let_(false, "c", Some(fn_ty(&[], TypeExpr::unit(), &[], false)), value);
    assert_err(takes_token(vec![typed, run(call("c", Vec::new()))]), "type mismatch in `let c`");
}

#[test]
fn inline_fn_once_call_consumes_its_capture() {
    let body = vec![run(call_expr(closure(Vec::new(), TypeExpr::unit(), &[], vec![run(call("consume", vec![arg(TAKE, var("t"))]))]), Vec::new()))];
    assert_ok(takes_token(body));
}

#[test]
fn capture_rules_reject_moved_and_borrowed_must_values() {
    let consume_t = || closure(Vec::new(), TypeExpr::unit(), &[], vec![run(call("consume", vec![arg(TAKE, var("t"))]))]);
    let moved = vec![run(call("consume", vec![arg(TAKE, var("t"))])), run(call_expr(consume_t(), Vec::new()))];
    assert_err(takes_token(moved), "closure captures moved value `t`");
    let borrowed = func(sig("g", vec![param(READ, "t", ty("Token"))], TypeExpr::unit(), &[]), vec![run(call_expr(consume_t(), Vec::new()))]);
    assert_err(borrowed, "cannot capture borrowed linear `must` value `t: Token` by `take`");
}

#[test]
fn edit_capture_aliased_in_the_same_call_is_rejected() {
    let cb = fn_ty(&[], TypeExpr::unit(), &[], false);
    let apply = func(sig("apply", vec![param(READ, "cb", cb.clone()), param(EDIT, "v", ty("Int"))], TypeExpr::unit(), &[]), vec![ret(None)]);
    let observe = func(sig("observe", vec![param(READ, "v", ty("Int")), param(READ, "cb", cb)], TypeExpr::unit(), &[]), vec![ret(None)]);
    let case = |name: &str, call: Expr| {
        let mut items = prelude();
        items.extend([apply.clone(), observe.clone()]);
        items.push(func(sig(name, Vec::new(), TypeExpr::unit(), &[]), vec![let_(true, "n", None, int(0)), run(call)]));
        messages(items)
    };
    let with_edit = case("f", call("apply", vec![arg(READ, inc_closure("n")), arg(EDIT, var("n"))]));
    assert!(with_edit.iter().any(|m| m.contains("MVS aliasing violation")), "{with_edit:?}");
    let with_read = case("g", call("observe", vec![arg(READ, var("n")), arg(READ, inc_closure("n"))]));
    assert!(with_read.iter().any(|m| m.contains("MVS aliasing violation")), "{with_read:?}");
    let reader = closure(Vec::new(), TypeExpr::unit(), &[], vec![run(add(var("n"), int(1)))]);
    let shared = case("h", call("observe", vec![arg(READ, var("n")), arg(READ, reader)]));
    assert!(!shared.iter().any(|m| m.contains("MVS aliasing violation")), "{shared:?}");
}

#[test]
fn call_expr_checks_arity_modes_and_types() {
    let succ = || closure(vec![param(READ, "a", ty("Int"))], ty("Int"), &[], vec![ret(Some(add(var("a"), int(1))))]);
    let returns = |args: Vec<CallArg>| func(sig("f", Vec::new(), ty("Int"), &[]), vec![ret(Some(call_expr(succ(), args)))]);
    assert_ok(returns(vec![arg(READ, int(41))]));
    assert_err(returns(vec![arg(READ, int(1)), arg(READ, int(2))]), "expects 1 argument(s), got 2");
    assert_err(returns(vec![arg(READ, Expr::BoolLit(true, SP))]), "expects `Int`, got `Bool`");
    let edit_succ = closure(vec![param(EDIT, "a", ty("Int"))], TypeExpr::unit(), &[], Vec::new());
    let body = vec![let_(true, "n", None, int(0)), run(call_expr(edit_succ, vec![arg(READ, var("n"))]))];
    assert_err(func(sig("g", Vec::new(), TypeExpr::unit(), &[]), body), "expects mode `edit`");
    let not_fn = vec![run(call_expr(int(3), Vec::new()))];
    assert_err(func(sig("h", Vec::new(), TypeExpr::unit(), &[]), not_fn), "cannot call a value of non-function type `Int`");
}

#[test]
fn closure_bodies_respect_return_effects_and_secrets() {
    let missing = closure(Vec::new(), ty("Int"), &[], Vec::new());
    let body = vec![run(call_expr(missing, Vec::new()))];
    assert_err(func(sig("f", Vec::new(), TypeExpr::unit(), &[]), body), "closure returns `Int` but not all control-flow paths");
    let noisy = closure(Vec::new(), TypeExpr::unit(), &[], vec![run(call("emit", vec![arg(READ, int(1))]))]);
    assert_err(func(sig("g", Vec::new(), TypeExpr::unit(), &[]), vec![run(call_expr(noisy, Vec::new()))]), "effect violation");
    let io = closure(Vec::new(), TypeExpr::unit(), &["io"], Vec::new());
    assert_err(func(sig("h", Vec::new(), TypeExpr::unit(), &[]), vec![run(call_expr(io, Vec::new()))]), "effect violation");
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ty("Int")] };
    let sink = closure(vec![param(READ, "v", secret.clone())], TypeExpr::unit(), &["io"], Vec::new());
    let leak = vec![run(call_expr(sink, vec![arg(READ, var("s"))]))];
    assert_err(func(sig("k", vec![param(READ, "s", secret)], TypeExpr::unit(), &["io"]), leak), "information-flow violation");
}

#[test]
fn nested_closures_capture_through_their_parents() {
    let inner = closure(Vec::new(), ty("Int"), &[], vec![ret(Some(var("x")))]);
    let outer = closure(Vec::new(), ty("Int"), &[], vec![ret(Some(call_expr(inner, Vec::new())))]);
    let body = vec![ret(Some(call_expr(outer, Vec::new())))];
    assert_ok(func(sig("f", vec![param(READ, "x", ty("Int"))], ty("Int"), &[]), body));
}

#[test]
fn fn_values_widen_to_wider_effects_and_fn_once_only() {
    let unit = || closure(Vec::new(), TypeExpr::unit(), &[], Vec::new());
    let run_io = func(sig("runIo", vec![param(READ, "cb", fn_ty(&[], TypeExpr::unit(), &["io"], true))], TypeExpr::unit(), &["io"]), vec![ret(None)]);
    let run_pure = func(sig("runPure", vec![param(READ, "cb", fn_ty(&[], TypeExpr::unit(), &[], false))], TypeExpr::unit(), &[]), vec![ret(None)]);
    let case = |f: Item| {
        let mut items = prelude();
        items.extend([run_io.clone(), run_pure.clone(), f]);
        messages(items)
    };
    let widened = case(func(sig("f", Vec::new(), TypeExpr::unit(), &["io"]), vec![run(call("runIo", vec![arg(READ, unit())]))]));
    assert!(widened.is_empty(), "{widened:?}");
    let io = closure(Vec::new(), TypeExpr::unit(), &["io"], Vec::new());
    let narrowed = case(func(sig("g", Vec::new(), TypeExpr::unit(), &[]), vec![run(call("runPure", vec![arg(READ, io)]))]));
    assert!(narrowed.iter().any(|m| m.contains("argument `cb` to `runPure` expects")), "{narrowed:?}");
}

#[test]
fn namespaced_closure_bodies_resolve_with_shadowed_params() {
    let in_geo = |mut s: FnSig| {
        s.namespace = vec!["geo".to_string()];
        s
    };
    let helper = func(in_geo(sig("helper", Vec::new(), ty("Int"), &[])), vec![ret(Some(int(7)))]);
    let calls_helper = closure(Vec::new(), ty("Int"), &[], vec![ret(Some(call("helper", Vec::new())))]);
    let shadows = closure(vec![param(READ, "helper", ty("Int"))], ty("Int"), &[], vec![ret(Some(var("helper")))]);
    let sum = add(call_expr(calls_helper, Vec::new()), call_expr(shadows, vec![arg(READ, int(1))]));
    let outer = func(in_geo(sig("outer", Vec::new(), ty("Int"), &[])), vec![ret(Some(sum))]);
    // A non-function local named like a namespaced function still lets the call reach it.
    let local_shadow = vec![let_(false, "helper", None, int(2)), ret(Some(add(call("helper", Vec::new()), var("helper"))))];
    let shadowed = func(in_geo(sig("shadowed", Vec::new(), ty("Int"), &[])), local_shadow);
    let found = messages(vec![helper, outer, shadowed]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn private_types_cannot_leak_through_fn_signatures() {
    let key = Item::Record(RecordDecl {
        name: "Key".to_string(),
        is_must: false,
        type_params: Vec::new(),
        fields: vec![Field { name: "id".to_string(), ty: ty("Int"), span: SP }],
        namespace: vec!["vault".to_string()],
        visibility: Visibility::Private,
        span: SP,
    });
    let mut open = sig("open", vec![param(READ, "cb", fn_ty(&[(READ, ty("Key"))], TypeExpr::unit(), &[], false))], TypeExpr::unit(), &[]);
    open.namespace = vec!["vault".to_string()];
    let found = messages(vec![key, Item::ExternFn(open)]);
    assert!(found.iter().any(|m| m.contains("exposes private type `vault::Key`")), "{found:?}");
}

/// P2-4: array literal elements are consuming sinks, exactly like constructor fields.
#[test]
fn array_literals_consume_linear_rvalues() {
    let once_arr = TypeExpr::Array { elem: Box::new(fn_ty(&[], TypeExpr::unit(), &[], true)), size: 1 };
    let consume_t = closure(Vec::new(), TypeExpr::unit(), &[], vec![ret(Some(call("consume", vec![arg(TAKE, var("t"))])))]);
    let packed = vec![ret(Some(Expr::ArrayLit { elements: vec![consume_t], span: SP, repeat: None }))];
    assert_ok(func(sig("pack", vec![param(TAKE, "t", ty("Token"))], once_arr, &[]), packed));
    let tokens = TypeExpr::Array { elem: Box::new(ty("Token")), size: 1 };
    let fresh = vec![ret(Some(Expr::ArrayLit { elements: vec![call("Token", vec![arg(READ, int(1))])], span: SP, repeat: None }))];
    assert_ok(func(sig("mint", Vec::new(), tokens, &[]), fresh));
}

/// P1-3: every value-flow position uses `Fn` -> `FnOnce` and effect-subset subtyping.
#[test]
fn fn_subtyping_applies_at_let_assign_return_and_branch_joins() {
    let one = |effs: &[&str]| closure(Vec::new(), ty("Int"), effs, vec![ret(Some(int(1)))]);
    let (pure_ty, io_ty, once_ty) = (fn_ty(&[], ty("Int"), &[], false), fn_ty(&[], ty("Int"), &["io"], false), fn_ty(&[], ty("Int"), &[], true));
    let widen = vec![let_(false, "g", None, one(&[])), let_(false, "f", Some(once_ty), var("g")), ret(Some(call("f", Vec::new())))];
    assert_ok(func(sig("widen", Vec::new(), ty("Int"), &[]), widen));
    let effects_up = vec![let_(false, "h", Some(io_ty.clone()), one(&[])), ret(Some(call("h", Vec::new())))];
    assert_ok(func(sig("effectsUp", Vec::new(), ty("Int"), &["io"]), effects_up));
    assert_err(func(sig("leakIo", Vec::new(), pure_ty.clone(), &["io"]), vec![ret(Some(one(&["io"])))]), "return type mismatch");
    let reassign = vec![let_(true, "p", Some(pure_ty), one(&[])), assign(var("p"), one(&["io"])), ret(None)];
    assert_err(func(sig("narrow", Vec::new(), TypeExpr::unit(), &["io"]), reassign), "cannot assign `Fn() returns Int effects");
    let pick = |a: &[&str], b: &[&str]| Expr::If {
        cond: Box::new(var("c")),
        then_body: vec![run(one(a))],
        else_body: vec![run(one(b))],
        span: SP,
    };
    for (a, b) in [(&[][..], &["io"][..]), (&["io"][..], &[][..])] {
        let body = vec![let_(false, "k", Some(io_ty.clone()), pick(a, b)), ret(Some(call("k", Vec::new())))];
        assert_ok(func(sig("join", vec![param(READ, "c", ty("Bool"))], ty("Int"), &["io"]), body));
    }
}

/// P0-4: a `let`-bound `edit`-capturing closure holds its captures exclusively while live.
#[test]
fn let_bound_edit_closures_hold_their_captures_exclusively() {
    let cb = fn_ty(&[], TypeExpr::unit(), &[], false);
    let ho = func(sig("ho", vec![param(READ, "cb", cb.clone()), param(READ, "v", ty("Int"))], TypeExpr::unit(), &[]), vec![ret(None)]);
    let two = func(sig("two", vec![param(READ, "a", cb.clone()), param(READ, "b", cb)], TypeExpr::unit(), &[]), vec![ret(None)]);
    let case = |body: Vec<Stmt>| {
        let mut stmts = vec![let_(true, "n", None, int(0))];
        stmts.extend(body);
        let mut items = prelude();
        items.extend([ho.clone(), two.clone(), func(sig("f", Vec::new(), TypeExpr::unit(), &[]), stmts)]);
        messages(items)
    };
    let with_f = |more: Vec<Stmt>| [vec![let_(false, "f", None, inc_closure("n"))], more].concat();
    let has = |found: &[String], needle: &str| found.iter().any(|m| m.contains(needle));
    let ho_f_n = case(with_f(vec![run(call("ho", vec![arg(READ, var("f")), arg(READ, var("n"))]))]));
    assert!(has(&ho_f_n, "`n` cannot be passed as `read` while exclusively borrowed via `edit`"), "{ho_f_n:?}");
    let two_f_f = case(with_f(vec![run(call("two", vec![arg(READ, var("f")), arg(READ, var("f"))]))]));
    assert!(has(&two_f_f, "MVS aliasing violation"), "{two_f_f:?}");
    let nested = closure(Vec::new(), TypeExpr::unit(), &[], vec![run(call("two", vec![arg(READ, var("f")), arg(READ, var("f"))]))]);
    let in_child = case(with_f(vec![run(call_expr(nested, Vec::new()))]));
    assert!(has(&in_child, "MVS aliasing violation"), "{in_child:?}");
    let reader = closure(Vec::new(), ty("Int"), &[], vec![ret(Some(var("n")))]);
    let shared = case(with_f(vec![let_(false, "g", None, reader)]));
    assert!(has(&shared, "cannot capture `n` by `read` while closure `f` holds an `edit` capture"), "{shared:?}");
    let clean = case(with_f(vec![run(call("f", Vec::new())), run(call("ho", vec![arg(READ, var("f")), arg(READ, int(1))]))]));
    assert!(clean.is_empty(), "{clean:?}");

    // `g(n)` / `g(edit n)` while `g` edit-captures `n`: the call itself mutates `n`.
    for mode in [READ, EDIT] {
        let add_v = closure(vec![param(mode, "v", ty("Int"))], TypeExpr::unit(), &[], vec![assign(var("n"), add(var("n"), int(1)))]);
        let found = case(vec![let_(false, "g", None, add_v), run(call("g", vec![arg(mode, var("n"))]))]);
        assert!(has(&found, "MVS aliasing violation") || has(&found, "while closure `g` captures it"), "{found:?}");
        assert!(has(&found, "MVS aliasing violation") || mode == EDIT, "{found:?}");
    }
}

/// P0-5: secrets cannot leave a closure through an `edit` capture or a local sink.
#[test]
fn closures_cannot_exfiltrate_secrets_through_edit_captures_or_local_sinks() {
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ty("Int")] };
    let extract = func(sig("extract", vec![param(READ, "v", secret.clone())], ty("Int"), &[]), vec![ret(Some(int(0)))]);
    let check = |body: Vec<Stmt>| {
        let mut items = prelude();
        items.extend([extract.clone(), func(sig("f", vec![param(READ, "s", secret.clone())], TypeExpr::unit(), &["io"]), body)]);
        messages(items)
    };
    let in_closure = |stmts: Vec<Stmt>| run(call_expr(closure(Vec::new(), TypeExpr::unit(), &["io"], stmts), Vec::new()));
    let reveal = || call("extract", vec![arg(READ, var("s"))]);
    let found = check(vec![let_(true, "out", None, int(0)), in_closure(vec![assign(var("out"), reveal())])]);
    assert!(found.iter().any(|m| m.contains("closure writes secret `s` into captured outer binding `out`")), "{found:?}");
    let sink = closure(vec![param(READ, "v", ty("Int"))], TypeExpr::unit(), &["io"], vec![run(call("emit", vec![arg(READ, var("v"))]))]);
    let found = check(vec![let_(false, "sink", None, sink), in_closure(vec![run(call("sink", vec![arg(READ, reveal())]))])]);
    assert!(found.iter().any(|m| m.contains("closure passes secret `s` into sink `sink`")), "{found:?}");
    let nested = closure(Vec::new(), TypeExpr::unit(), &["io"], vec![run(call("emit", vec![arg(READ, var("d"))]))]);
    let found = check(vec![in_closure(vec![let_(false, "d", None, reveal()), run(call_expr(nested, Vec::new()))])]);
    assert!(found.iter().any(|m| m.contains("closure passes secret `d` into sink `emit`")), "derived taint reaches nested closures: {found:?}");
}

const FIELD_CALLS: &str = "record Handler\n  n: Int\n  cb: Fn(Int) returns Int\n  noisy: Fn(Int) returns Unit effects [io]\nend\n\nrecord Boxed<a>\n  value: a\n  map: Fn(a) returns a\nend\n\nmust record Ticket\n  once: FnOnce() returns Int\nend\n";

/// SEAM-5: `h.cb(x)` through a (generic) record's `Fn`-typed field parses as a method call and
/// checks exactly like `(h.cb)(x)`: arity, argument types, effects and the `FnOnce` field path.
#[test]
fn record_fn_field_method_calls_check_like_field_indirect_calls() {
    let check = |params: &str, body: &str, shape: &str| {
        let src = format!("{FIELD_CALLS}\nfunction probe({params}) returns Int\ndo\n  {body}\nend\n");
        let module = sal_core::parse_module(&src).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        assert!(format!("{:?}", module.items).contains(shape), "`{body}` is not a {shape}");
        messages(module.items)
    };
    let both = |params: &str, method: &str, indirect: &str, needle: &str| {
        let (via_method, via_field) = (check(params, method, "MethodCall"), check(params, indirect, "CallExpr"));
        assert_eq!(via_method, via_field, "`{method}` vs `{indirect}`");
        let matched = if needle.is_empty() { via_method.is_empty() } else { via_method.iter().any(|m| m.contains(needle)) };
        assert!(matched, "`{method}` expected `{needle}`, got {via_method:?}");
    };
    both("h: Handler", "return h.cb(37)", "return (h.cb)(37)", "");
    both("b: Boxed<Int>", "return b.map(b.value)", "return (b.map)(b.value)", "");
    both("h: Handler", "return h.cb(1, 2)", "return (h.cb)(1, 2)", "expects 1 argument(s), got 2");
    both("h: Handler", "return h.cb(true)", "return (h.cb)(true)", "expects `Int`, got `Bool`");
    both("h: Handler", "let u = h.noisy(1)\n  return 0", "let u = (h.noisy)(1)\n  return 0", "effect violation");
    both("t: Ticket", "return t.once()", "return (t.once)()", "cannot call single-use `FnOnce() returns Int` through a field path");
    let plain = check("h: Handler", "return h.n(1)", "MethodCall");
    assert!(plain.iter().any(|m| m.contains("cannot call method `n` on type `Handler`")), "{plain:?}");
}
