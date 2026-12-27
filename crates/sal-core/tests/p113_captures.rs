//! Phase 1.1.3: closure capture inference (`read` / `edit` / `take`), `Fn` / `FnOnce` calls,
//! linear `must` captures and closure anti-aliasing (`proofs/SAL/Phase1/ClosuresModel.lean`).
//! Every module is built as an AST directly, independent of the parser.

mod common;

use common::ast;
use sal_core::ast::{
    BinOp, CallArg, Expr, Field, FnParamType, FnSig, Item, ParamMode, RecordDecl, Stmt, TypeExpr, Visibility,
};
use sal_core::checker::effects_from;

fn fn_ty(params: &[(ParamMode, TypeExpr)], ret: TypeExpr, effs: &[&str], once: bool) -> TypeExpr {
    let params = params.iter().map(|(mode, ty)| FnParamType { mode: *mode, name: None, ty: ty.clone() }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret), effects: Box::new(effects_from(effs)), once, contracts: Box::default() }
}

fn add(lhs: Expr, rhs: Expr) -> Expr { Expr::Binary { op: BinOp::Add, lhs: Box::new(lhs), rhs: Box::new(rhs), span: ast::SP } }
fn call(callee: &str, args: Vec<CallArg>) -> Expr { Expr::Call { callee: callee.to_string(), args, span: ast::SP, type_args: Vec::new() } }
fn assign(target: Expr, value: Expr) -> Stmt { Stmt::Assign { target, value, span: ast::SP } }

/// `must record Token { id: Int }`, `consume(take Token)`, `bump(edit Int)` and an `io` sink
/// (bodied stubs: `consume` discharges its token by recursing, never run by these checker tests).
fn prelude() -> Vec<Item> {
    vec![
        Item::Record(RecordDecl {
            name: "Token".to_string(),
            is_must: true, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
            type_params: Vec::new(),
            fields: vec![Field { name: "id".to_string(), ty: ast::ty("Int"), is_private: false, is_ghost: false, span: ast::SP }],
            invariants: Vec::new(),
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span: ast::SP,
        }),
        ast::func(ast::sig("consume", vec![ast::param(ast::TAKE, "t", ast::ty("Token"))], TypeExpr::unit(), &[]), vec![ast::run(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))])), ast::ret(None)]),
        ast::func(ast::sig("bump", vec![ast::param(ast::EDIT, "v", ast::ty("Int"))], TypeExpr::unit(), &[]), vec![assign(ast::var("v"), add(ast::var("v"), ast::int(1))), ast::ret(None)]),
        ast::func(ast::sig("emit", vec![ast::param(ast::READ, "v", ast::ty("Int"))], TypeExpr::unit(), &["io"]), vec![ast::ret(None)]),
    ]
}

fn with_prelude(item: Item) -> Vec<Item> {
    let mut items = prelude();
    items.push(item);
    items
}

fn assert_ok(item: Item) {
    let found = ast::messages(with_prelude(item));
    assert!(found.is_empty(), "expected no diagnostics, got {found:?}");
}

fn assert_err(item: Item, needle: &str) {
    let found = ast::messages(with_prelude(item));
    assert!(found.iter().any(|m| m.contains(needle)), "expected `{needle}` in {found:?}");
}

/// `let c = function() returns Unit do consume(take t) end` inside `f(take t: Token)`.
fn take_token_closure() -> Stmt {
    let body = vec![ast::run(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))]))];
    ast::let_(false, "c", None, ast::closure(Vec::new(), TypeExpr::unit(), &[], body))
}

fn takes_token(body: Vec<Stmt>) -> Item { ast::func(ast::sig("f", vec![ast::param(ast::TAKE, "t", ast::ty("Token"))], TypeExpr::unit(), &[]), body) }
fn inc_closure(target: &str) -> Expr { ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![assign(ast::var(target), add(ast::var(target), ast::int(1)))]) }

#[test]
fn read_capture_is_a_reusable_fn() {
    let c = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(add(ast::var("x"), ast::int(1))))]);
    let declared = fn_ty(&[], ast::ty("Int"), &[], false);
    let body = vec![ast::let_(false, "c", Some(declared), c), ast::run(call("c", Vec::new())), ast::ret(Some(call("c", Vec::new())))];
    assert_ok(ast::func(ast::sig("f", vec![ast::param(ast::READ, "x", ast::ty("Int"))], ast::ty("Int"), &[]), body));
}

#[test]
fn edit_capture_mutates_a_mutable_local() {
    let body = vec![
        ast::let_(true, "n", None, ast::int(0)),
        ast::let_(false, "inc", None, inc_closure("n")),
        ast::run(call("inc", Vec::new())),
        ast::run(call("inc", Vec::new())),
        ast::ret(Some(ast::var("n"))),
    ];
    assert_ok(ast::func(ast::sig("f", Vec::new(), ast::ty("Int"), &[]), body));
}

#[test]
fn inline_edit_capture_is_accepted() {
    let body = vec![ast::let_(true, "n", None, ast::int(0)), ast::run(ast::call_expr(inc_closure("n"), Vec::new())), ast::ret(Some(ast::var("n")))];
    assert_ok(ast::func(ast::sig("f", Vec::new(), ast::ty("Int"), &[]), body));
}

#[test]
fn edit_capture_of_immutable_bindings_is_rejected() {
    let assign_param = vec![ast::run(ast::call_expr(inc_closure("x"), Vec::new()))];
    assert_err(
        ast::func(ast::sig("f", vec![ast::param(ast::READ, "x", ast::ty("Int"))], TypeExpr::unit(), &[]), assign_param),
        "cannot capture immutable binding `x` by `edit`",
    );
    let bump = ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::run(call("bump", vec![ast::arg(ast::EDIT, ast::var("n"))]))]);
    let edit_let = vec![ast::let_(false, "n", None, ast::int(0)), ast::run(ast::call_expr(bump, Vec::new()))];
    assert_err(ast::func(ast::sig("g", Vec::new(), TypeExpr::unit(), &[]), edit_let), "cannot capture immutable binding `n` by `edit`");
}

#[test]
fn must_capture_moves_the_outer_binding() {
    let body = vec![take_token_closure(), ast::run(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))])), ast::run(call("c", Vec::new()))];
    assert_err(takes_token(body), "use of moved value `t`");
}

#[test]
fn fn_once_called_exactly_once_is_accepted() {
    assert_ok(takes_token(vec![take_token_closure(), ast::run(call("c", Vec::new()))]));
}

#[test]
fn fn_once_called_twice_is_rejected() {
    let body = vec![take_token_closure(), ast::run(call("c", Vec::new())), ast::run(call("c", Vec::new()))];
    assert_err(takes_token(body), "use of moved value `c`");
}

#[test]
fn fn_once_dropped_unused_is_rejected() {
    assert_err(takes_token(vec![take_token_closure(), ast::ret(None)]), "linear `must` value `c:");
}

#[test]
fn fn_once_moves_through_take_parameters() {
    let once = fn_ty(&[], TypeExpr::unit(), &[], true);
    let callee = |name: &str, mode: ParamMode, calls: usize| {
        let body = (0..calls).map(|_| ast::run(call("cb", Vec::new()))).collect();
        ast::func(ast::sig(name, vec![ast::param(mode, "cb", once.clone())], TypeExpr::unit(), &[]), body)
    };
    let caller = takes_token(vec![take_token_closure(), ast::run(call("callOnce", vec![ast::arg(ast::TAKE, ast::var("c"))]))]);
    let mut items = prelude();
    items.extend([callee("callOnce", ast::TAKE, 1), caller]);
    let found = ast::messages(items);
    assert!(found.is_empty(), "{found:?}");
    assert_err(callee("callTwice", ast::TAKE, 2), "use of moved value `cb`");
    assert_err(callee("callBorrowed", ast::READ, 1), "cannot call single-use `cb: FnOnce() returns Unit` through a borrowed binding");
}

#[test]
fn must_capture_infers_fn_once_type() {
    let Stmt::Let { value, .. } = take_token_closure() else { unreachable!() };
    let typed = ast::let_(false, "c", Some(fn_ty(&[], TypeExpr::unit(), &[], false)), value);
    assert_err(takes_token(vec![typed, ast::run(call("c", Vec::new()))]), "type mismatch in `let c`");
}

#[test]
fn inline_fn_once_call_consumes_its_capture() {
    let body = vec![ast::run(ast::call_expr(ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::run(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))]))]), Vec::new()))];
    assert_ok(takes_token(body));
}

#[test]
fn capture_rules_reject_moved_and_borrowed_must_values() {
    let consume_t = || ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::run(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))]))]);
    let moved = vec![ast::run(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))])), ast::run(ast::call_expr(consume_t(), Vec::new()))];
    assert_err(takes_token(moved), "closure captures moved value `t`");
    let borrowed = ast::func(ast::sig("g", vec![ast::param(ast::READ, "t", ast::ty("Token"))], TypeExpr::unit(), &[]), vec![ast::run(ast::call_expr(consume_t(), Vec::new()))]);
    assert_err(borrowed, "cannot capture borrowed linear `must` value `t: Token` by `take`");
}

#[test]
fn edit_capture_aliased_in_the_same_call_is_rejected() {
    let cb = fn_ty(&[], TypeExpr::unit(), &[], false);
    let apply = ast::func(ast::sig("apply", vec![ast::param(ast::READ, "cb", cb.clone()), ast::param(ast::EDIT, "v", ast::ty("Int"))], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let observe = ast::func(ast::sig("observe", vec![ast::param(ast::READ, "v", ast::ty("Int")), ast::param(ast::READ, "cb", cb)], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let case = |name: &str, call: Expr| {
        let mut items = prelude();
        items.extend([apply.clone(), observe.clone()]);
        items.push(ast::func(ast::sig(name, Vec::new(), TypeExpr::unit(), &[]), vec![ast::let_(true, "n", None, ast::int(0)), ast::run(call)]));
        ast::messages(items)
    };
    let with_edit = case("f", call("apply", vec![ast::arg(ast::READ, inc_closure("n")), ast::arg(ast::EDIT, ast::var("n"))]));
    assert!(with_edit.iter().any(|m| m.contains("MVS aliasing violation")), "{with_edit:?}");
    let with_read = case("g", call("observe", vec![ast::arg(ast::READ, ast::var("n")), ast::arg(ast::READ, inc_closure("n"))]));
    assert!(with_read.iter().any(|m| m.contains("MVS aliasing violation")), "{with_read:?}");
    let reader = ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::run(add(ast::var("n"), ast::int(1)))]);
    let shared = case("h", call("observe", vec![ast::arg(ast::READ, ast::var("n")), ast::arg(ast::READ, reader)]));
    assert!(!shared.iter().any(|m| m.contains("MVS aliasing violation")), "{shared:?}");
}

#[test]
fn call_expr_checks_arity_modes_and_types() {
    let succ = || ast::closure(vec![ast::param(ast::READ, "a", ast::ty("Int"))], ast::ty("Int"), &[], vec![ast::ret(Some(add(ast::var("a"), ast::int(1))))]);
    let returns = |args: Vec<CallArg>| ast::func(ast::sig("f", Vec::new(), ast::ty("Int"), &[]), vec![ast::ret(Some(ast::call_expr(succ(), args)))]);
    assert_ok(returns(vec![ast::arg(ast::READ, ast::int(41))]));
    assert_err(returns(vec![ast::arg(ast::READ, ast::int(1)), ast::arg(ast::READ, ast::int(2))]), "expects 1 argument(s), got 2");
    assert_err(returns(vec![ast::arg(ast::READ, Expr::BoolLit(true, ast::SP))]), "expects `Int`, got `Bool`");
    let edit_succ = ast::closure(vec![ast::param(ast::EDIT, "a", ast::ty("Int"))], TypeExpr::unit(), &[], Vec::new());
    let body = vec![ast::let_(true, "n", None, ast::int(0)), ast::run(ast::call_expr(edit_succ, vec![ast::arg(ast::READ, ast::var("n"))]))];
    assert_err(ast::func(ast::sig("g", Vec::new(), TypeExpr::unit(), &[]), body), "expects mode `edit`");
    let not_fn = vec![ast::run(ast::call_expr(ast::int(3), Vec::new()))];
    assert_err(ast::func(ast::sig("h", Vec::new(), TypeExpr::unit(), &[]), not_fn), "cannot call a value of non-function type `Int`");
}

#[test]
fn closure_bodies_respect_return_effects_and_secrets() {
    let missing = ast::closure(Vec::new(), ast::ty("Int"), &[], Vec::new());
    let body = vec![ast::run(ast::call_expr(missing, Vec::new()))];
    assert_err(ast::func(ast::sig("f", Vec::new(), TypeExpr::unit(), &[]), body), "closure returns `Int` but not all control-flow paths");
    let noisy = ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::run(call("emit", vec![ast::arg(ast::READ, ast::int(1))]))]);
    assert_err(ast::func(ast::sig("g", Vec::new(), TypeExpr::unit(), &[]), vec![ast::run(ast::call_expr(noisy, Vec::new()))]), "effect violation");
    let io = ast::closure(Vec::new(), TypeExpr::unit(), &["io"], Vec::new());
    assert_err(ast::func(ast::sig("h", Vec::new(), TypeExpr::unit(), &[]), vec![ast::run(ast::call_expr(io, Vec::new()))]), "effect violation");
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ast::ty("Int")] };
    let sink = ast::closure(vec![ast::param(ast::READ, "v", secret.clone())], TypeExpr::unit(), &["io"], Vec::new());
    let leak = vec![ast::run(ast::call_expr(sink, vec![ast::arg(ast::READ, ast::var("s"))]))];
    assert_err(ast::func(ast::sig("k", vec![ast::param(ast::READ, "s", secret)], TypeExpr::unit(), &["io"]), leak), "information-flow violation");
}

#[test]
fn nested_closures_capture_through_their_parents() {
    let inner = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(ast::var("x")))]);
    let outer = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(ast::call_expr(inner, Vec::new())))]);
    let body = vec![ast::ret(Some(ast::call_expr(outer, Vec::new())))];
    assert_ok(ast::func(ast::sig("f", vec![ast::param(ast::READ, "x", ast::ty("Int"))], ast::ty("Int"), &[]), body));
}

#[test]
fn fn_values_widen_to_wider_effects_and_fn_once_only() {
    let unit = || ast::closure(Vec::new(), TypeExpr::unit(), &[], Vec::new());
    let run_io = ast::func(ast::sig("runIo", vec![ast::param(ast::READ, "cb", fn_ty(&[], TypeExpr::unit(), &["io"], true))], TypeExpr::unit(), &["io"]), vec![ast::ret(None)]);
    let run_pure = ast::func(ast::sig("runPure", vec![ast::param(ast::READ, "cb", fn_ty(&[], TypeExpr::unit(), &[], false))], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let case = |f: Item| {
        let mut items = prelude();
        items.extend([run_io.clone(), run_pure.clone(), f]);
        ast::messages(items)
    };
    let widened = case(ast::func(ast::sig("f", Vec::new(), TypeExpr::unit(), &["io"]), vec![ast::run(call("runIo", vec![ast::arg(ast::READ, unit())]))]));
    assert!(widened.is_empty(), "{widened:?}");
    let io = ast::closure(Vec::new(), TypeExpr::unit(), &["io"], Vec::new());
    let narrowed = case(ast::func(ast::sig("g", Vec::new(), TypeExpr::unit(), &[]), vec![ast::run(call("runPure", vec![ast::arg(ast::READ, io)]))]));
    assert!(narrowed.iter().any(|m| m.contains("argument `cb` to `runPure` expects")), "{narrowed:?}");
}

#[test]
fn namespaced_closure_bodies_resolve_with_shadowed_params() {
    let in_geo = |mut s: FnSig| {
        s.namespace = vec!["geo".to_string()];
        s
    };
    let helper = ast::func(in_geo(ast::sig("helper", Vec::new(), ast::ty("Int"), &[])), vec![ast::ret(Some(ast::int(7)))]);
    let calls_helper = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(call("helper", Vec::new())))]);
    let shadows = ast::closure(vec![ast::param(ast::READ, "helper", ast::ty("Int"))], ast::ty("Int"), &[], vec![ast::ret(Some(ast::var("helper")))]);
    let sum = add(ast::call_expr(calls_helper, Vec::new()), ast::call_expr(shadows, vec![ast::arg(ast::READ, ast::int(1))]));
    let outer = ast::func(in_geo(ast::sig("outer", Vec::new(), ast::ty("Int"), &[])), vec![ast::ret(Some(sum))]);
    // A non-function local named like a namespaced function still lets the call reach it.
    let local_shadow = vec![ast::let_(false, "helper", None, ast::int(2)), ast::ret(Some(add(call("helper", Vec::new()), ast::var("helper"))))];
    let shadowed = ast::func(in_geo(ast::sig("shadowed", Vec::new(), ast::ty("Int"), &[])), local_shadow);
    let found = ast::messages(vec![helper, outer, shadowed]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn private_types_cannot_leak_through_fn_signatures() {
    let key = Item::Record(RecordDecl {
        name: "Key".to_string(),
        is_must: false, is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
        type_params: Vec::new(),
        fields: vec![Field { name: "id".to_string(), ty: ast::ty("Int"), is_private: false, is_ghost: false, span: ast::SP }],
        invariants: Vec::new(),
        namespace: vec!["vault".to_string()],
        visibility: Visibility::Private,
        span: ast::SP,
    });
    let mut open = ast::sig("open", vec![ast::param(ast::READ, "cb", fn_ty(&[(ast::READ, ast::ty("Key"))], TypeExpr::unit(), &[], false))], TypeExpr::unit(), &[]);
    open.namespace = vec!["vault".to_string()];
    let found = ast::messages(vec![key, Item::ExternFn(open)]);
    assert!(found.iter().any(|m| m.contains("exposes private type `vault::Key`")), "{found:?}");
}

/// P2-4: array literal elements are consuming sinks, exactly like constructor fields.
#[test]
fn array_literals_consume_linear_rvalues() {
    let once_arr = TypeExpr::Array { elem: Box::new(fn_ty(&[], TypeExpr::unit(), &[], true)), size: 1 };
    let consume_t = ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::ret(Some(call("consume", vec![ast::arg(ast::TAKE, ast::var("t"))])))]);
    let packed = vec![ast::ret(Some(Expr::ArrayLit { elements: vec![consume_t], span: ast::SP, repeat: None }))];
    assert_ok(ast::func(ast::sig("pack", vec![ast::param(ast::TAKE, "t", ast::ty("Token"))], once_arr, &[]), packed));
    let tokens = TypeExpr::Array { elem: Box::new(ast::ty("Token")), size: 1 };
    let fresh = vec![ast::ret(Some(Expr::ArrayLit { elements: vec![call("Token", vec![ast::arg(ast::READ, ast::int(1))])], span: ast::SP, repeat: None }))];
    assert_ok(ast::func(ast::sig("mint", Vec::new(), tokens, &[]), fresh));
}

/// P1-3: every value-flow position uses `Fn` -> `FnOnce` and effect-subset subtyping.
#[test]
fn fn_subtyping_applies_at_let_assign_return_and_branch_joins() {
    let one = |effs: &[&str]| ast::closure(Vec::new(), ast::ty("Int"), effs, vec![ast::ret(Some(ast::int(1)))]);
    let (pure_ty, io_ty, once_ty) = (fn_ty(&[], ast::ty("Int"), &[], false), fn_ty(&[], ast::ty("Int"), &["io"], false), fn_ty(&[], ast::ty("Int"), &[], true));
    let widen = vec![ast::let_(false, "g", None, one(&[])), ast::let_(false, "f", Some(once_ty), ast::var("g")), ast::ret(Some(call("f", Vec::new())))];
    assert_ok(ast::func(ast::sig("widen", Vec::new(), ast::ty("Int"), &[]), widen));
    let effects_up = vec![ast::let_(false, "h", Some(io_ty.clone()), one(&[])), ast::ret(Some(call("h", Vec::new())))];
    assert_ok(ast::func(ast::sig("effectsUp", Vec::new(), ast::ty("Int"), &["io"]), effects_up));
    assert_err(ast::func(ast::sig("leakIo", Vec::new(), pure_ty.clone(), &["io"]), vec![ast::ret(Some(one(&["io"])))]), "return type mismatch");
    let reassign = vec![ast::let_(true, "p", Some(pure_ty), one(&[])), assign(ast::var("p"), one(&["io"])), ast::ret(None)];
    assert_err(ast::func(ast::sig("narrow", Vec::new(), TypeExpr::unit(), &["io"]), reassign), "cannot assign `Fn() returns Int effects");
    let pick = |a: &[&str], b: &[&str]| Expr::If {
        cond: Box::new(ast::var("c")),
        then_body: vec![ast::run(one(a))],
        else_body: vec![ast::run(one(b))],
        span: ast::SP,
    };
    for (a, b) in [(&[][..], &["io"][..]), (&["io"][..], &[][..])] {
        let body = vec![ast::let_(false, "k", Some(io_ty.clone()), pick(a, b)), ast::ret(Some(call("k", Vec::new())))];
        assert_ok(ast::func(ast::sig("join", vec![ast::param(ast::READ, "c", ast::ty("Bool"))], ast::ty("Int"), &["io"]), body));
    }
}

/// P0-4: a `let`-bound `edit`-capturing closure holds its captures exclusively while live.
#[test]
fn let_bound_edit_closures_hold_their_captures_exclusively() {
    let cb = fn_ty(&[], TypeExpr::unit(), &[], false);
    let ho = ast::func(ast::sig("ho", vec![ast::param(ast::READ, "cb", cb.clone()), ast::param(ast::READ, "v", ast::ty("Int"))], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let two = ast::func(ast::sig("two", vec![ast::param(ast::READ, "a", cb.clone()), ast::param(ast::READ, "b", cb)], TypeExpr::unit(), &[]), vec![ast::ret(None)]);
    let case = |body: Vec<Stmt>| {
        let mut stmts = vec![ast::let_(true, "n", None, ast::int(0))];
        stmts.extend(body);
        let mut items = prelude();
        items.extend([ho.clone(), two.clone(), ast::func(ast::sig("f", Vec::new(), TypeExpr::unit(), &[]), stmts)]);
        ast::messages(items)
    };
    let with_f = |more: Vec<Stmt>| [vec![ast::let_(false, "f", None, inc_closure("n"))], more].concat();
    let has = |found: &[String], needle: &str| found.iter().any(|m| m.contains(needle));
    let ho_f_n = case(with_f(vec![ast::run(call("ho", vec![ast::arg(ast::READ, ast::var("f")), ast::arg(ast::READ, ast::var("n"))]))]));
    assert!(has(&ho_f_n, "`n` cannot be passed as `read` while exclusively borrowed via `edit`"), "{ho_f_n:?}");
    let two_f_f = case(with_f(vec![ast::run(call("two", vec![ast::arg(ast::READ, ast::var("f")), ast::arg(ast::READ, ast::var("f"))]))]));
    assert!(has(&two_f_f, "MVS aliasing violation"), "{two_f_f:?}");
    let nested = ast::closure(Vec::new(), TypeExpr::unit(), &[], vec![ast::run(call("two", vec![ast::arg(ast::READ, ast::var("f")), ast::arg(ast::READ, ast::var("f"))]))]);
    let in_child = case(with_f(vec![ast::run(ast::call_expr(nested, Vec::new()))]));
    assert!(has(&in_child, "MVS aliasing violation"), "{in_child:?}");
    let reader = ast::closure(Vec::new(), ast::ty("Int"), &[], vec![ast::ret(Some(ast::var("n")))]);
    let shared = case(with_f(vec![ast::let_(false, "g", None, reader)]));
    assert!(has(&shared, "cannot capture `n` by `read` while closure `f` holds an `edit` capture"), "{shared:?}");
    let clean = case(with_f(vec![ast::run(call("f", Vec::new())), ast::run(call("ho", vec![ast::arg(ast::READ, ast::var("f")), ast::arg(ast::READ, ast::int(1))]))]));
    assert!(clean.is_empty(), "{clean:?}");

    // `g(n)` / `g(edit n)` while `g` edit-captures `n`: the call itself mutates `n`.
    for mode in [ast::READ, ast::EDIT] {
        let add_v = ast::closure(vec![ast::param(mode, "v", ast::ty("Int"))], TypeExpr::unit(), &[], vec![assign(ast::var("n"), add(ast::var("n"), ast::int(1)))]);
        let found = case(vec![ast::let_(false, "g", None, add_v), ast::run(call("g", vec![ast::arg(mode, ast::var("n"))]))]);
        assert!(has(&found, "MVS aliasing violation") || has(&found, "while closure `g` captures it"), "{found:?}");
        assert!(has(&found, "MVS aliasing violation") || mode == ast::EDIT, "{found:?}");
    }
}

/// P0-5: secrets cannot leave a closure through an `edit` capture or a local sink.
#[test]
fn closures_cannot_exfiltrate_secrets_through_edit_captures_or_local_sinks() {
    let secret = TypeExpr::Generic { name: "Secret".to_string(), args: vec![ast::ty("Int")] };
    let extract = ast::func(ast::sig("extract", vec![ast::param(ast::READ, "v", secret.clone())], ast::ty("Int"), &[]), vec![ast::ret(Some(ast::int(0)))]);
    let check = |body: Vec<Stmt>| {
        let mut items = prelude();
        items.extend([extract.clone(), ast::func(ast::sig("f", vec![ast::param(ast::READ, "s", secret.clone())], TypeExpr::unit(), &["io"]), body)]);
        ast::messages(items)
    };
    let in_closure = |stmts: Vec<Stmt>| ast::run(ast::call_expr(ast::closure(Vec::new(), TypeExpr::unit(), &["io"], stmts), Vec::new()));
    let reveal = || call("extract", vec![ast::arg(ast::READ, ast::var("s"))]);
    let found = check(vec![ast::let_(true, "out", None, ast::int(0)), in_closure(vec![assign(ast::var("out"), reveal())])]);
    assert!(found.iter().any(|m| m.contains("closure writes secret `s` into captured outer binding `out`")), "{found:?}");
    let sink = ast::closure(vec![ast::param(ast::READ, "v", ast::ty("Int"))], TypeExpr::unit(), &["io"], vec![ast::run(call("emit", vec![ast::arg(ast::READ, ast::var("v"))]))]);
    let found = check(vec![ast::let_(false, "sink", None, sink), in_closure(vec![ast::run(call("sink", vec![ast::arg(ast::READ, reveal())]))])]);
    assert!(found.iter().any(|m| m.contains("closure passes secret `s` into sink `sink`")), "{found:?}");
    let nested = ast::closure(Vec::new(), TypeExpr::unit(), &["io"], vec![ast::run(call("emit", vec![ast::arg(ast::READ, ast::var("d"))]))]);
    let found = check(vec![in_closure(vec![ast::let_(false, "d", None, reveal()), ast::run(ast::call_expr(nested, Vec::new()))])]);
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
        ast::messages(module.items)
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
