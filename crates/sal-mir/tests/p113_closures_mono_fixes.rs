//! Phase 1.1.3 closure monomorphization on real SAL source (parsed and checked first): `Fn`
//! values widened to effectful / single-use parameters share one erased family, a shadowed
//! static callback is never reached, synthesized dispatcher names never collide with
//! captures, unconstructed families still have a variant, `let`-bound / immediately invoked /
//! nested closures stay static, higher-order values of other ABIs are no payload cycle, a
//! non-generic higher-order function is a first-class value, and effects reach `SAL-MIR`.

mod p113_closures_mono_helpers;

use p113_closures_mono_helpers::{call_args_of, find_fn, lower, names, no_choices};
use sal_core::ast::{ChoiceDecl, Expr, Item, Module, ParamMode, Pattern, Stmt, TypeExpr};
use sal_core::{check_module, parse_module};
use sal_mir::MirModule;

/// `Fn(Int) returns Int`, whatever its effects or single use.
const INT_FN: &str = "__sal_fn_F0_PrInt_TInt_R";

fn parsed(src: &str) -> Module {
    parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"))
}

fn checked(src: &str) -> Module {
    let module = parsed(src);
    if let Err(e) = check_module(&module) {
        panic!("check: {:#?}\n{src}", e.diagnostics);
    }
    module
}

fn choice<'a>(out: &'a Module, name: &str) -> &'a ChoiceDecl {
    out.items
        .iter()
        .find_map(|i| match i {
            Item::Choice(c) if c.name == name => Some(c),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no choice `{name}` in {:?}", names(out)))
}

fn is_pure(mir: &MirModule, name: &str) -> bool {
    mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no MIR function `{name}`")).pure
}

/// Every callee called in `body`, in source order (nested expressions included).
fn callees(body: &[Stmt]) -> Vec<String> {
    fn expr(e: &Expr, out: &mut Vec<String>) {
        match e {
            Expr::Call { callee, args, .. } => {
                out.push(callee.clone());
                args.iter().for_each(|a| expr(&a.expr, out));
            }
            Expr::Binary { lhs, rhs, .. } => {
                expr(lhs, out);
                expr(rhs, out);
            }
            Expr::Match { scrutinee, arms, .. } => {
                expr(scrutinee, out);
                arms.iter().for_each(|a| out.extend(callees(&a.body)));
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for s in body {
        match s {
            Stmt::Let { value: e, .. } | Stmt::Expr { expr: e, .. } | Stmt::Return { value: Some(e), .. } => expr(e, &mut out),
            Stmt::Match { arms, .. } => arms.iter().for_each(|a| out.extend(callees(&a.body))),
            _ => {}
        }
    }
    out
}

fn closures_called(body: &[Stmt]) -> Vec<String> {
    callees(body).into_iter().filter(|c| c.starts_with("__sal_closure_")).collect()
}

const WIDEN: &str = "\
function makeInc(k: Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return x + k\n  end\nend\n\
function runIo(f: Fn(Int) returns Int effects [io], x: Int) returns Int effects [io]\n  return f(x)\nend\n\
function drain(take o: Own<Int>) returns Int\n  return unbox(o)\nend\n\
function makeOnce(take o: Own<Int>) returns FnOnce() returns Int\n  return function() returns Int do\n    return drain(take o)\n  end\nend\n\
function makeReader(o: Own<Int>) returns Fn() returns Int\n  return function() returns Int do\n    return unbox(o)\n  end\nend\n\
function runOnce(take cb: FnOnce() returns Int) returns Int\n  return cb()\nend\n\
function entry(k: Int) returns Int effects [alloc, io]\n  let inc = makeInc(k)\n  let o = own(k)\n  let once = makeOnce(take o)\n  let p = own(k)\n  let reader = makeReader(p)\n  return runIo(inc, 5) + runOnce(take once) + runOnce(take reader)\nend\n";

#[test]
fn fn_values_widen_to_effectful_and_single_use_parameters_in_one_family() {
    let (out, mir) = lower(&checked(WIDEN));
    let once_fam = "__sal_fn_F0_TInt_R";
    let families: Vec<&str> = names(&out).into_iter().filter(|n| n.starts_with("__sal_fn_")).collect();
    assert_eq!(families, [INT_FN, once_fam], "one family per erased ABI");
    assert_eq!(find_fn(&out, "makeInc").sig.ret, TypeExpr::named(INT_FN));
    assert_eq!(find_fn(&out, "runIo").sig.params[0].ty, TypeExpr::named(INT_FN), "`[io] Fn` shares the `Fn` family");
    assert_eq!(find_fn(&out, "makeOnce").sig.ret, TypeExpr::named(once_fam));
    assert_eq!(find_fn(&out, "makeReader").sig.ret, TypeExpr::named(once_fam), "`Fn` widens to `FnOnce` in one family");
    assert_eq!(choice(&out, once_fam).variants.len(), 2);
    let run_once = find_fn(&out, "runOnce");
    assert_eq!(run_once.sig.params[0].ty, TypeExpr::named(once_fam));
    let apply_once = "__sal_apply_once_F0_TInt_R";
    assert_eq!(call_args_of(&run_once.body, apply_once)[0].mode, ParamMode::Take, "a `FnOnce` call consumes its value");
    let dispatcher = find_fn(&out, apply_once);
    assert_eq!(dispatcher.sig.params[0].mode, ParamMode::Take);
    let [Stmt::Match { arms, .. }] = dispatcher.body.as_slice() else { panic!("{:#?}", dispatcher.body) };
    let first_modes: Vec<ParamMode> = arms
        .iter()
        .filter_map(|a| match a.body.as_slice() {
            [Stmt::Return { value: Some(Expr::Call { args, .. }), .. }] => args.first().map(|x| x.mode),
            _ => None,
        })
        .collect();
    assert_eq!(first_modes, [ParamMode::Take, ParamMode::Read], "the moved `Own<Int>` payload is taken, the read one borrowed");
    let owner = mir.functions.iter().find(|f| f.name == apply_once).map(|f| f.params[0].mode);
    assert_eq!(owner, Some(ParamMode::Take), "SAL-MIR's dispatcher owns (and drops) the consumed value");
    let lifted = out.items.iter().find_map(|i| match i {
        Item::Fn(f) if f.sig.name.starts_with("__sal_closure_") && f.sig.params.first().is_some_and(|p| p.name == "o") => Some(f),
        _ => None,
    });
    assert_eq!(lifted.map(|f| f.sig.params[0].mode), Some(ParamMode::Take));
}

const SHADOW: &str = "\
function shadow(x: Int, cb: Fn(Int) returns Int, o: Option<Int>) returns Int\n  let a = cb(x)\n  let c = match o\n    case Some(cb)\n      cb\n    case None\n      0\n  end\n  let cb = function(y: Int) returns Int do\n    return y * 100\n  end\n  return a + c + cb(x)\nend\n\
function entry(base: Int) returns Int\n  return shadow(1, function(v: Int) returns Int do\n    return v + base\n  end, Some(2))\nend\n";

#[test]
fn shadowing_a_static_callback_never_reaches_the_old_closure() {
    let (out, _) = lower(&checked(SHADOW));
    assert!(!names(&out).iter().any(|n| n.starts_with("__sal_fn_")), "no callback becomes a value: {:?}", names(&out));
    let spec = find_fn(&out, "__sal_ho_0");
    assert_eq!(closures_called(&spec.body), ["__sal_closure_0", "__sal_closure_1"], "{:#?}", spec.body);
}

#[test]
fn a_capture_named_like_an_apply_parameter_keeps_its_own_value() {
    let src = "function make(__sal_p0: Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return x + __sal_p0\n  end\nend\nfunction entry() returns Int\n  return make(3)(4)\nend\n";
    let (out, _) = lower(&checked(src));
    let apply = find_fn(&out, "__sal_apply_F0_PrInt_TInt_R");
    let [Stmt::Match { arms, .. }] = apply.body.as_slice() else { panic!("{:#?}", apply.body) };
    assert!(matches!(&arms[0].pattern, Pattern::Variant { bindings, .. } if bindings == &["__sal_c0"]), "{arms:#?}");
    let [Stmt::Return { value: Some(Expr::Call { args, .. }), .. }] = arms[0].body.as_slice() else { panic!("{arms:#?}") };
    let passed: Vec<&Expr> = args.iter().map(|a| &a.expr).collect();
    assert!(matches!(passed.as_slice(), [Expr::Var(c, _), Expr::Var(p, _)] if c == "__sal_c0" && p == "__sal_p0"), "{passed:#?}");
}

#[test]
fn an_unconstructed_fn_family_gets_one_empty_variant() {
    let src = "record Holder\n  cb: Fn(Int) returns Int\nend\nfunction entry() returns Int\n  return 0\nend\n";
    let (out, mir) = lower(&checked(src));
    let fam = choice(&out, INT_FN);
    let variants: Vec<(&str, usize)> = fam.variants.iter().map(|v| (v.name.as_str(), v.fields.len())).collect();
    assert_eq!(variants, [(format!("{INT_FN}__Empty").as_str(), 0)]);
    assert!(mir.choices.contains_key(INT_FN));
}

/// The body of the one arm of the dispatcher `apply`, after checking that its family was never
/// constructed: it matches `__sal_fn_<S>__Empty` and traps (`assert(false)`) first.
fn empty_arm<'a>(out: &'a Module, apply: &str) -> &'a [Stmt] {
    let decl = find_fn(out, apply);
    let TypeExpr::Named(fam) = &decl.sig.params[0].ty else { panic!("{:#?}", decl.sig) };
    let [Stmt::Match { arms, .. }] = decl.body.as_slice() else { panic!("{:#?}", decl.body) };
    let [only] = arms.as_slice() else { panic!("one `__Empty` arm: {arms:#?}") };
    let empty = format!("{fam}__Empty");
    assert!(matches!(&only.pattern, Pattern::Variant { name, bindings } if *name == empty && bindings.is_empty()), "{arms:#?}");
    let Some(Stmt::Expr { expr: Expr::Call { callee, args, .. }, .. }) = only.body.first() else { panic!("{arms:#?}") };
    assert!(callee == "assert" && matches!(args.as_slice(), [a] if matches!(a.expr, Expr::BoolLit(false, _))), "{arms:#?}");
    &only.body
}

/// P1-4: calling an `Fn` value of a family no closure is ever built for is a valid program
/// (`callOpt(None)`): its dispatcher is emitted with the one `__Empty` arm, which traps.
#[test]
fn calling_an_unconstructed_fn_family_lowers_to_a_trapping_dispatcher() {
    let src = "function callOpt(opt: Option<Fn() returns Int>) returns Int\n  match opt\n    case Some(f)\n      return f()\n    case None\n      return 42\n  end\nend\nfunction entry() returns Int\n  return callOpt(None)\nend\n";
    let (out, mir) = lower(&checked(src));
    let apply = "__sal_apply_F0_TInt_R";
    let [_, Stmt::Return { value: Some(Expr::Call { callee, .. }), .. }] = empty_arm(&out, apply) else { panic!("{:#?}", find_fn(&out, apply)) };
    assert_eq!(callee, apply, "the dead `return` after the trap is typed by the dispatcher itself");
    assert!(mir.functions.iter().any(|f| f.name == apply) && mir.choices.contains_key("__sal_fn_F0_TInt_R"));
}

const EMPTY_FAMILIES: &str = "\
record P\n  a: Int\nend\n\
choice C\n  A(v: Int)\n  B\nend\n\
function cUnit(o: Option<Fn(Int) returns Unit>) returns Int\n  match o\n    case Some(f)\n      f(1)\n      return 1\n    case None\n      return 0\n  end\nend\n\
function cBool(o: Option<Fn(Int) returns Bool>) returns Bool\n  match o\n    case Some(f)\n      return f(1)\n    case None\n      return false\n  end\nend\n\
function cRecord(o: Option<Fn(Int) returns P>) returns P\n  match o\n    case Some(f)\n      return f(1)\n    case None\n      return P(a: 0)\n  end\nend\n\
function cChoice(o: Option<Fn(Int) returns C>) returns C\n  match o\n    case Some(f)\n      return f(1)\n    case None\n      return B\n  end\nend\n\
function cArray(o: Option<Fn(Int) returns Array<Int, 3>>) returns Array<Int, 3>\n  match o\n    case Some(f)\n      return f(1)\n    case None\n      return [1, 2, 3]\n  end\nend\n\
function cOwn(o: Option<Fn(Int) returns Own<Int>>) returns Int\n  match o\n    case Some(f)\n      return unbox(f(1))\n    case None\n      return 0\n  end\nend\n\
function cOnce(take o: Option<FnOnce() returns Int>) returns Int\n  match o\n    case Some(f)\n      return f()\n    case None\n      return 0\n  end\nend\n\
function entry() returns Int\n  let c = cChoice(None)\n  let a = cArray(None)\n  let p = cRecord(None)\n  let once: Option<FnOnce() returns Int> = None\n  let k = cOnce(take once)\n  if cBool(None)\n    return 1\n  end\n  return cUnit(None) + p.a + cOwn(None) + k + arrayGet(a, 0)\nend\n";

/// P1-4 for every return type: a `Unit` dispatcher just traps; any other one traps, then returns
/// its own (never evaluated) self-call, so `verify_mir` sees no fallthrough for scalars, records,
/// choices, arrays and `Own` alike, and a consuming `FnOnce` call gets its own dispatcher.
#[test]
fn unconstructed_families_of_every_return_type_trap_in_their_dispatchers() {
    let (out, mir) = lower(&checked(EMPTY_FAMILIES));
    let applies: Vec<&str> = names(&out).into_iter().filter(|n| n.starts_with("__sal_apply")).collect();
    assert_eq!(applies.len(), 7, "{applies:?}");
    assert!(applies.contains(&"__sal_apply_once_F0_TInt_R"), "{applies:?}");
    for apply in applies {
        let ret = &find_fn(&out, apply).sig.ret;
        match empty_arm(&out, apply) {
            [_] => assert_eq!(*ret, TypeExpr::named("Unit"), "{apply}"),
            [_, Stmt::Return { value: Some(Expr::Call { callee, .. }), .. }] => assert_eq!(callee, apply),
            body => panic!("{apply}: {body:#?}"),
        }
        assert!(mir.functions.iter().any(|f| f.name == apply), "{apply} reaches SAL-MIR");
    }
}

const STATIC_LOCALS: &str = "\
function sum2(s: Slice<Int>) returns Int\n  let at = function(i: Int) returns Int do\n    return sliceGet(s, i)\n  end\n  return at(0) + at(1)\nend\n\
function counter() returns Int\n  var count = 0\n  let bump = function() returns Unit do\n    count = count + 1\n  end\n  bump()\n  bump()\n  return count\nend\n\
function iife(k: Int) returns Int\n  return (function(x: Int) returns Int do\n    return x + k\n  end)(5)\nend\n\
function apply(x: Int, f: Fn(Int) returns Int) returns Int\n  return f(x)\nend\n\
function wrap(x: Int, cb: Fn(Int) returns Int) returns Int\n  return apply(x, function(y: Int) returns Int do\n    return cb(y) + 1\n  end)\nend\n\
function nested(k: Int) returns Int\n  var total = 0\n  let r = wrap(k, function(v: Int) returns Int do\n    total = total + v\n    return total\n  end)\n  return r + total\nend\n\
function entry() returns Int\n  let arr = [1, 2, 3]\n  return sum2(asSlice(arr)) + counter() + iife(1) + nested(2)\nend\n";

#[test]
fn let_bound_immediately_invoked_and_nested_closures_stay_static() {
    let (out, mir) = lower(&checked(STATIC_LOCALS));
    no_choices(&out, &mir);
    assert_eq!(closures_called(&find_fn(&out, "sum2").body).len(), 2, "the `Slice` capture is passed, never stored");
    let counter = find_fn(&out, "counter");
    let [first, second] = closures_called(&counter.body).try_into().unwrap_or_else(|c: Vec<String>| panic!("{c:?}"));
    assert_eq!(first, second);
    assert!(matches!(call_args_of(&counter.body, &first)[0].mode, ParamMode::Edit), "`count` is updated in place");
    let iife = closures_called(&find_fn(&out, "iife").body);
    assert_eq!(call_args_of(&find_fn(&out, "iife").body, &iife[0]).len(), 2, "captured `k`, then the argument");
    let flattened = out.items.iter().any(|i| matches!(i, Item::Fn(f) if f.sig.params.iter().any(|p| p.name == "__sal_n0_0" && p.mode == ParamMode::Edit)));
    assert!(flattened, "the nested closure takes `cb`'s `edit` capture: {:?}", names(&out));
}

#[test]
fn a_closure_capturing_a_higher_order_value_of_another_abi_lowers() {
    let src = "function getApply() returns Fn(Fn(Int) returns Int) returns Int\n  return function(g: Fn(Int) returns Int) returns Int do\n    return g(5)\n  end\nend\n\
function mk(k: Int) returns Fn(Int) returns Int\n  let a5 = getApply()\n  return function(x: Int) returns Int do\n    return a5(function(n: Int) returns Int do\n      return n * 2\n    end) + x + k\n  end\nend\n\
function entry() returns Int\n  return mk(1)(2)\nend\n";
    let (out, mir) = lower(&checked(src));
    let outer = "__sal_fn_F0_Pr_F0_PrInt_TInt_R_TInt_R";
    let field = choice(&out, INT_FN).variants.iter().flat_map(|v| &v.fields).find(|f| f.name == "a5").map(|f| f.ty.clone());
    assert_eq!(field, Some(TypeExpr::named(outer)));
    assert!(mir.choices.contains_key(outer) && mir.choices.contains_key(INT_FN));
}

#[test]
fn a_non_generic_higher_order_function_is_a_first_class_value() {
    // The checker does not resolve a function name as a value yet; mono handles it regardless.
    let src = "function double(n: Int) returns Int\n  return n * 2\nend\n\
function apply(x: Int, f: Fn(Int) returns Int) returns Int\n  return f(x)\nend\n\
function entry() returns Int\n  let g = apply\n  return g(3, double)\nend\n";
    let (out, _) = lower(&parsed(src));
    assert_eq!(find_fn(&out, "apply").sig.params[1].ty, TypeExpr::named(INT_FN), "its one dynamic instance");
    let fam = "__sal_fn_F0_PrInt_Pr_F0_PrInt_TInt_R_TInt_R";
    assert_eq!(choice(&out, fam).variants.iter().map(|v| v.name.clone()).collect::<Vec<_>>(), [format!("{fam}__Fapply")]);
}

#[test]
fn effectful_callbacks_make_specializations_and_dispatchers_impure() {
    let src = "function twice(x: Int, f: Fn(Int) returns Int effects [io]) returns Int effects [io]\n  return f(f(x))\nend\n\
function makeLog(k: Int) returns Fn(Int) returns Int effects [io]\n  return function(x: Int) returns Int effects [io] do\n    return x + k\n  end\nend\n\
function entry(k: Int) returns Int effects [io]\n  return twice(k, function(v: Int) returns Int effects [io] do\n    return v + 1\n  end) + makeLog(k)(1)\nend\n";
    let (out, mir) = lower(&checked(src));
    assert!(!find_fn(&out, "__sal_ho_0").sig.effects.is_pure());
    assert!(!is_pure(&mir, "__sal_ho_0"), "the specialization calls an `[io]` callback");
    assert!(!is_pure(&mir, "__sal_apply_F0_PrInt_TInt_R"), "the dispatcher reaches an `[io]` variant");
}

/// The checker already rejects this program (`x` is read-captured while `bump` holds it by
/// `edit`); monomorphization must still never turn `get` static on such input.
#[test]
fn a_static_closure_never_reads_a_capture_mutated_by_an_earlier_one() {
    let src = "function entry() returns Int\n  var x = 0\n  let bump = function() returns Unit do\n    x = x + 1\n  end\n  let get = function() returns Int do\n    return x\n  end\n  bump()\n  return get()\nend\n";
    let out = sal_mir::monomorphize_module(&parsed(src)).unwrap_or_else(|e| panic!("mono: {e}"));
    let entry = find_fn(&out, "entry");
    assert_eq!(closures_called(&entry.body), ["__sal_closure_0"], "`bump` stays static: {:#?}", entry.body);
    assert!(callees(&entry.body).iter().any(|c| c == "__sal_apply_F0_TInt_R"), "`get` copies `x` when it is created: {:#?}", entry.body);
}

/// P1-3: a later closure's parameter (or a loop variable, a pattern binding, an inner block's
/// `let`) named like a capture shadows it only where `bump` is never mentioned, so `bump` stays
/// static and keeps updating `x` in place by `edit` (a first-class `edit`-capturing closure is
/// rejected outright).
#[test]
fn an_unrelated_binding_of_a_captured_name_keeps_the_closure_static() {
    let src = "function entry(o: Option<Int>) returns Int\n  var x: Int = 0\n  let bump = function() returns Int do\n    x = x + 1\n    return x\n  end\n  let add = function(x: Int) returns Int do\n    return x + 10\n  end\n  var t = 0\n  for x in 0..3\n    t = t + x\n  end\n  let m = match o\n    case Some(x)\n      x\n    case None\n      0\n  end\n  if m > 0\n    let x = m * 2\n    t = t + x\n  end\n  return bump() + add(5) + t + m\nend\n";
    let (out, _) = lower(&checked(src));
    assert!(!names(&out).iter().any(|n| n.starts_with("__sal_fn_")), "no closure becomes a value: {:?}", names(&out));
    let entry = find_fn(&out, "entry");
    let called = closures_called(&entry.body);
    assert_eq!(called.len(), 2, "`bump` and `add` are both direct calls: {:#?}", entry.body);
    let bump = find_fn(&out, &called[0]).sig.params.first().map(|p| (p.name.as_str(), p.mode));
    assert_eq!(bump, Some(("x", ParamMode::Edit)), "`bump` takes the caller's `x` by `edit`");
}

/// The programs below are not all accepted by the checker. `get` stays a static call, and a
/// static call must still pass the captured `x`: a later `let` / loop / pattern binding that
/// shadows it is emitted under a fresh `__sal_v<n>` name (`renamed`), and a later closure's
/// parameter `x` lives in another function that receives the captured `x` as a capture.
fn get_stays_static_on_the_captured_x(src: &str, renamed: bool) {
    let out = sal_mir::monomorphize_module(&parsed(src)).unwrap_or_else(|e| panic!("mono: {e}\n{src}"));
    let text = format!("{out:?}");
    assert!(!text.contains("\"__sal_apply_F0_TInt_R\""), "`get` must stay a static call: {out:#?}");
    assert_eq!(text.contains("\"__sal_v"), renamed, "shadowing binding renamed: {out:#?}");
    if check_module(&parsed(src)).is_ok() {
        lower(&parsed(src));
    }
}

/// Monomorphization must make `get` a first-class value (it cannot be a static call).
fn get_is_first_class(src: &str) {
    let out = sal_mir::monomorphize_module(&parsed(src)).unwrap_or_else(|e| panic!("mono: {e}\n{src}"));
    assert!(format!("{out:?}").contains("\"__sal_apply_F0_TInt_R\""), "`get` must be a first-class value: {out:#?}");
    if check_module(&parsed(src)).is_ok() {
        lower(&parsed(src));
    }
}

#[test]
fn a_closure_mentioned_where_its_capture_is_shadowed_stays_static() {
    let head = "function entry(c: Bool) returns Int\n  let x = 1\n  let get = function() returns Int do\n    return x\n  end\n";
    // Inside a later closure whose parameter shadows `x`.
    get_stays_static_on_the_captured_x(&format!("{head}  let h = function(x: Int) returns Int do\n    return get() + x\n  end\n  return h(5)\nend\n"), false);
    // After a rebinding of `x` in the same block.
    get_stays_static_on_the_captured_x(&format!("{head}  let x = 2\n  return get() + x\nend\n"), true);
    // A rebinding in the block's statements, the mention in its value (the block tail).
    let tail = "function entry(c: Bool) returns Int\n  let x = 1\n  let r = if c\n    let get = function() returns Int do\n      return x\n    end\n    let x = 2\n    get() + x\n  else\n    0\n  end\n  return r\nend\n";
    get_stays_static_on_the_captured_x(tail, true);
    // Inside a loop whose variable shadows `x`, and inside a `match` arm binding `x`.
    get_stays_static_on_the_captured_x(&format!("{head}  var t = 0\n  for x in 0..3\n    t = t + get()\n  end\n  return t\nend\n"), true);
    get_stays_static_on_the_captured_x(&format!("{head}  let o: Option<Int> = Some(3)\n  let m = match o\n    case Some(x)\n      get() + x\n    case None\n      0\n  end\n  return m\nend\n"), true);
}

/// P1-3 for `read` / `Slice` captures: assigning a local that shadows a capture (an inner
/// block's `var s`, a later closure's `edit` parameter) is no mutation of the captured one, so
/// `at` stays static and its `Slice` capture is passed, never stored.
#[test]
fn assigning_a_shadowing_local_keeps_a_read_capture_static() {
    let src = "function sum(s: Slice<Int>, c: Bool) returns Int\n  let at = function(i: Int) returns Int do\n    return sliceGet(s, i)\n  end\n  if c\n    var s = 0\n    s = s + 1\n  end\n  let set = function(edit s: Int) returns Unit do\n    s = 2\n  end\n  var k = 0\n  set(edit k)\n  return at(0) + k\nend\nfunction entry() returns Int\n  let arr = [1, 2, 3]\n  return sum(asSlice(arr), true)\nend\n";
    let (out, _) = lower(&checked(src));
    assert!(!names(&out).iter().any(|n| n.starts_with("__sal_fn_")), "no closure becomes a value: {:?}", names(&out));
    let sum = find_fn(&out, "sum");
    assert_eq!(closures_called(&sum.body).len(), 2, "`set` and `at` are both direct calls: {:#?}", sum.body);
}

/// Stale-snapshot safety only skips assignments to a local bound after the closure: assigning
/// the captured `x` itself in a nested block, before a shadowing `let` of that block or after a
/// sibling block's one ended, still makes `get` first-class.
#[test]
fn a_capture_mutated_in_a_nested_block_still_makes_the_closure_first_class() {
    let head = "function entry(c: Bool) returns Int\n  var x = 1\n  let get = function() returns Int do\n    return x\n  end\n";
    get_is_first_class(&format!("{head}  if c\n    x = 5\n  end\n  return get()\nend\n"));
    get_is_first_class(&format!("{head}  if c\n    x = 5\n    let x = 2\n    return x\n  end\n  return get()\nend\n"));
    get_is_first_class(&format!("{head}  if c\n    let x = 2\n    return x\n  end\n  x = 5\n  return get()\nend\n"));
}
