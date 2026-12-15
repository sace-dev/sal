//! Phase 1.1.2 monomorphization: the output of `monomorphize_module` is 100% concrete SAL
//! that passes `check_module`, with every generic declaration, `Option` / `Result` type,
//! `try`, `Option` / `Result` helper, aggregate comparison and `hash` call lowered away.

use sal_mir::{MonoError, monomorphize_module};
use sal_core::ast::{Expr, Item, Module, Pattern, Stmt, TypeExpr};
use sal_core::{check_module, parse_module, pretty_print_module};

const LOWERED_CALLS: [&str; 12] =
    ["isSome", "isNone", "isOk", "isErr", "unwrapOr", "okOr", "withContext", "hash", "Some", "None", "Ok", "Err"];

fn check_type(ty: &TypeExpr, generic_decls: &[String]) {
    match ty {
        TypeExpr::Named(name) => assert!(!generic_decls.contains(name), "generic type `{name}` survived"),
        TypeExpr::Generic { name, args } => {
            assert!(!matches!(name.as_str(), "Option" | "Result"), "`{ty}` survived");
            assert!(!generic_decls.contains(name), "generic type `{ty}` survived");
            args.iter().for_each(|a| check_type(a, generic_decls));
        }
        TypeExpr::Array { elem, .. } => check_type(elem, generic_decls),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().for_each(|p| check_type(&p.ty, generic_decls));
            check_type(ret, generic_decls);
        }
    }
}

fn check_expr(expr: &Expr, g: &[String]) {
    match expr {
        Expr::Try { .. } => panic!("`try` survived"),
        Expr::Var(name, _) => assert!(name != "None", "bare `None` survived"),
        Expr::Call { callee, args, type_args, .. } => {
            assert!(!LOWERED_CALLS.contains(&callee.as_str()), "call `{callee}` survived");
            type_args.iter().for_each(|t| check_type(t, g));
            args.iter().for_each(|a| check_expr(&a.expr, g));
        }
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            check_expr(receiver, g);
            args.iter().for_each(|a| check_expr(&a.expr, g));
        }
        Expr::Cast { expr, ty, .. } => {
            check_type(ty, g);
            check_expr(expr, g);
        }
        Expr::UnitWrap { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::FieldAccess { base: expr, .. } => {
            check_expr(expr, g);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_expr(lhs, g);
            check_expr(rhs, g);
        }
        Expr::If { cond, then_body, else_body, .. } => {
            check_expr(cond, g);
            check_stmts(then_body, g);
            check_stmts(else_body, g);
        }
        Expr::Match { scrutinee, arms, .. } => {
            check_expr(scrutinee, g);
            for arm in arms {
                check_pattern(&arm.pattern);
                check_stmts(&arm.body, g);
            }
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| check_expr(e, g)),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
        Expr::Closure { .. } => panic!("closure survived monomorphization"),
    }
}

fn check_pattern(pattern: &Pattern) {
    if let Pattern::Variant { name, .. } = pattern {
        assert!(!matches!(name.as_str(), "Some" | "None" | "Ok" | "Err"), "pattern `{name}` survived");
    }
}

fn check_stmts(stmts: &[Stmt], g: &[String]) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                ty.iter().for_each(|t| check_type(t, g));
                check_expr(value, g);
            }
            Stmt::Assign { target, value, .. } => {
                check_expr(target, g);
                check_expr(value, g);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_expr(cond, g);
                check_stmts(then_body, g);
                check_stmts(else_body, g);
            }
            Stmt::While { cond, body, .. } => {
                check_expr(cond, g);
                check_stmts(body, g);
            }
            Stmt::ForRange { start, end, body, .. } => {
                check_expr(start, g);
                check_expr(end, g);
                check_stmts(body, g);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                check_expr(scrutinee, g);
                for arm in arms {
                    check_pattern(&arm.pattern);
                    check_stmts(&arm.body, g);
                }
            }
            Stmt::Return { value, .. } => value.iter().for_each(|v| check_expr(v, g)),
            Stmt::Expr { expr, .. } => check_expr(expr, g),
            Stmt::Defer { body, .. } => check_stmts(body, g),
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

/// Every lowering postcondition of a monomorphized module.
fn assert_concrete(out: &Module, generic_decls: &[String]) {
    for item in &out.items {
        match item {
            Item::Record(r) => {
                assert!(r.type_params.is_empty(), "generic record `{}`", r.name);
                r.fields.iter().for_each(|f| check_type(&f.ty, generic_decls));
            }
            Item::Choice(c) => {
                assert!(c.type_params.is_empty(), "generic choice `{}`", c.name);
                c.variants.iter().flat_map(|v| &v.fields).for_each(|f| check_type(&f.ty, generic_decls));
            }
            Item::Fn(f) => {
                assert!(f.sig.type_params.is_empty(), "generic function `{}`", f.sig.name);
                f.sig.params.iter().for_each(|p| check_type(&p.ty, generic_decls));
                check_type(&f.sig.ret, generic_decls);
                check_stmts(&f.body, generic_decls);
            }
            Item::ExternFn(sig) => sig.params.iter().for_each(|p| check_type(&p.ty, generic_decls)),
            Item::Test(t) => check_stmts(&t.body, generic_decls),
            Item::Law(_) => panic!("monomorphization drops laws"),
            Item::Unit(_) | Item::Interface(_) => {}
        }
    }
}

/// Parses and checks `src`, monomorphizes it, and checks and audits the output.
fn mono(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("input check: {:?}\n{src}", e.diagnostics));
    let generic_decls: Vec<String> = module
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Record(r) if !r.type_params.is_empty() => Some(r.name.clone()),
            Item::Choice(c) if !c.type_params.is_empty() => Some(c.name.clone()),
            _ => None,
        })
        .collect();
    let out = monomorphize_module(&module).unwrap_or_else(|e| panic!("mono: {e}\n{src}"));
    let printed = pretty_print_module(&out);
    if let Err(e) = check_module(&out) {
        panic!("output check: {:?}\n--- output ---\n{printed}", e.diagnostics);
    }
    assert_concrete(&out, &generic_decls);
    assert_eq!(monomorphize_module(&module).ok(), Some(out.clone()), "deterministic");
    assert_eq!(monomorphize_module(&out).ok().map(|m| m.items.len()), Some(out.items.len()), "idempotent");
    out
}

fn names(module: &Module) -> Vec<String> {
    module.items.iter().map(|item| item.name().to_string()).collect()
}

fn has(module: &Module, name: &str) -> bool {
    module.items.iter().any(|item| item.name() == name)
}

pub const GENERICS: &str = "record Box<a>\n  v: a\nend\nchoice Tree<a>\n  Leaf(v: a)\n  Empty\nend\nfunction pick(x: a, y: a) returns a\n  return y\nend\nfunction wrap<a>(x: a) returns Box<a>\n  return Box(v: x)\nend\nfunction depth<a>(t: Tree<a>) returns Int\n  match t\n    case Leaf(v)\n      return 1\n    case Empty\n      return 0\n  end\nend\nfunction entry() returns Int\n  let b: Box<Int32> = Box(v: 5)\n  let c = Box<Int32>(v: 6)\n  let x: UInt8 = 1\n  let p = pick(x, 200)\n  let q = pick<Int16>(1, 2)\n  let t: Tree<Int32> = Leaf(v: 9)\n  let e: Tree<Bool> = Empty\n  let w = wrap(41)\n  return w.v + depth(t) + depth(e) + (b.v + c.v) as Int + p as Int + q as Int\nend\n";

#[test]
fn generic_records_choices_and_functions_specialize() {
    let out = mono(GENERICS);
    for name in ["__sal_m_Box_LInt32_R", "__sal_m_Box_LInt_R", "__sal_m_Tree_LInt32_R", "__sal_m_Tree_LBool_R", "__sal_m_pick_LUInt8_R", "__sal_m_pick_LInt16_R", "__sal_m_wrap_LInt_R", "__sal_m_depth_LInt32_R"] {
        assert!(has(&out, name), "missing `{name}` in {:?}", names(&out));
    }
    assert!(has(&out, "entry") && !has(&out, "Box") && !has(&out, "pick"), "{:?}", names(&out));
    let printed = pretty_print_module(&out);
    assert!(printed.contains("__sal_m_Tree_LInt32_R__Leaf") && printed.contains("__sal_m_Tree_LBool_R__Empty"), "{printed}");
}

pub const OPTIONS: &str = "choice AppError\n  Config(code: Int)\n  Parse(code: Int)\nend\nfunction parse(x: Int) returns Result<Int, AppError>\n  if x < 0\n    return Err(Parse(code: x))\n  end\n  return Ok(x * 2)\nend\nfunction load(x: Int) returns Result<Int, AppError>\n  let v = try withContext(parse(x), Config(code: 7))\n  return Ok(v + 1)\nend\nfunction first(xs: Option<Int>) returns Option<Int>\n  let v = try xs\n  return Some(v + 1)\nend\nfunction code(r: Result<Int, AppError>) returns Int\n  match r\n    case Ok(v)\n      return v\n    case Err(e)\n      match e\n        case Config(code)\n          return 1000 + code\n        case Parse(code)\n          return 2000 + code\n      end\n  end\nend\nfunction entry() returns Int\n  let empty: Option<Int> = None\n  let a: Option<Int32> = Some(4)\n  let ok = isSome(a) and isNone(empty) and isOk(parse(1)) and isErr(parse(-1))\n  let r = code(okOr(empty, Parse(code: 4))) + code(okOr(Some(8), Parse(code: 4)))\n  let u = unwrapOr(a, 3) as Int + unwrapOr(parse(-1), 5) + unwrapOr(first(empty), 0)\n  if ok\n    return r + u + code(load(5)) + code(load(-3))\n  end\n  return 0\nend\n";

#[test]
fn option_result_try_and_helpers_lower_to_concrete_choices() {
    let out = mono(OPTIONS);
    for name in ["__sal_opt_Int", "__sal_opt_Int32", "__sal_res_Int_SAppError"] {
        assert!(has(&out, name), "missing `{name}` in {:?}", names(&out));
    }
    let Some(Item::Choice(opt)) = out.items.iter().find(|i| i.name() == "__sal_opt_Int") else { panic!("option") };
    let variants: Vec<&str> = opt.variants.iter().map(|v| v.name.as_str()).collect();
    assert_eq!(variants, ["__sal_opt_Int__None", "__sal_opt_Int__Some"]);
    assert_eq!(opt.variants[1].fields[0].name, "value");
}

pub const NODE: &str = "record Node\n  v: Int\n  next: Option<Own<Node>>\nend\nfunction total(list: Option<Own<Node>>) returns Int effects [alloc]\n  var sum = 0\n  var cur = list\n  var going = true\n  while going\n    match cur\n      case Some(b)\n        let node = unbox(b)\n        sum = sum + node.v\n        cur = node.next\n      case None\n        going = false\n    end\n  end\n  return sum\nend\nfunction entry() returns Bool effects [alloc]\n  var head: Option<Own<Node>> = None\n  for i in 0..100\n    head = Some(own(Node(v: i, next: take head)))\n  end\n  let copy = head\n  return copy == head and hash(copy) == hash(head) and total(copy) == 4950 and not (copy < head)\nend\n";

#[test]
fn recursive_own_lists_and_structural_helpers_lower() {
    let out = mono(NODE);
    for name in ["__sal_opt_Own_LNode_R", "__sal_eq_Option_LOwn_LNode_R_R", "__sal_eq_Own_LNode_R", "__sal_eq_Node", "__sal_hash_Option_LOwn_LNode_R_R", "__sal_cmp_Node", "__sal_tag_Option_LOwn_LNode_R_R", "sal_rt_hash_init", "sal_rt_hash_mix"] {
        assert!(has(&out, name), "missing `{name}` in {:?}", names(&out));
    }
}

pub const STRUCTURAL: &str = "record P\n  b: Int\n  a: Int\nend\nchoice Shape\n  Dot\n  Circle(r: Int)\n  Square(s: Int)\nend\nrecord Mixed\n  name: String\n  data: Bytes\n  price: Decimal\n  big: UInt64\n  small: Int8\n  flag: Bool\n  grid: Array<Int16, 3>\nend\nfunction entry() returns Bool effects [alloc]\n  let n: Option<Int> = None\n  let ok: Result<Int, Int> = Ok(9)\n  let err: Result<Int, Int> = Err(0)\n  let m = Mixed(name: \"x\", data: bytesNew(), price: 1.50 as Decimal, big: 7, small: -2, flag: true, grid: [1, 2, 3])\n  let hs = hash(5) == hash(m) or hash(P(b: 1, a: 9)) > 0 and hash(Circle(r: 4)) > 0 and hash(Some(3)) > 0 and hash([7, 8]) > 0 and hash(1.5 as Decimal) > 0 and hash(\"ab\") > 0 and hash(ok) > 0\n  let eq = P(b: 1, a: 9) == P(a: 9, b: 1) and P(b: 1, a: 2) >= P(b: 1, a: 2) and m == m and \"ab\" != \"b\"\n  let ord = Dot < Circle(r: 0) and Circle(r: 9) < Square(s: 1) and n < Some(0) and ok < err and \"ab\" < \"b\" and false < true and [1, 2] < [1, 3]\n  assertEq(P(b: 1, a: 1), P(b: 1, a: 1))\n  let ab = \"ab\"\n  return hs and eq and ord and asStrSlice(ab) == asStrSlice(ab)\nend\n";

#[test]
fn structural_eq_ord_and_hash_become_pure_helpers() {
    let out = mono(STRUCTURAL);
    for name in ["__sal_eq_P", "__sal_cmp_P", "__sal_hash_P", "__sal_eq_Mixed", "__sal_hash_Mixed", "__sal_hash_Decimal", "__sal_hash_UInt64", "__sal_hash_String", "__sal_cmp_String", "__sal_cmp_Bool", "__sal_cmp__AInt_S2_R", "__sal_tag_Shape", "__sal_hash_Result_LInt_SInt_R"] {
        assert!(has(&out, name), "missing `{name}` in {:?}", names(&out));
    }
}

#[test]
fn non_generic_modules_pass_through_unchanged() {
    let src = "record Point\n  x: Int\n  y: Int\nend\nchoice Light\n  Red\n  Green(seconds: Int)\nend\nfunction area(p: Point) returns Int\n  requires p.x >= 0\n  return p.x * p.y\nend\nfunction entry() returns Int\n  let l = Green(seconds: 3)\n  match l\n    case Red\n      return 0\n    case Green(s)\n      return area(Point(x: s, y: 2)) + if s > 1\n        1\n      else\n        2\n      end\n  end\nend\n";
    let out = mono(src);
    assert_eq!(out, parse_module(src).expect("parse"));
}

#[test]
fn namespaced_and_private_generics_specialize_at_top_level() {
    let src = "namespace bank\n  private record Slot<a>\n    v: a\n  end\n  private function hidden(x: Int) returns Int\n    return x + 1\n  end\n  public function fill<a>(x: a) returns Option<a>\n    let s = Slot(v: x)\n    return Some(s.v)\n  end\n  public function bump(x: Int) returns Int\n    return unwrapOr(fill(hidden(x)), 0)\n  end\nend\nfunction entry() returns Int\n  return bank::bump(4)\nend\n";
    let out = mono(src);
    assert!(has(&out, "__sal_m_bank_cfill_LInt_R") && has(&out, "__sal_m_bank_cSlot_LInt_R"), "{:?}", names(&out));
}

#[test]
fn polymorphic_recursion_fails_cleanly() {
    let src = "function grow<a>(x: a, n: Int) returns Int\n  if n == 0\n    return 0\n  end\n  return grow(Some(x), n - 1)\nend\nfunction entry() returns Int\n  return grow(1, 3)\nend\n";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    assert!(matches!(monomorphize_module(&module), Err(MonoError::Limit { .. })));
}

#[test]
fn typed_containers_slices_and_own_rewrite_element_types() {
    let src = "record Pair<a>\n  l: a\n  r: a\nend\nfunction sum(s: Slice<Int>) returns Int\n  var total = 0\n  for i in 0..sliceLength(s)\n    total = total + sliceGet(s, i)\n  end\n  return total\nend\nfunction entry() returns Int effects [alloc]\n  let xs: List<Option<Int32>> = listNew()\n  listPush(xs, Some(5))\n  let q = queueNew<Pair<Int>>()\n  queuePush(q, Pair(l: 1, r: 2))\n  let p = queuePop(q)\n  let b = own(Pair(l: 3, r: 4))\n  let inner = unbox(b)\n  let arr = [1, 2, 3, 4]\n  let s = asSlice(arr)\n  let hi = \"hi\"\n  return unwrapOr(listGet(xs, 0), 0) as Int + p.l + inner.r + sum(subSlice(s, 1, 3)) + strSliceLength(asStrSlice(hi))\nend\n";
    let out = mono(src);
    assert!(has(&out, "__sal_opt_Int32") && has(&out, "__sal_m_Pair_LInt_R"), "{:?}", names(&out));
}

/// P1-1: synthesized items and locals never collide with or capture user `__sal_*` names.
#[test]
fn synthesized_names_avoid_user_sal_items_and_locals() {
    let src = "record __sal_opt_Int\n  x: Int\nend\nfunction f(__sal_v1: Int, o: Option<Int>) returns Int\n  let __sal_v2 = 3\n  let u = __sal_opt_Int(x: 1)\n  return unwrapOr(o, __sal_v1 + __sal_v2) + u.x\nend\n";
    let out = mono(src);
    assert!(has(&out, "__sal_opt_Int") && has(&out, "__sal_1_opt_Int"), "{:?}", names(&out));
    let printed = pretty_print_module(&out);
    for user in ["let __sal_v1", "let __sal_v2:", "(__sal_v1)", "(__sal_v2)"] {
        assert!(!printed.contains(user), "synthesized code reuses a user name (`{user}`):\n{printed}");
    }
    assert!(printed.contains("__sal_v3"), "{printed}");
}

/// P1-5: an unannotated `Option` branch join and `c == Empty` on a user generic choice are
/// typed from their first branch / sibling operand, and the output type-checks.
#[test]
fn unannotated_option_joins_and_generic_variant_comparisons_lower() {
    let src = "choice Maybe<a>\n  Empty\n  Full(v: a)\nend\nfunction f(k: Int) returns Int\n  let x = if k > 0\n    Some(k)\n  else\n    None\n  end\n  let c: Maybe<Int> = Full(v: k)\n  if c == Empty\n    return 0\n  end\n  return unwrapOr(x, 1)\nend\n";
    let module = parse_module(src).expect("parse");
    let out = monomorphize_module(&module).unwrap_or_else(|e| panic!("mono: {e}"));
    check_module(&out).unwrap_or_else(|e| panic!("output check: {:?}\n{}", e.diagnostics, pretty_print_module(&out)));
    assert!(has(&out, "__sal_m_Maybe_LInt_R") && has(&out, "__sal_opt_Int"), "{:?}", names(&out));
}
