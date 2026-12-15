//! `law` declarations and the `implies` operator: parsing, canonical printing, and the
//! checker's law rules (pure `Bool` clauses, read-only parameters, never callable).

use sal_core::{BinOp, Expr, Item, LawClause, LawProof, Stmt, UnaryOp, check_module, parse_module, pretty_print_module};

fn check_ok(src: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = check_module(&module) {
        panic!("check failed: {:?}\n{src}", e.diagnostics);
    }
}

fn check_err(src: &str, needle: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let Err(err) = check_module(&module) else {
        panic!("expected check error containing `{needle}`\n{src}");
    };
    let hit = |d: &sal_core::Diagnostic| d.message.contains(needle) || d.suggestion.as_deref().is_some_and(|s| s.contains(needle));
    assert!(err.diagnostics.iter().any(hit), "expected `{needle}` in {:?}", err.diagnostics);
}

fn returned(src: &str) -> Expr {
    let module = parse_module(src).expect("parse");
    let Some(Item::Fn(f)) = module.items.first() else { panic!("fn") };
    let Some(Stmt::Return { value: Some(e), .. }) = f.body.first() else { panic!("return") };
    e.clone()
}

const RIGHTS: &str = "record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\
function rightsUnion(a: Rights, b: Rights) returns Rights\n  return Rights(builtin: a.builtin | b.builtin, custom: a.custom | b.custom)\nend\n\
function holdsCustom(rights: Rights, slot: UInt32) returns Bool\n  return slot < 64 and ((rights.custom >> (slot as UInt64)) & 1) == 1\nend\n";

const LAWS: &str = "law unionCommutes(a: Rights, b: Rights)\n  ensures rightsUnion(a, b) == rightsUnion(b, a)\nend\n\
law holdsAfterUnion(\n  slot: UInt32, first: Rights, second: Rights\n)\n  requires holdsCustom(first, slot)\n  let both = rightsUnion(first, second)\n  ensures holdsCustom(both, slot)\n  ensures slot < 64\n  proof lean Authz.holdsAfterUnion\nend\n\
law slotBound(r: Rights, slot: UInt32)\n  ensures holdsCustom(r, slot) implies slot < 64\n  proof tested\nend\n";

#[test]
fn laws_parse_check_and_round_trip() {
    let src = format!("{RIGHTS}{LAWS}");
    check_ok(&src);
    let module = parse_module(&src).expect("parse");
    let laws: Vec<_> = module.items.iter().filter_map(|i| if let Item::Law(l) = i { Some(l) } else { None }).collect();
    assert_eq!(laws.len(), 3);
    assert_eq!(laws[0].name, "unionCommutes");
    assert_eq!(laws[0].proof, LawProof::Auto);
    assert_eq!(laws[1].params.len(), 3);
    assert!(matches!(laws[1].clauses.as_slice(), [LawClause::Requires(..), LawClause::Let { name, .. }, LawClause::Ensures(..), LawClause::Ensures(..)] if name == "both"));
    assert_eq!(laws[1].proof, LawProof::Lean("Authz.holdsAfterUnion".to_string()));
    assert_eq!(laws[2].proof, LawProof::Tested);
    assert_eq!(module.items[3].kind_name(), "law");
    let printed = pretty_print_module(&module);
    assert!(printed.contains("law holdsAfterUnion(slot: UInt32, first: Rights, second: Rights)\n  requires holdsCustom(first, slot)\n  let both = rightsUnion(first, second)\n"), "{printed}");
    assert!(printed.contains("  proof lean Authz.holdsAfterUnion\nend\n"), "{printed}");
    assert!(printed.contains("  ensures holdsCustom(r, slot) implies slot < 64\n  proof tested\nend\n"), "{printed}");
    let reparsed = parse_module(&printed).expect("reparse");
    assert_eq!(pretty_print_module(&reparsed), printed);
    check_ok(&printed);
    // `law`, `proof`, `lean` and `implies` stay ordinary identifiers elsewhere.
    check_ok("function law(proof: Int, lean: Int) returns Int\n  let implies = proof + lean\n  return implies\nend\n");
}

#[test]
fn implies_is_lowest_precedence_and_right_associative() {
    let src = "function f(a: Bool, b: Bool, c: Bool) returns Bool\n  return a or b implies c implies a and b\nend\n";
    let Expr::Binary { op: BinOp::Implies, lhs, rhs, .. } = returned(src) else { panic!("top-level implies") };
    assert!(matches!(lhs.as_ref(), Expr::Binary { op: BinOp::Or, .. }), "{lhs:?}");
    let Expr::Binary { op: BinOp::Implies, rhs: inner, .. } = rhs.as_ref() else { panic!("right-nested implies: {rhs:?}") };
    assert!(matches!(inner.as_ref(), Expr::Binary { op: BinOp::And, .. }));
    let printed = pretty_print_module(&parse_module(src).expect("parse"));
    assert!(printed.contains("return a or b implies (c implies a and b)"), "{printed}");
    assert_eq!(pretty_print_module(&parse_module(&printed).expect("reparse")), printed);
    let left = pretty_print_module(&parse_module("function g(a: Bool, b: Bool, c: Bool) returns Bool\n  return (a implies b) implies c\nend\n").expect("parse"));
    assert!(left.contains("return (a implies b) implies c"), "{left}");
    assert_eq!(pretty_print_module(&parse_module(&left).expect("reparse")), left);
    let neg = "function k(a: Bool, b: Bool) returns Bool\n  return not a implies b\nend\n";
    check_ok(neg);
    let Expr::Binary { lhs, .. } = returned(neg) else { panic!("binary") };
    assert!(matches!(lhs.as_ref(), Expr::Unary { op: UnaryOp::Not, .. }), "`not` binds tighter than `implies`");
    check_err("function h(a: Int, b: Bool) returns Bool\n  return a implies b\nend\n", "logical `implies` requires `Bool` operands");
}

#[test]
fn law_rules_are_enforced() {
    check_err(&format!("{RIGHTS}law notBool(a: Rights)\n  ensures rightsUnion(a, a)\nend\n"), "mismatch");
    check_err(&format!("{RIGHTS}law reqNotBool(a: Rights)\n  requires a.builtin\n  ensures true\nend\n"), "mismatch");
    check_err(&format!("{RIGHTS}law edits(edit a: Rights)\n  ensures true\nend\n"), "law parameter `a` must be read-only");
    check_err(&format!("{RIGHTS}law takes(take a: Rights)\n  ensures true\nend\n"), "law parameter `a` must be read-only");
    check_err("extern function log(n: Int) returns Bool effects [io, ffi]\nlaw effectful(n: Int)\n  ensures log(n)\nend\n", "effect violation");
    check_err(&format!("{RIGHTS}law dup(a: Rights)\n  ensures true\nend\nlaw dup(b: Rights)\n  ensures true\nend\n"), "duplicate law `dup`");
    check_err(&format!("{RIGHTS}law rightsUnion(a: Rights)\n  ensures true\nend\n"), "has the same name as a function");
    check_err(&format!("{RIGHTS}law l(a: Rights)\n  ensures true\nend\nfunction f(a: Rights) returns Bool\n  return l(a)\nend\n"), "is a `law`");
    check_err(&format!("{RIGHTS}law usesUnknown(a: Rights)\n  ensures nope(a)\nend\n"), "unknown function or type `nope`");
    check_err(&format!("{RIGHTS}law badLet(a: Rights)\n  let x: Bool = a.builtin\n  ensures x\nend\n"), "mismatch");
    let missing = parse_module("law noEnsures(a: Int)\n  requires a > 0\nend\n").expect_err("ensures required");
    assert!(missing.to_string().contains("needs at least one `ensures` clause"), "{missing}");
    let mode = parse_module("law badProof(a: Int)\n  ensures a == a\n  proof magic\nend\n").expect_err("unknown proof mode");
    assert!(mode.to_string().contains("unknown proof mode `magic`"), "{mode}");
}

#[test]
fn namespaced_laws_resolve_in_their_namespace() {
    let src = "namespace authz\n  function bit(n: UInt16) returns Bool\n    return n < 16\n  end\n  law bitBound(n: UInt16)\n    ensures bit(n) implies n < 16\n  end\nend\n";
    check_ok(src);
    let module = parse_module(src).expect("parse");
    let law = module.items.iter().find(|i| matches!(i, Item::Law(_))).expect("law");
    assert_eq!(law.qualified_name(), "authz::bitBound");
    let printed = pretty_print_module(&module);
    assert!(printed.contains("namespace authz\nlaw bitBound(n: UInt16)\n  ensures bit(n) implies n < 16\nend\nend\n"), "{printed}");
    check_ok(&printed);
}
