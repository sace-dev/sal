//! Logical namespaces (`namespace a.b ... end`, `a::b::name`) and `public`/`private`.

mod common;

use sal_core::{
    Item, SymbolRefKind, TargetId, TargetIncompatibilityReason, Visibility, analyze_module_targets,
    extract_contract, extract_refs, parse_item, parse_module, pretty_print_item, pretty_print_module,
};

const BANK: &str = "\
namespace bank
  record Account
    balance: Int
  end
  choice Kind
    Checking
    Savings(rate: Int)
  end
  private function fee(a: Account) returns Int
    return a.balance / 100
  end
  function open(balance: Int) returns Account
    return Account(balance: balance - fee(Account(balance: balance)))
  end
  function rate(kind: Kind) returns Int
    return match kind
      case Checking
        0
      case Savings(r)
        r
    end
  end
  namespace audit
    function check(a: bank::Account) returns Bool
      return bank::fee(a) >= 0
    end
  end
end
function helper(x: Int) returns Int
  return x
end
";

#[test]
fn namespace_blocks_scope_items_and_roundtrip() {
    let module = parse_module(BANK).expect("parse");
    let names: Vec<String> = module.items.iter().map(Item::qualified_name).collect();
    assert_eq!(
        names,
        ["bank::Account", "bank::Kind", "bank::fee", "bank::open", "bank::rate", "bank::audit::check", "helper"]
    );
    assert_eq!(module.items[5].namespace_path(), ["bank".to_string(), "audit".to_string()]);
    assert_eq!(module.items[2].visibility(), Visibility::Private);
    assert_eq!(module.items[3].visibility(), Visibility::Public);
    assert!(module.items[6].namespace_path().is_empty());
    let printed = pretty_print_module(&module);
    assert!(printed.contains("namespace bank\n  record Account\n"), "{printed}");
    assert!(printed.contains("\n  private function fee("), "{printed}");
    assert!(printed.contains("namespace bank.audit\n  function check(a: bank::Account)"), "{printed}");
    let reparsed = parse_module(&printed).expect("reparse");
    assert_eq!(pretty_print_module(&reparsed), printed);
    assert_eq!(reparsed.items.iter().map(Item::qualified_name).collect::<Vec<_>>(), names);
    // A single printed item re-parses with its scope (SACE stores items one by one).
    let fee = pretty_print_item(&module.items[2]);
    let fee_item = parse_item(&fee).expect("item");
    assert_eq!((fee_item.qualified_name(), fee_item.visibility()), ("bank::fee".to_string(), Visibility::Private));
    assert_eq!(pretty_print_item(&fee_item), fee);
    // `public` is accepted explicitly; `private` needs a declaration after it.
    let explicit = parse_module("namespace n\n  public function f() returns Int\n    return 1\n  end\nend\n").expect("parse");
    assert_eq!(explicit.items[0].visibility(), Visibility::Public);
    assert!(parse_module("namespace n\n  private\nend\n").is_err());
    assert!(parse_module("namespace n\n  function f() returns Int\n    return 1\n  end\n").is_err(), "unclosed namespace");
}

#[test]
fn same_namespace_references_may_be_unqualified_or_qualified() {
    common::check_ok(BANK);
    common::check_ok(&format!("{BANK}function g() returns Int\n  let a = bank::open(500)\n  let k: bank::Kind = bank::Savings(rate: 3)\n  return a.balance + bank::rate(k)\nend\n"));
    common::check_ok("namespace a\n  function one() returns Int\n    return 1\n  end\n  function two() returns Int\n    return one() + a::one() + helper(1)\n  end\nend\nfunction helper(x: Int) returns Int\n  return x\nend\n");
    // Same short name in different namespaces does not clash.
    common::check_ok("namespace a\n  function f() returns Int\n    return 1\n  end\nend\nnamespace b\n  function f() returns Int\n    return 2\n  end\nend\nfunction g() returns Int\n  return a::f() + b::f()\nend\n");
    // Locals shadow namespace members.
    common::check_ok("namespace a\n  function f() returns Int\n    return 1\n  end\n  function g(f: Int) returns Int\n    return f\n  end\nend\n");
}

#[test]
fn cross_namespace_references_must_be_qualified_and_public() {
    common::check_err(&format!("{BANK}function g() returns Int\n  let a = open(5)\n  return 0\nend\n"), "`open` is declared in another namespace; refer to it as `bank::open`");
    common::check_err(&format!("{BANK}function g(a: Account) returns Int\n  return 0\nend\n"), "`Account` is declared in another namespace; refer to it as `bank::Account`");
    common::check_err(&format!("{BANK}function g(a: bank::Account) returns Int\n  return bank::fee(a)\nend\n"), "`bank::fee` is private to namespace `bank`");
    common::check_err(&format!("{BANK}namespace other\n  function g(a: bank::Account) returns Int\n    return bank::fee(a)\n  end\nend\n"), "`bank::fee` is private to namespace `bank`");
    common::check_err("namespace a\n  private record Hidden\n    x: Int\n  end\nend\nfunction g() returns Int\n  let h = a::Hidden(x: 1)\n  return h.x\nend\n", "`a::Hidden` is private to namespace `a`");
    common::check_err("function g() returns Int\n  return nowhere::f()\nend\n", "unknown function or type `nowhere::f`");
}

#[test]
fn qualified_references_are_refs_contracts_and_compatible_targets() {
    let module = parse_module(&format!("{BANK}function g() returns Int\n  return bank::Account(balance: 1).balance + helper(2)\nend\n")).expect("parse");
    let refs = extract_refs(module.items.last().expect("g"));
    assert!(refs.iter().any(|r| r.name == "bank::Account" && r.kind == SymbolRefKind::TypeRef), "{refs:?}");
    assert!(refs.iter().any(|r| r.name == "helper" && r.kind == SymbolRefKind::Calls), "{refs:?}");
    // Scope is part of the contract surface; top-level public items keep their old surface.
    assert!(extract_contract(&module.items[2]).surface.starts_with("private namespace bank function fee("));
    assert!(extract_contract(&module.items[6]).surface.starts_with("function helper("));
    let report = analyze_module_targets(&module);
    // Namespaces are lowered everywhere: only `Int`'s 64-bit tier keeps `bank::open` off WGSL.
    let open = report.functions.get("bank::open").expect("qualified report key");
    let wgsl_free: Vec<TargetId> = TargetId::ALL.into_iter().filter(|t| !matches!(t, TargetId::Wgsl | TargetId::Spirv | TargetId::Msl | TargetId::Hlsl)).collect();
    assert_eq!(open.facts.compatible_targets, wgsl_free, "{open}");
    assert!(open.reasons(TargetId::Wgsl).contains(&TargetIncompatibilityReason::Uses64BitScalar("Int".to_string())), "{open}");
    let symbols = report.types.values().chain(report.functions.values());
    assert!(symbols.flat_map(|s| s.targets.values()).all(|t| !t.reasons().iter().any(|r| matches!(r, TargetIncompatibilityReason::PendingLowering(_)))), "{report:?}");
    assert!(report.for_item(&module.items[3]).is_some());
    assert!(report.functions.contains_key("helper"));
}

#[test]
fn namespaced_32_bit_items_are_compatible_with_every_target() {
    let src = "namespace dsp\n  record Gain\n    k: Int32\n  end\n  function scale(g: dsp::Gain, x: Int32) returns Int32\n    return g.k * x\n  end\n  namespace mix\n    function both(x: Int32) returns Int32\n      return dsp::scale(dsp::Gain(k: 2), x) + (x & 255)\n    end\n  end\nend\n";
    common::check_ok(src);
    let report = analyze_module_targets(&parse_module(src).expect("parse"));
    for name in ["dsp::scale", "dsp::mix::both"] {
        let sym = report.functions.get(name).expect("qualified report key");
        assert_eq!(sym.facts.compatible_targets, TargetId::ALL.to_vec(), "{name}: {sym}");
    }
    let gain = report.types.get("dsp::Gain").expect("qualified type key");
    assert_eq!(gain.facts.compatible_targets, TargetId::ALL.to_vec(), "{gain}");
}

#[test]
fn namespace_words_stay_usable_as_ordinary_names() {
    common::check_ok(
        "record Flags\n  public: Int\n  private: Int\nend\n\
         function test(namespace: Int, public: Int) returns Int\n  effects none\ndo\n\
           let private = namespace + public\n  let f = Flags(public: private, private: 1)\n  return f.public + f.private\nend\n\
         private function hidden() returns Int\n  effects none\ndo\n  return test(1, 2)\nend\n\
         test \"words\"\n  assertEq(test(1, 2), 3)\nend\n",
    );
}
