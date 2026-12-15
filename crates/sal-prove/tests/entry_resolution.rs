//! Regression tests for unqualified, qualified, exact-precedence, and ambiguous `--entry`
//! resolution across `SAL-MIR`, `SpecModule`, `FIR`, `retain_reachable_items`, `EntryExports`,
//! and `sal-prove`.

use sal_mir::fir::{FirError, lower_module_to_fir};
use sal_mir::mir::{EntryExports, MirError, lower_module_to_mir, retain_reachable_items};
use sal_mir::spec::lower_module_to_spec_mir;
use sal_prove::{ProveInput, ProveOptions, prove_module};

const NS_SRC: &str = "\
namespace stdlib.hash
  function helper(x: Int32) returns Int32
    requires x > -1000 and x < 1000
    return x + 1
  end
  law helperPositive(x: Int32)
    requires x >= 0 and x < 1000
    ensures helper(x) > 0
  end
end
namespace ns1
  function dup(x: Int32) returns Int32
    return x
  end
  function shadow(x: Int32) returns Int32
    return x
  end
end
namespace ns2
  function dup(x: Int32) returns Int32
    return x
  end
  law crossDup(x: Int32)
    ensures x == x
  end
end
namespace ns3
  function crossDup(x: Int32) returns Int32
    return x
  end
end
function shadow(x: Int32) returns Int32
  requires x > -100 and x < 100
  return x + 1
end
";

fn checked(src: &str) -> sal_core::Module {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    module
}

#[test]
fn unqualified_and_qualified_entries_resolve_and_prove() {
    let module = checked(NS_SRC);

    // Unqualified `--entry helper` resolves `stdlib::hash::helper` cleanly.
    let fir_unqual = lower_module_to_fir(&module, Some(&["helper"])).expect("unqualified FIR");
    let fn_names: Vec<&str> = fir_unqual.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(fn_names, ["stdlib::hash::helper"]);
    assert!(fir_unqual.laws.is_empty());

    let report = prove_module(
        ProveInput { fir: &fir_unqual, skipped: &[], laws: &[] },
        None,
        &ProveOptions::default(),
    );
    assert!(report.is_ok(), "unexpected failure: {:?}", report.results);
    assert!(!report.results.is_empty());

    // Qualified `--entry stdlib::hash::helper` produces the exact same FIR.
    let fir_qual = lower_module_to_fir(&module, Some(&["stdlib::hash::helper"])).expect("qualified FIR");
    assert_eq!(
        fir_qual.functions.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
        ["stdlib::hash::helper"]
    );

    // Unqualified law entry resolves `stdlib::hash::helperPositive` and pulls in `stdlib::hash::helper`.
    let fir_law = lower_module_to_fir(&module, Some(&["helperPositive"])).expect("unqualified law FIR");
    assert_eq!(
        fir_law.laws.iter().map(|l| l.name.as_str()).collect::<Vec<_>>(),
        ["stdlib::hash::helperPositive"]
    );
    assert!(fir_law.function("stdlib::hash::helper").is_some());

    // Exact top-level match (`shadow`) always wins over `ns1::shadow`.
    let fir_exact = lower_module_to_fir(&module, Some(&["shadow"])).expect("exact wins");
    assert_eq!(fir_exact.functions.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["shadow"]);

    // `retain_reachable_items` and `EntryExports` agree on unqualified resolution.
    let shaken = retain_reachable_items(&module, &["helper"]).expect("retain unqualified");
    assert_eq!(shaken.items.iter().map(sal_core::Item::name).collect::<Vec<_>>(), ["stdlib::hash::helper"]);
    let exports = EntryExports::from_entries(&["helper"], ["stdlib::hash::helper", "ns1::dup"]);
    assert!(exports.unresolved.is_empty());
    assert!(exports.exported.contains("stdlib::hash::helper"));
    assert!(exports.fn_is_internal("ns1::dup"));
}

#[test]
fn ambiguous_and_missing_entries_fail_closed_with_clear_errors() {
    let module = checked(NS_SRC);

    // Two functions with the same trailing name (`ns1::dup` and `ns2::dup`).
    let err = lower_module_to_fir(&module, Some(&["dup"])).expect_err("ambiguous fn");
    match err {
        FirError::Mir(MirError::EntryAmbiguous { ref entry, ref candidates }) => {
            assert_eq!(entry, "dup");
            assert_eq!(candidates, &["ns1::dup", "ns2::dup"]);
        }
        other => panic!("expected EntryAmbiguous, got {other:?}"),
    }
    assert!(
        err.to_string().contains("ambiguous entry `dup`; specify one of: ns1::dup, ns2::dup"),
        "unexpected message: {err}"
    );

    // Function vs law with the same trailing name (`ns2::crossDup` vs `ns3::crossDup`).
    let spec_err = lower_module_to_spec_mir(&module, Some(&["crossDup"])).expect_err("ambiguous fn vs law");
    assert!(
        matches!(spec_err, MirError::EntryAmbiguous { ref entry, ref candidates }
            if entry == "crossDup" && candidates == &["ns2::crossDup", "ns3::crossDup"]),
        "got {spec_err:?}"
    );

    // `lower_module_to_mir` and `retain_reachable_items` also fail closed on ambiguity.
    assert!(matches!(
        lower_module_to_mir(&module, Some(&["dup"])),
        Err(MirError::EntryAmbiguous { ref candidates, .. }) if candidates == &["ns1::dup", "ns2::dup"]
    ));
    assert!(matches!(
        retain_reachable_items(&module, &["dup"]),
        Err(MirError::EntryAmbiguous { ref candidates, .. }) if candidates == &["ns1::dup", "ns2::dup"]
    ));

    // Qualified spelling disambiguates cleanly.
    let disambig = lower_module_to_fir(&module, Some(&["ns1::dup"])).expect("qualified disambiguates");
    assert_eq!(disambig.functions.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["ns1::dup"]);

    // Missing entries still report EntryNotFound (and partial qualified paths never suffix-match).
    assert!(matches!(lower_module_to_mir(&module, Some(&["nope"])), Err(MirError::EntryNotFound(ref s)) if s == "nope"));
    assert!(matches!(
        lower_module_to_mir(&module, Some(&["hash::helper"])),
        Err(MirError::EntryNotFound(ref s)) if s == "hash::helper"
    ));

    // `EntryExports` treats ambiguous entries as unresolved (fail closed).
    let exports = EntryExports::from_entries(&["dup"], ["ns1::dup", "ns2::dup"]);
    assert_eq!(exports.unresolved, ["dup"]);
    assert!(!exports.fn_is_internal("ns1::dup"));
}
