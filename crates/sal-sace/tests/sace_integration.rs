use sace_engine::{CompatClass, LanguageAdapter};
use sal_sace::SalAdapter;
use std::collections::BTreeSet;

#[test]
fn sace_adapter_imports_validates_and_tracks_impact_in_memory() {
    let src = include_str!("../../../examples/bank.sal");
    let adapter = SalAdapter::new();
    let snap = adapter
        .parse_in_memory("bank.sal", src)
        .expect("parse_in_memory into SACE snapshot");

    assert_eq!(adapter.language_for_path("examples/bank.sal").as_deref(), Some("sal"));
    assert_eq!(adapter.language_for_path("README.md"), None);

    let all_ids: BTreeSet<String> = snap.symbols.keys().cloned().collect();
    adapter
        .validate_scoped(&snap, &all_ids)
        .expect("all SAL symbols must validate");

    // Reverse impact: editing `applyTransfer`'s contract impacts `transferDemo` (and NOT `fibonacci`)
    let target = "sal:value:applyTransfer".to_string();
    let impacted = adapter.impacted(&snap, &target);
    assert!(impacted.contains("sal:value:transferDemo"));
    assert!(!impacted.contains("sal:value:fibonacci"));

    // Projection produces valid `.sal` source with exact symbol map entries
    let projected = adapter
        .project_container(&snap, &"ctr:bank.sal".to_string())
        .expect("project container");
    let file_text = &projected.files["bank.sal"];
    assert!(file_text.contains("function applyTransfer"));
    assert_eq!(projected.maps["bank.sal"].len(), snap.symbols.len());

    // Token-aware rename skips comments and strings
    let (renamed, count) = adapter
        .rename_symbol_body(
            "sal",
            "-- applyTransfer comment\nfunction demo() returns Int do\n  let s = \"applyTransfer\"\n  return applyTransfer(1)\nend\n",
            "applyTransfer",
            "executeTransfer",
            false,
        )
        .expect("rename");
    assert_eq!(count, 1);
    assert!(renamed.contains("-- applyTransfer comment"));
    assert!(renamed.contains("\"applyTransfer\""));
    assert!(renamed.contains("return executeTransfer(1)"));

    // Breaking body edit introducing an MVS aliasing violation: rejected with exact symbol_id!
    let mut broken = snap.clone();
    {
        let demo = broken
            .symbols
            .get_mut("sal:value:transferDemo")
            .expect("transferDemo exists");
        demo.body = r#"function transferDemo(initialBalance: Int, amount: Int) returns Int
do
  var checking = Account(accountId: 1, balance: initialBalance Cents)
  return applyTransfer(edit checking, edit checking, amount Cents)
end
"#
        .to_string();
    }
    let demo_snapshot = broken.symbols["sal:value:transferDemo"].clone();
    let (refs, new_contract) = adapter
        .analyze_symbol(&broken, &demo_snapshot)
        .expect("analyze edited symbol");
    let demo = broken
        .symbols
        .get_mut("sal:value:transferDemo")
        .expect("transferDemo exists");
    assert_eq!(
        adapter.classify_compat(&demo.contract, &new_contract),
        CompatClass::Identical
    );
    demo.refs = refs;
    demo.rehash();

    let only_demo: BTreeSet<String> = ["sal:value:transferDemo".to_string()].into_iter().collect();
    let err = adapter
        .validate_scoped(&broken, &only_demo)
        .expect_err("must reject aliasing edit");
    assert_eq!(err[0].symbol_id, "sal:value:transferDemo");
    assert!(err[0].message.contains("MVS aliasing violation"));
}
