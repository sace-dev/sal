//! The `SalRt` Lean prelude `sal emit lean` inlines is read straight from the proved sources
//! `proofs/SAL/Extract/Rt/*.lean` (built and axiom-audited by `lake exe sal-axiom-audit`, with
//! the agreement theorems against `SAL.Numeric` in `proofs/SAL/Extract/RtBridge/`): there is no
//! second copy to drift. These tests pin the inlining order to `Rt.lean`'s imports, audit every
//! inlined part and the `quant` / `loop` rule files for untrusted constructs, and check that the
//! proof-cache fingerprint text covers all of them.

use sal_emit::emit::lean_rt_prelude_text;
use std::path::{Path, PathBuf};

/// The quantifier and loop rule files an extraction inlines on demand.
const VC_RULES: [(&str, &str); 2] = [
    ("lean_quant.lean", include_str!("../src/emit/lean_quant.lean")),
    ("lean_loop.lean", include_str!("../src/emit/lean_loop.lean")),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// `(part, text)` of every prelude part, in the import order of `proofs/SAL/Extract/Rt.lean`.
fn rt_parts() -> Vec<(String, String)> {
    let root = repo_root().join("proofs/SAL/Extract");
    let index = std::fs::read_to_string(root.join("Rt.lean")).expect("read Rt.lean");
    let parts: Vec<String> = index.lines().filter_map(|l| l.strip_prefix("import SAL.Extract.Rt.")).map(str::to_owned).collect();
    assert_eq!(parts.len(), 13, "Rt.lean must import every prelude part: {parts:?}");
    parts
        .into_iter()
        .map(|p| {
            let text = std::fs::read_to_string(root.join(format!("Rt/{p}.lean"))).unwrap_or_else(|e| panic!("read Rt/{p}.lean: {e}"));
            (p, text)
        })
        .collect()
}

#[test]
fn lean_rt_prelude_is_the_proved_sources_in_import_order() {
    let mut expected = String::new();
    for (_, text) in rt_parts() {
        for line in text.lines().filter(|l| !l.starts_with("import ")) {
            expected.push_str(line);
            expected.push('\n');
        }
        expected.push('\n');
    }
    let rules: Vec<&str> = VC_RULES.iter().map(|(_, r)| *r).collect();
    expected.push_str(&rules.join("\n"));
    assert_eq!(lean_rt_prelude_text(), expected, "the emitted prelude must be proofs/SAL/Extract/Rt/*.lean in Rt.lean order, then the rule files");
}

#[test]
fn lean_prelude_fingerprint_covers_the_rule_files() {
    let text = lean_rt_prelude_text();
    for (name, rules) in VC_RULES {
        assert!(text.contains(rules.trim()), "an edit to {name} must change the proof-cache prelude fingerprint");
    }
}

#[test]
fn no_embedded_prelude_copies_remain() {
    let rt = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/emit/rt");
    let copies: Vec<String> = std::fs::read_dir(&rt)
        .map(|d| d.filter_map(Result::ok).map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| n.ends_with(".lean")).collect())
        .unwrap_or_default();
    assert!(copies.is_empty(), "the Lean prelude lives only in proofs/SAL/Extract/Rt/: {copies:?}");
}

#[test]
fn lean_rt_parts_and_rules_use_trusted_kernel_tactics_only() {
    let parts = rt_parts();
    let all = parts.iter().map(|(p, t)| (p.as_str(), t.as_str())).chain(VC_RULES);
    for (part, text) in all {
        for banned in ["sorry", "native_decide", "bv_decide", "axiom ", "partial def", "unsafe", "admit", "implemented_by", "extern "] {
            assert!(!text.contains(banned), "`{part}` contains `{banned}`");
        }
    }
    for (name, rules) in VC_RULES {
        assert!(!rules.lines().any(|l| l.starts_with("import ")), "{name} is inlined mid-file and must not import");
    }
}

#[test]
fn lean_rt_parts_only_import_earlier_parts() {
    let mut seen: Vec<String> = Vec::new();
    for (part, text) in rt_parts() {
        for line in text.lines().filter(|l| l.starts_with("import ")) {
            let dep = line.trim_start_matches("import SAL.Extract.Rt.");
            assert!(seen.iter().any(|s| s == dep), "SalRt part `{part}` imports `{line}` before it is inlined");
        }
        seen.push(part);
    }
}
