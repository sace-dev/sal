//! The `SalRt` Lean prelude `sal-emit` embeds must stay byte-identical to the proved copy under
//! `proofs/SAL/Extract/Rt/` (built and axiom-audited by `lake exe sal-axiom-audit`, with the
//! agreement theorems against `SAL.Numeric` in `proofs/SAL/Extract/RtBridge/`).

/// `(part, embedded copy, proved copy)` for every prelude part, in inlining order.
const LEAN_RT_PARTS: [(&str, &str, &str); 11] = [
    (
        "Core",
        include_str!("../src/emit/rt/lean_rt_core.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Core.lean"),
    ),
    (
        "Seq",
        include_str!("../src/emit/rt/lean_rt_seq.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Seq.lean"),
    ),
    (
        "Slice",
        include_str!("../src/emit/rt/lean_rt_slice.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Slice.lean"),
    ),
    (
        "Signed",
        include_str!("../src/emit/rt/lean_rt_signed.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Signed.lean"),
    ),
    (
        "Unsigned",
        include_str!("../src/emit/rt/lean_rt_unsigned.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Unsigned.lean"),
    ),
    (
        "Wide",
        include_str!("../src/emit/rt/lean_rt_wide.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Wide.lean"),
    ),
    (
        "CastWide",
        include_str!("../src/emit/rt/lean_rt_cast_wide.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/CastWide.lean"),
    ),
    (
        "CastSigned",
        include_str!("../src/emit/rt/lean_rt_cast_signed.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/CastSigned.lean"),
    ),
    (
        "CastUnsigned",
        include_str!("../src/emit/rt/lean_rt_cast_unsigned.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/CastUnsigned.lean"),
    ),
    (
        "LeadingWidth",
        include_str!("../src/emit/rt/lean_rt_leading_width.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/LeadingWidth.lean"),
    ),
    (
        "Tactic",
        include_str!("../src/emit/rt/lean_rt_tactic.lean"),
        include_str!("../../../proofs/SAL/Extract/Rt/Tactic.lean"),
    ),
];

#[test]
fn lean_rt_parts_are_byte_identical_to_proofs() {
    for (part, embedded, proved) in LEAN_RT_PARTS {
        assert_eq!(
            embedded, proved,
            "embedded SalRt part `{part}` drifted from proofs/SAL/Extract/Rt/{part}.lean"
        );
    }
}

#[test]
fn lean_rt_parts_use_trusted_kernel_tactics_only() {
    for (part, embedded, _) in LEAN_RT_PARTS {
        for banned in [
            "sorry",
            "native_decide",
            "bv_decide",
            "axiom ",
            "partial def",
            "unsafe",
        ] {
            assert!(
                !embedded.contains(banned),
                "SalRt part `{part}` contains `{banned}`"
            );
        }
    }
}

#[test]
fn lean_rt_parts_only_import_earlier_parts() {
    let mut seen: Vec<String> = Vec::new();
    for (part, embedded, _) in LEAN_RT_PARTS {
        for line in embedded.lines().filter(|l| l.starts_with("import ")) {
            let dep = line.trim_start_matches("import SAL.Extract.Rt.");
            assert!(
                seen.iter().any(|s| s == dep),
                "SalRt part `{part}` imports `{line}` before it is inlined"
            );
        }
        seen.push(part.to_owned());
    }
}
