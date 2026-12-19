//! Tests for Lean 4.36+ refined bounded integer extraction (`sal_emit::emit::lean_refined`)
//! and end-to-end kernel-checked Lean 4 verification (zero `sorry`, standard axioms only),
//! covering both `Item::TypeAlias` refinements and `default` / `target(...)` multi-body overrides.

use sal_core::numeric::IntWidth;
use sal_core::{check_module, parse_module};
use sal_emit::emit::{
    LeanEmitOptions, LeanRefinedInt, emit_lean_from_module, emit_lean_refined_decls, extract_lean_refined_specs,
    lean_refined_bool_expr, lean_refined_hypothesis, lean_refined_pred_def, lean_refined_proof_tactic,
    lean_refined_prop, lean_refined_result_goal,
};
use std::process::Command;

#[path = "../../sal-prove/tests/common/missing_tools.rs"]
mod missing_tools;

/// Whether `lean` (from `PATH`) runs. A missing one fails closed (panics) unless
/// `SAL_ALLOW_MISSING_TOOLS` allows skipping `lean`, in which case `false`.
fn require_lean_on_path() -> bool {
    missing_tools::require_available("lean", "PATH (this test runs `lean` from PATH)", Command::new("lean").arg("--version").output().is_ok_and(|o| o.status.success()))
}

const REFINED_AND_OVERRIDES_SAL: &str = "\
type UInt24 = UInt32 where self <= 16777215
type Int24 = Int32 where self >= -8388608 and self <= 8388607
type UInt48 = UInt64 where self <= 281474976710655
type Port = UInt16 where self >= 1 and self <= 65535
type EvenByte = UInt8 where (self & 1) == 0

function addU24(a: UInt24, b: UInt24) returns UInt32
  ensures result <= 33554430
default
  return a + b
target(c)
  return b + a
target(rust)
  let sum: UInt32 = a + b
  return sum
end

function addI24(a: Int24, b: Int24) returns Int32
  ensures result >= -16777216 and result <= 16777214
  return a + b
end

function nextPort(p: Port) returns Port
  requires p < 65535
  return p + 1
end

function addU48(a: UInt48, b: UInt48) returns UInt64
  ensures result <= 562949953421310
  return a + b
end

function doubleEven(x: EvenByte) returns UInt8
  requires x <= 126
  return x + 2
end
";

#[test]
fn std_refined_props_and_theorem_fragments_render_cleanly() {
    let builtins = LeanRefinedInt::std_builtins();
    assert_eq!(builtins.len(), 4);

    assert_eq!(
        lean_refined_prop(&builtins["UInt24"].predicate, "x", IntWidth::UInt32).expect("u24 prop"),
        "(x ≤ (16777215 : UInt32))"
    );
    assert_eq!(
        lean_refined_prop(&builtins["Int24"].predicate, "s", IntWidth::Int32).expect("i24 prop"),
        "((s ≥ ((-8388608) : Int32)) ∧ (s ≤ (8388607 : Int32)))"
    );
    assert_eq!(
        lean_refined_prop(&builtins["UInt48"].predicate, "t", IntWidth::UInt64).expect("u48 prop"),
        "(t ≤ (281474976710655 : UInt64))"
    );
    assert_eq!(
        lean_refined_prop(&builtins["Port"].predicate, "p", IntWidth::UInt16).expect("port prop"),
        "((p ≥ (1 : UInt16)) ∧ (p ≤ (65535 : UInt16)))"
    );

    let bool_expr = lean_refined_bool_expr(&builtins["UInt24"].predicate, "x", IntWidth::UInt32).expect("bool");
    assert_eq!(bool_expr, "_root_.Decidable.decide ((x ≤ (16777215 : UInt32)))");

    let pred_def = lean_refined_pred_def(&builtins["UInt24"]).expect("def");
    assert!(pred_def.contains("def «UInt24».IsValid (v : UInt32) : Prop :="));

    let hyp = lean_refined_hypothesis(&builtins["Port"], "p", 0).expect("hyp");
    assert_eq!(hyp, "(«$href_0» : ((p ≥ (1 : UInt16)) ∧ (p ≤ (65535 : UInt16))))");

    let goal = lean_refined_result_goal(&builtins["Port"], "nextPort p").expect("goal");
    assert_eq!(goal, "∀ «$r», nextPort p = .ok «$r» → ((«$r» ≥ (1 : UInt16)) ∧ («$r» ≤ (65535 : UInt16)))");

    let tactic = lean_refined_proof_tactic(IntWidth::UInt32);
    assert!(!tactic.contains("sorry") && !tactic.contains("native_decide") && !tactic.contains("bv_decide"));
}

#[test]
fn refined_type_aliases_and_target_overrides_kernel_prove_in_lean() {
    let module = parse_module(REFINED_AND_OVERRIDES_SAL).unwrap_or_else(|e| panic!("parse failed: {e}"));
    if let Err(e) = check_module(&module) {
        panic!("check failed: {:?}", e.diagnostics);
    }

    let specs = extract_lean_refined_specs(&module);
    for name in ["UInt24", "Int24", "UInt48", "Port", "EvenByte"] {
        assert!(specs.contains_key(name), "missing extracted spec for `{name}`");
    }

    let opts = LeanEmitOptions {
        namespace: "SalRefinedTest".to_string(),
        source: "refined.sal".to_string(),
        allow_unproved: false,
        axiom_check: true,
        axiom_marker: "AXIOMS_BEGIN".to_string(),
        ..LeanEmitOptions::default()
    };
    let emitted = emit_lean_from_module(&module, None, &opts).unwrap_or_else(|e| panic!("emit lean failed: {e}"));
    let pred_decls = emit_lean_refined_decls(&module, "SalRefinedTest").expect("pred decls");
    assert!(pred_decls.contains("def «UInt24».IsValid (v : UInt32) : Prop :="));
    assert!(pred_decls.contains("def «Int24».IsValid (v : Int32) : Prop :="));
    assert!(pred_decls.contains("def «UInt48».IsValid (v : UInt64) : Prop :="));
    assert!(pred_decls.contains("def «Port».IsValid (v : UInt16) : Prop :="));
    assert!(pred_decls.contains("def «EvenByte».IsValid (v : UInt8) : Prop :="));

    // Verify default AND target(c) AND target(rust) override theorems were all emitted!
    assert!(emitted.theorems.iter().any(|t| t.contains("addU24.ensures_0_holds")));
    assert!(emitted.theorems.iter().any(|t| t.contains("«addU24#target_c».ensures_0_holds")));
    assert!(emitted.theorems.iter().any(|t| t.contains("«addU24#target_rust».ensures_0_holds")));

    assert!(!emitted.source.contains("sorry"));
    assert!(!emitted.source.contains("native_decide"));
    assert!(!emitted.source.contains("bv_decide"));

    if !require_lean_on_path() {
        return;
    }

    let full_lean = format!("{}\n{}", emitted.source, pred_decls);
    let path = std::env::temp_dir().join(format!("sal_lean_refined_{}.lean", std::process::id()));
    std::fs::write(&path, &full_lean).expect("write temp lean file");
    let out = Command::new("lean").arg(&path).output().expect("run lean");
    let _ = std::fs::remove_file(&path);

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean 4 kernel check failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool") && !stdout.contains("trustCompiler"),
        "forbidden axiom detected in Lean proof!\n{stdout}"
    );
}

#[test]
fn c1_lean_never_unfolds_target_overridden_callee_in_callers_or_laws() {
    let exploit_src = "\
function divisor() returns Int
  effects none
default
  return 2
target(wasm)
  return 0
end

function caller(n: Int) returns Int
  effects none
  requires n >= 0 and n <= 100
  return n / divisor()
end

law divisorAlwaysTwo(x: UInt8)
  ensures divisor() == 2
end
";
    let module = parse_module(exploit_src).expect("parse exploit");
    check_module(&module).expect("check exploit");
    let opts = LeanEmitOptions {
        namespace: "SalC1Exploit".to_string(),
        source: "c1_exploit.sal".to_string(),
        allow_unproved: false,
        axiom_check: false,
        ..LeanEmitOptions::default()
    };
    let emitted = emit_lean_from_module(&module, None, &opts).expect("emit lean");

    let caller_pos = emitted.source.find("theorem «$SalProof».caller.noFault").expect("caller.noFault");
    let caller_slice = &emitted.source[caller_pos..];
    let caller_thm = &caller_slice[..caller_slice.find("

").unwrap_or(caller_slice.len())];
    assert!(!caller_thm.contains("divisor.eq_def"), "C1: caller.noFault MUST NOT unfold divisor.eq_def:
{caller_thm}");

    let law_pos = emitted.source.find("theorem «$SalProof».divisorAlwaysTwo").expect("law theorem");
    let law_slice = &emitted.source[law_pos..];
    let law_thm = &law_slice[..law_slice.find("

").unwrap_or(law_slice.len())];
    assert!(!law_thm.contains("divisor.eq_def"), "C1: law MUST NOT unfold divisor.eq_def:
{law_thm}");
    assert!(!law_thm.contains("decide +kernel"), "C1: law MUST NOT use decide +kernel on overridden fn:
{law_thm}");

    if !require_lean_on_path() {
        return;
    }
    let path = std::env::temp_dir().join(format!("sal_c1_exploit_{}.lean", std::process::id()));
    std::fs::write(&path, &emitted.source).expect("write exploit lean");
    let out = Command::new("lean").arg(&path).output().expect("run lean");
    let _ = std::fs::remove_file(&path);
    assert!(
        !out.status.success(),
        "C1 exploit MUST FAIL Lean 4 kernel verification!
stdout:
{}
stderr:
{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn c1_lean_proves_caller_modularly_from_overridden_callee_contract() {
    let sound_src = "\
function divisor() returns Int
  effects none
  ensures result != 0
default
  return 2
target(wasm)
  return 4
end

function caller(n: Int) returns Int
  effects none
  requires n >= 0 and n <= 100
  return n / divisor()
end
";
    let sound_mod = parse_module(sound_src).expect("parse sound");
    check_module(&sound_mod).expect("check sound");
    let opts = LeanEmitOptions {
        namespace: "SalC1Sound".to_string(),
        source: "c1_sound.sal".to_string(),
        allow_unproved: false,
        axiom_check: true,
        axiom_marker: "AXIOMS_BEGIN".to_string(),
        ..LeanEmitOptions::default()
    };
    let emitted = emit_lean_from_module(&sound_mod, None, &opts).expect("emit sound lean");
    let pos = emitted.source.find("theorem «$SalProof».caller.noFault").expect("sound caller.noFault");
    let caller_slice = &emitted.source[pos..];
    let caller_thm = &caller_slice[..caller_slice.find("

").unwrap_or(caller_slice.len())];
    assert!(!caller_thm.contains("divisor.eq_def"), "modular caller must not unfold divisor.eq_def:
{caller_thm}");

    if !require_lean_on_path() {
        return;
    }
    let path = std::env::temp_dir().join(format!("sal_c1_sound_{}.lean", std::process::id()));
    std::fs::write(&path, &emitted.source).expect("write sound lean");
    let out = Command::new("lean").arg(&path).output().expect("run lean on sound");
    let _ = std::fs::remove_file(&path);
    assert!(
        out.status.success(),
        "sound modular target-override proof failed Lean 4!
stdout:
{}
stderr:
{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}
