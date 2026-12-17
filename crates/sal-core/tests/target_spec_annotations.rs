//! Proof-only `$spec.*` annotations (loop `invariant`/`decreases`, `forall`/`exists`) are never
//! unresolved callees: they must not make a function or its callers target-incompatible.

use sal_core::{ModuleTargetReport, TargetId, TargetIncompatibilityReason as Why, analyze_module_targets, check_module, parse_module};

const SRC: &str = r"
function countUp(n: UInt32) returns UInt32
  effects none
do
  var k: UInt32 = 0
  while k < n
    invariant k <= n
    invariant forall i in 0..k => i < n
    decreases n - k
    k = k + 1
  end
  for j in 0..k
    invariant j < k
    assert(j < n)
  end
  return k
end

function caller(n: UInt32) returns UInt32
  effects none
do
  return countUp(n)
end
";

fn analyze(src: &str) -> ModuleTargetReport {
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    analyze_module_targets(&module)
}

#[test]
fn loop_spec_annotations_are_not_transitive_callees() {
    let report = analyze(SRC);
    for name in ["countUp", "caller"] {
        let symbol = report.functions.get(name).expect("function report");
        for target in TargetId::ALL {
            let spec_reasons: Vec<_> = symbol
                .reasons(target)
                .iter()
                .filter(|why| matches!(why, Why::TransitiveCallee(callee) if callee.starts_with("$spec.")))
                .collect();
            assert!(spec_reasons.is_empty(), "{name} on {target:?}: {symbol}");
        }
        for target in [TargetId::Wasm, TargetId::Native] {
            assert!(symbol.is_compatible(target), "{name} on {target:?}: {symbol}");
        }
    }
    let caller = report.functions.get("caller").expect("caller report");
    assert!(caller.is_compatible(TargetId::Wasm), "{caller}");
}
