mod common;

use common::check_sal;
use sal_codegen::{EmitTarget, compile_module_native, emit_module};
use sal_core::parse_module;

#[test]
fn executes_bank_natively_via_cranelift() {
    let module = check_sal(include_str!("../../../examples/bank.sal"));

    let compiled = compile_module_native(&module).expect("compile native");
    assert_eq!(compiled.call_i64("transferDemo", &[1000, 250]).unwrap(), 250);
    assert_eq!(compiled.call_i64("transferDemo", &[100, 250]).unwrap(), -2);
    assert_eq!(compiled.call_i64("transferDemo", &[100, -5]).unwrap(), -1);
    assert_eq!(compiled.call_i64("fibonacci", &[40]).unwrap(), 102_334_155);
}

#[test]
fn executes_plc_interlock_natively() {
    let module = check_sal(include_str!("../../../examples/plc_interlock.sal"));

    let compiled = compile_module_native(&module).expect("compile native");
    // E-stop active => motor MUST stay off
    assert_eq!(
        compiled
            .call_i64("pressMotorAllowed", &[1, 1, 1, 50, 100])
            .unwrap(),
        0
    );
    // Overpressure => motor MUST stay off
    assert_eq!(
        compiled
            .call_i64("pressMotorAllowed", &[0, 1, 1, 120, 100])
            .unwrap(),
        0
    );
    // Safe + guard closed + start pressed => motor runs
    assert_eq!(
        compiled
            .call_i64("pressMotorAllowed", &[0, 1, 1, 80, 100])
            .unwrap(),
        1
    );
}

#[test]
fn emits_all_six_targets() {
    let bank = parse_module(include_str!("../../../examples/bank.sal")).unwrap();
    let plc = parse_module(include_str!("../../../examples/plc_interlock.sal")).unwrap();

    let c_out = emit_module(&bank, EmitTarget::C).expect("emit C");
    assert!(c_out.contains("Account *restrict from"));
    assert!(c_out.contains("int64_t applyTransfer"));

    let rs_out = emit_module(&bank, EmitTarget::Rust).expect("emit Rust");
    assert!(rs_out.contains("from: &mut Account"));

    let swift_out = emit_module(&bank, EmitTarget::Swift).expect("emit Swift");
    assert!(swift_out.contains("from: inout Account"));

    let kt_out = emit_module(&bank, EmitTarget::Kotlin).expect("emit Kotlin");
    assert!(kt_out.contains("data class Account"));

    let js_out = emit_module(&bank, EmitTarget::Js).expect("emit JS");
    assert!(js_out.contains("export function transferDemo"));

    let st_out = emit_module(&plc, EmitTarget::St).expect("emit ST");
    assert!(st_out.contains("FUNCTION pressScan : PressOutputs"));
    assert!(st_out.contains("END_FUNCTION"));
}

#[test]
fn jit_entry_compilation_skips_unreachable_helpers() {
    let src = r#"
extern function hostOnlyHook(v: Int) returns Int effects [ffi]

function deadArrayHelper(buf: Array<UInt8, 4>) returns UInt8
  effects none
do
  return arrayGet(buf, 0)
end

function deadExternHelper(x: Int) returns Int
  effects [ffi]
do
  return hostOnlyHook(x)
end

function contractHelper(x: Int) returns Bool
  effects none
do
  return x >= 0
end

function liveHelper(x: Int) returns Int
  effects none
  requires contractHelper(x)
do
  return x * 3 + 1
end

function packetSelfTest() returns Int
  effects none
do
  return liveHelper(14)
end
"#;
    let module = check_sal(src);

    // Full-module lowering still checks every item (including dead extern/array helpers).
    assert!(compile_module_native(&module).is_err());

    // Entrypoint-scoped JIT lowers only functions/externs reachable from `packetSelfTest`.
    let compiled = sal_codegen::jit::compile_module_native_for_entry(&module, "packetSelfTest")
        .expect("compile reachable entry");
    assert_eq!(compiled.call_i64("packetSelfTest", &[]).unwrap(), 43);
    assert!(!compiled.function_names().contains(&"deadArrayHelper"));
    assert!(!compiled.function_names().contains(&"deadExternHelper"));
    assert!(compiled.function_names().contains(&"liveHelper"));
    assert!(compiled.function_names().contains(&"contractHelper"));

    // Missing entrypoint returns FunctionNotFound cleanly.
    let err = sal_codegen::jit::compile_module_native_for_entry(&module, "noSuchEntry")
        .err()
        .expect("missing entry must fail");
    assert!(matches!(err, sal_codegen::JitError::FunctionNotFound(ref n) if n == "noSuchEntry"));
}
