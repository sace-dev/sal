mod common;

use common::{TempDir, build_hosted_prog, check_sal, node_available, run_node_wasm};
use sal_codegen::aot::link_c_harness;
use sal_codegen::jit::run_module_tests_native;
use sal_codegen::{
    EmitTarget, compile_module_native, compile_module_object, compile_module_wasm,
    emit_module, emit_module_llvm_ir,
};
use std::fs;
use std::process::Command;

const MULTI_TARGET_SRC: &str = "\
function targetTag(x: UInt32) returns UInt32
  effects none
  requires x <= 1000
  ensures result >= x and result <= x + 100
default
  return x + 1
target(native)
  return x + 2
target(wasm)
  return x + 3
target(c)
  return x + 4
end

test \"native jit runs target(native) override\"
  assertEq(targetTag(10), 12)
end
";

#[test]
fn native_jit_aot_llvm_wasm_c_and_default_targets_execute_their_own_bodies() {
    let module = check_sal(MULTI_TARGET_SRC);

    // 1. Native Cranelift JIT executes `target(native)` (+ 2).
    let jit = compile_module_native(&module).expect("JIT compile");
    assert_eq!(jit.call_u32("targetTag", &[10]).expect("JIT call"), 12);

    // Native `sal test` runner also executes `target(native)` (+ 2).
    let outcomes = run_module_tests_native(&module).expect("run_module_tests_native");
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].1.is_ok(), "test outcome: {:?}", outcomes[0]);

    // 2. Native Cranelift AOT object executes `target(native)` (+ 2).
    let dir = TempDir::new("p2_target_overrides");
    let obj = compile_module_object(&module).expect("AOT compile");
    let obj_path = dir.path().join("target_tag.o");
    fs::write(&obj_path, &obj.object_bytes).expect("write AOT object");
    let exe_path = dir.path().join("aot_driver");
    let aot_main = r#"
#include <stdint.h>
#include <stdio.h>
extern uint32_t targetTag(uint32_t x);
int main(void) {
    printf("%u\n", targetTag(10u));
    return 0;
}
"#;
    link_c_harness(&obj_path, aot_main, &exe_path).expect("link AOT harness");
    let aot_out = Command::new(&exe_path).output().expect("run AOT binary");
    assert!(aot_out.status.success());
    assert_eq!(String::from_utf8_lossy(&aot_out.stdout).trim(), "12");

    // 3. Native LLVM IR compiles cleanly with `target(native)` (+ 2).
    let llvm_ir = emit_module_llvm_ir(&module, Some(&["targetTag"])).expect("LLVM IR");
    assert!(llvm_ir.contains("targetTag"), "LLVM IR missing targetTag");

    // 4. WebAssembly executes `target(wasm)` (+ 3).
    let wasm = compile_module_wasm(&module).expect("WASM compile");
    if node_available() {
        run_node_wasm(
            &wasm.bytes,
            "const r = e.targetTag(10); if (r !== 13) throw new Error('expected 13, got ' + r);",
        );
    }

    // 5. C11 emitter executes `target(c)` (+ 4).
    let c_src = emit_module(&module, EmitTarget::C).expect("emit C");
    let c_driver = format!(
        "{c_src}\n#include <stdio.h>\nint main(void) {{ printf(\"%u\\n\", targetTag(10u)); return 0; }}\n"
    );
    let c_bin = build_hosted_prog(dir.path(), "c_target.c", &c_driver, "cc", &["-std=c11", "-O0"]);
    let c_out = Command::new(&c_bin).output().expect("run C binary");
    assert!(c_out.status.success());
    assert_eq!(String::from_utf8_lossy(&c_out.stdout).trim(), "14");

    // 6. Unoverridden Rust target executes `default` (+ 1).
    let rust_src = emit_module(&module, EmitTarget::Rust).expect("emit Rust");
    let rust_driver = format!("{rust_src}\nfn main() {{ println!(\"{{}}\", targetTag(10u32)); }}\n");
    let rust_bin = build_hosted_prog(dir.path(), "rust_target.rs", &rust_driver, "rustc", &["--edition", "2024"]);
    let rust_out = Command::new(&rust_bin).output().expect("run Rust binary");
    assert!(rust_out.status.success());
    assert_eq!(String::from_utf8_lossy(&rust_out.stdout).trim(), "11");

    // 7. Unoverridden JS target executes `default` (+ 1).
    let js_src = emit_module(&module, EmitTarget::Js).expect("emit JS");
    if node_available() {
        fs::write(dir.path().join("mod.mjs"), &js_src).expect("write JS");
        fs::write(
            dir.path().join("run.mjs"),
            "import { targetTag } from './mod.mjs';\nconsole.log(String(targetTag(10n)));\n",
        )
        .expect("write JS driver");
        let js_out = Command::new("node")
            .arg(dir.path().join("run.mjs"))
            .output()
            .expect("run JS");
        assert!(js_out.status.success(), "stderr: {}", String::from_utf8_lossy(&js_out.stderr));
        assert_eq!(String::from_utf8_lossy(&js_out.stdout).trim(), "11");
    }

    // 8. Remaining unoverridden emitters (Swift, Kotlin, WGSL, ST) emit cleanly using `default`.
    for target in [EmitTarget::Swift, EmitTarget::Kotlin, EmitTarget::Wgsl, EmitTarget::St] {
        let emitted = emit_module(&module, target)
            .unwrap_or_else(|e| panic!("emit {target:?} failed: {e}"));
        assert!(!emitted.is_empty(), "{target:?} produced empty output");
    }
}

#[test]
fn wgsl_override_bypasses_64bit_default_body_during_emission() {
    let src = "\
function maskLow(x: UInt32) returns UInt32
  effects none
default
  let wide: Int64 = x as Int64
  return (wide & 255) as UInt32
target(wgsl)
  return x & 255
end
";
    let module = check_sal(src);
    let wgsl = emit_module(&module, EmitTarget::Wgsl).expect("WGSL override must lower cleanly");
    assert!(wgsl.contains("maskLow"), "WGSL output:\n{wgsl}");

    // Native still runs `default` (since no `target(native)` override is declared).
    let jit = compile_module_native(&module).expect("JIT compile");
    assert_eq!(jit.call_u32("maskLow", &[0x1234]).expect("JIT call"), 0x34);
}
