//! `FIR` verifies only pure and `effects [alloc]` functions: rejecting any other effectful
//! function names the declared and disallowed effects and hints the helper extraction.

use sal_core::{check_module, parse_module};
use sal_mir::fir::lower_fir_fn;
use sal_mir::spec::lower_module_to_spec_mir;

/// The `FIR` lowering error of `name` in `src` (which must check cleanly).
fn fir_error(src: &str, name: &str) -> String {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = check_module(&module) {
        panic!("check: {:#?}\n{src}", e.diagnostics);
    }
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    match lower_fir_fn(&spec, name) {
        Err(e) => e.to_string(),
        Ok(f) => panic!("`{name}` must not lower to FIR: {f:?}"),
    }
}

#[test]
fn fir_rejects_io_naming_the_disallowed_effect() {
    let src = "function noisy(x: Int) returns Int effects [alloc, io]\ndo\n  return x\nend\n";
    let msg = fir_error(src, "noisy");
    assert!(msg.contains("declaring `effects [alloc, io]`") && msg.contains("disallowed: `io`)"), "{msg}");
    assert!(msg.contains("FIR verifies pure and `effects [alloc]` functions"), "{msg}");
    assert!(msg.contains("extract the pure / `effects [alloc]` core into a helper function"), "{msg}");
    assert!(msg.ends_with("(in `noisy`)"), "{msg}");

    let io_only = "function logged(x: Int) returns Int effects [io, net]\ndo\n  return x\nend\n";
    let msg = fir_error(io_only, "logged");
    assert!(msg.contains("declaring `effects [io, net]`") && msg.contains("disallowed: `io`, `net`)"), "{msg}");
}

#[test]
fn fir_still_lowers_pure_and_alloc_only_functions() {
    let src = "function p(x: Int) returns Int\ndo\n  return x\nend\n\
function a(x: Int) returns Int effects [alloc]\ndo\n  return x\nend\n";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    for name in ["p", "a"] {
        lower_fir_fn(&spec, name).unwrap_or_else(|e| panic!("`{name}` lowers to FIR: {e}"));
    }
}
