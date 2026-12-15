#![no_main]

use libfuzzer_sys::fuzz_target;
use sal_codegen::{TARGET_SPECS, emit_module};
use sal_core::{check_module, parse_module};

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };
    let Ok(module) = parse_module(src) else {
        return;
    };
    if check_module(&module).is_ok() {
        for target in TARGET_SPECS.iter().filter_map(|s| s.emit_target) {
            let _ = emit_module(&module, target);
        }
    }
});
