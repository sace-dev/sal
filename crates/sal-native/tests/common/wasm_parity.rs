#![allow(dead_code)]
//! JIT <-> WebAssembly differential execution: compile one SAL source with the Cranelift JIT and
//! the WASM 1.0 backend, run the same export on both, and require the same value or the same trap.
//! Every heap container (`String`, `Bytes`, `Own`, `List`, `Map` / `Set`, `Queue` / `Pool`) pins
//! each operation against the JIT with these helpers as it lands on WASM.
//!
//! The JIT side calls through `CompiledModule::call_i64` (every parameter and the result an
//! `Int` / `Int64` / heap handle) or `call_i32` (all `Int32`); give mixed-width functions an
//! `Int`-typed wrapper. The WASM side runs in Node.js through `run_wasm_with_runtime`
//! (`Decimal128` host imports wired to `sal_native::runtime`); without Node only the JIT runs.

use super::{check_sal, encode_hex, lock_and_reset, node_available, run_node_stdin};
use sal_native::runtime::{sal_rt_bytes_get, sal_rt_bytes_len, sal_rt_str_byte_at, sal_rt_str_len};
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{CompiledModule, JitError, WasmArtifact, WasmError, compile_module_native, compile_module_wasm};

/// What one call produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Value(i64),
    Trap,
}

/// One SAL source compiled for both backends.
pub struct JitWasmPair {
    pub jit: CompiledModule,
    pub wasm: WasmArtifact,
}

impl JitWasmPair {
    pub fn new(src: &str) -> Self {
        let module = check_sal(src);
        let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("Cranelift JIT: {e}\n{src}"));
        let wasm = compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM: {e}\n{src}"));
        Self { jit, wasm }
    }

    /// `fn_name(args)` on the JIT (`i64` signature first, then all-`i32`).
    pub fn jit_outcome(&self, fn_name: &str, args: &[i64]) -> Outcome {
        let _guard = lock_and_reset();
        let res = match self.jit.call_i64(fn_name, args) {
            Err(JitError::SignatureMismatch { .. }) => {
                let narrow: Vec<i32> = args
                    .iter()
                    .map(|&a| i32::try_from(a).unwrap_or_else(|_| panic!("{fn_name}: arg {a} is not an Int32")))
                    .collect();
                self.jit.call_i32(fn_name, &narrow).map(i64::from)
            }
            other => other,
        };
        match res {
            Ok(v) => Outcome::Value(v),
            Err(JitError::RuntimeTrap { .. }) => Outcome::Trap,
            Err(e) => panic!("JIT {fn_name}{args:?}: {e}"),
        }
    }

    /// `fn_name(args)` on WASM, or `None` when Node.js is unavailable.
    pub fn wasm_outcome(&self, fn_name: &str, args: &[i64]) -> Option<Outcome> {
        if !node_available() {
            eprintln!("skipping WASM half of {fn_name}{args:?}: node not found");
            return None;
        }
        let _guard = lock_and_reset();
        match run_wasm_with_runtime(&self.wasm.bytes, fn_name, args) {
            Ok(v) => Some(Outcome::Value(v)),
            Err(WasmError::Trap { .. }) => Some(Outcome::Trap),
            Err(e) => panic!("WASM {fn_name}{args:?}: {e}"),
        }
    }

    /// Both backends agree on `fn_name(args)`; returns the JIT outcome.
    pub fn assert_same(&self, fn_name: &str, args: &[i64]) -> Outcome {
        let jit = self.jit_outcome(fn_name, args);
        if let Some(wasm) = self.wasm_outcome(fn_name, args) {
            assert_eq!(wasm, jit, "WASM diverged from JIT on {fn_name}{args:?}");
        }
        jit
    }

    pub fn assert_i64_eq(&self, fn_name: &str, args: &[i64]) -> i64 {
        match self.assert_same(fn_name, args) {
            Outcome::Value(v) => v,
            Outcome::Trap => panic!("{fn_name}{args:?} trapped on both backends; expected a value"),
        }
    }

    pub fn assert_trap(&self, fn_name: &str, args: &[i64]) {
        assert_eq!(self.assert_same(fn_name, args), Outcome::Trap, "{fn_name}{args:?} must trap");
    }

    /// The heap result of `fn_name(args)` read back through the generated `.wasm.mjs` loader
    /// (`String` as UTF-8, `Bytes` as raw bytes), or `None` without Node.js.
    pub fn wasm_heap_result(&self, fn_name: &str, args: &[i64]) -> Option<Vec<u8>> {
        if !node_available() {
            eprintln!("skipping WASM half of {fn_name}{args:?}: node not found");
            return None;
        }
        let call_args = args.iter().map(|a| format!("{a}n")).collect::<Vec<_>>().join(", ");
        let js = format!(
            "const fs = require('fs');\n\
             const [hex, loaderHex] = fs.readFileSync(0, 'utf8').split('\\n');\n\
             const loaderSrc = Buffer.from(loaderHex.trim(), 'hex').toString('utf8');\n\
             (async () => {{\n\
               const mod = await import('data:text/javascript;base64,' + Buffer.from(loaderSrc).toString('base64'));\n\
               const loaded = await mod.instantiateSal(Uint8Array.from(Buffer.from(hex.trim(), 'hex')));\n\
               const r = loaded.exports[{fn_name:?}]({call_args});\n\
               const out = typeof r === 'string' ? Buffer.from(r, 'utf8') : Buffer.from(r);\n\
               console.log('HEAP ' + out.toString('hex'));\n\
             }})().catch((err) => {{ console.error(err); process.exit(1); }});\n"
        );
        let payload = format!("{}\n{}\n", encode_hex(&self.wasm.bytes), encode_hex(self.wasm.js_loader.as_bytes()));
        let out = run_node_stdin(&js, &payload, "WASM heap result");
        let hex = out.lines().find_map(|l| l.strip_prefix("HEAP ")).unwrap_or_else(|| panic!("no HEAP line: {out}"));
        Some(decode_hex(hex))
    }

    /// Both backends return the same `String` from `fn_name(args)`; returns it.
    pub fn assert_str_eq(&self, fn_name: &str, args: &[i64]) -> String {
        let jit = jit_string(&self.jit, fn_name, args);
        if let Some(wasm) = self.wasm_heap_result(fn_name, args) {
            assert_eq!(String::from_utf8_lossy(&wasm), String::from_utf8_lossy(&jit), "{fn_name}{args:?}");
        }
        String::from_utf8(jit).unwrap_or_else(|e| panic!("JIT {fn_name}{args:?} returned invalid UTF-8: {e}"))
    }

    /// Both backends return the same `Bytes` from `fn_name(args)`; returns them.
    pub fn assert_bytes_eq(&self, fn_name: &str, args: &[i64]) -> Vec<u8> {
        let jit = jit_bytes(&self.jit, fn_name, args);
        if let Some(wasm) = self.wasm_heap_result(fn_name, args) {
            assert_eq!(wasm, jit, "WASM diverged from JIT on {fn_name}{args:?}");
        }
        jit
    }
}

/// UTF-8 bytes of the `String` that `fn_name(args)` returns on the JIT.
pub fn jit_string(jit: &CompiledModule, fn_name: &str, args: &[i64]) -> Vec<u8> {
    let _guard = lock_and_reset();
    let h = jit.call_i64(fn_name, args).unwrap_or_else(|e| panic!("JIT {fn_name}{args:?}: {e}"));
    (0..sal_rt_str_len(h)).map(|i| u8::try_from(sal_rt_str_byte_at(h, i)).unwrap_or(0xFF)).collect()
}

/// Bytes of the `Bytes` value that `fn_name(args)` returns on the JIT.
pub fn jit_bytes(jit: &CompiledModule, fn_name: &str, args: &[i64]) -> Vec<u8> {
    let _guard = lock_and_reset();
    let h = jit.call_i64(fn_name, args).unwrap_or_else(|e| panic!("JIT {fn_name}{args:?}: {e}"));
    (0..sal_rt_bytes_len(h)).map(|i| u8::try_from(sal_rt_bytes_get(h, i)).unwrap_or(0xFF)).collect()
}

fn decode_hex(hex: &str) -> Vec<u8> {
    (0..hex.len() / 2)
        .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap_or_else(|e| panic!("bad hex {hex}: {e}")))
        .collect()
}

/// `fn_name(args)` returns the same `i64` on the JIT and on WASM; returns it.
pub fn assert_jit_wasm_i64_eq(src: &str, fn_name: &str, args: &[i64]) -> i64 {
    JitWasmPair::new(src).assert_i64_eq(fn_name, args)
}

/// `fn_name(args)` traps on both the JIT and WASM.
pub fn assert_jit_wasm_trap(src: &str, fn_name: &str, args: &[i64]) {
    JitWasmPair::new(src).assert_trap(fn_name, args);
}

/// `fn_name(args)` returns the same `String` on the JIT and through the WASM loader.
pub fn assert_jit_wasm_str_eq(src: &str, fn_name: &str, args: &[i64]) -> String {
    JitWasmPair::new(src).assert_str_eq(fn_name, args)
}

/// `fn_name(args)` returns the same `Bytes` on the JIT and through the WASM loader.
pub fn assert_jit_wasm_bytes_eq(src: &str, fn_name: &str, args: &[i64]) -> Vec<u8> {
    JitWasmPair::new(src).assert_bytes_eq(fn_name, args)
}
