//! Differential JIT-vs-WASM check for the 28 `f32*`/`f64*` float-math builtins.
//!
//! Tier 1 (sqrt/abs/floor/ceil/trunc/min/max) must agree bit-for-bit (any NaN
//! matches any NaN); Tier 2 transcendentals must agree within 1e-5 relative for
//! `Float32` and 1e-10 relative for `Float64`. The WASM module must import nothing.

mod common;

use common::{check_sal, encode_hex, lock_and_reset, node_available, parse_wasm_sections, run_node_stdin};
use sal_native::{compile_module_native, compile_module_wasm};
use std::fmt::Write as _;

const UNARY: [&str; 10] = ["Sqrt", "Abs", "Floor", "Ceil", "Trunc", "Sin", "Cos", "Tan", "Exp", "Ln"];
const BINARY: [&str; 4] = ["Min", "Max", "Atan2", "Pow"];
const EXACT: [&str; 7] = ["Sqrt", "Abs", "Floor", "Ceil", "Trunc", "Min", "Max"];

const UNARY_INPUTS: [f64; 22] = [
    0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 1.5, -1.5, 2.5, -2.75, 0.1, -0.3, std::f64::consts::PI, 7.25, -12.625, 42.0,
    1234.567, -98_765.432, 1.0e5, 1.0e-7, 88.0, -700.5,
];

const SPECIAL_INPUTS: [f64; 4] = [f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 1.0e300];
const BINARY_INPUTS: [f64; 13] = [0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 2.0, -2.0, 2.5, -3.0, 10.0, -7.75, 123.456];

const BINARY_SPECIAL: [(f64, f64); 10] = [
    (f64::INFINITY, 1.0),
    (1.0, f64::NEG_INFINITY),
    (f64::NAN, 2.0),
    (2.0, f64::NAN),
    (f64::INFINITY, f64::INFINITY),
    (-8.0, 1.0 / 3.0),
    (1.0e-3, 50.0),
    (0.5, -30.0),
    (-1.0, f64::INFINITY),
    (1.0e10, 0.5),
];

fn name(wide: bool, stem: &str) -> String {
    format!("{}{stem}", if wide { "f64" } else { "f32" })
}

fn wrapper_source() -> String {
    let mut src = String::new();
    for wide in [false, true] {
        let ty = if wide { "Float64" } else { "Float32" };
        for stem in UNARY {
            let n = name(wide, stem);
            let _ = writeln!(src, "function w{n}(a: {ty}) returns {ty}\n  effects none\ndo\n  return {n}(a)\nend\n");
        }
        for stem in BINARY {
            let n = name(wide, stem);
            let _ = writeln!(
                src,
                "function w{n}(a: {ty}, b: {ty}) returns {ty}\n  effects none\ndo\n  return {n}(a, b)\nend\n"
            );
        }
    }
    src
}

struct Case {
    func: String,
    wide: bool,
    exact: bool,
    args: Vec<f64>,
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for wide in [false, true] {
        for stem in UNARY {
            for &a in UNARY_INPUTS.iter().chain(SPECIAL_INPUTS.iter()) {
                out.push(Case { func: format!("w{}", name(wide, stem)), wide, exact: EXACT.contains(&stem), args: vec![a] });
            }
        }
        for stem in BINARY {
            let pairs = BINARY_INPUTS
                .iter()
                .flat_map(|&a| BINARY_INPUTS.iter().map(move |&b| (a, b)))
                .chain(BINARY_SPECIAL.iter().copied());
            for (a, b) in pairs {
                out.push(Case {
                    func: format!("w{}", name(wide, stem)),
                    wide,
                    exact: EXACT.contains(&stem),
                    args: vec![a, b],
                });
            }
        }
    }
    out
}

#[allow(clippy::cast_possible_truncation)]
fn narrow(v: f64) -> f32 {
    v as f32
}

fn bits_hex(wide: bool, v: f64) -> String {
    if wide { format!("{:016x}", v.to_bits()) } else { format!("{:08x}", narrow(v).to_bits()) }
}

fn parse_bits(wide: bool, hex: &str) -> f64 {
    if wide {
        f64::from_bits(u64::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("bad f64 hex {hex}: {e}")))
    } else {
        f64::from(f32::from_bits(u32::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("bad f32 hex {hex}: {e}"))))
    }
}

/// WASM trig uses Cody-Waite reduction, accurate for |x| < 2^20 * pi/2; beyond
/// that it only promises a finite value in range (documented in `kernels.rs`).
const TRIG_REDUCTION_LIMIT: f64 = 1_647_099.0;

fn huge_trig(case: &Case) -> bool {
    ["Sin", "Cos", "Tan"].iter().any(|t| case.func.ends_with(t))
        && parse_bits(case.wide, &bits_hex(case.wide, case.args[0])).is_finite()
        && case.args[0].abs() > TRIG_REDUCTION_LIMIT
}

fn agrees(case: &Case, jit: f64, wasm: f64) -> bool {
    if huge_trig(case) {
        return wasm.is_finite() && (case.func.ends_with("Tan") || wasm.abs() <= 1.0);
    }
    if jit.is_nan() || wasm.is_nan() {
        return jit.is_nan() && wasm.is_nan();
    }
    if case.exact {
        return bits_hex(case.wide, jit) == bits_hex(case.wide, wasm);
    }
    if jit == wasm {
        return true;
    }
    if jit.is_infinite() || wasm.is_infinite() {
        return false;
    }
    let tol = if case.wide { 1e-10 } else { 1e-5 };
    let scale = jit.abs().max(wasm.abs());
    // Results that are tiny compared to the f32/f64 epsilon of their inputs
    // (e.g. sin(pi)) are compared absolutely.
    (jit - wasm).abs() <= tol * scale.max(if case.wide { 1e-14 } else { 1e-6 })
}

fn jit_results(module: &sal_core::ast::Module, cases: &[Case]) -> Vec<f64> {
    let compiled = compile_module_native(module).unwrap_or_else(|e| panic!("JIT compile failed: {e:?}"));
    cases
        .iter()
        .map(|c| {
            let r = if c.wide {
                compiled.call_f64(&c.func, &c.args)
            } else {
                let args: Vec<f32> = c.args.iter().map(|&a| narrow(a)).collect();
                compiled.call_f32(&c.func, &args).map(f64::from)
            };
            r.unwrap_or_else(|e| panic!("JIT call {} {:?} failed: {e:?}", c.func, c.args))
        })
        .collect()
}

const NODE_DRIVER: &str = "\
const lines = require('fs').readFileSync(0, 'utf8').trim().split('\\n');\n\
const bytes = Uint8Array.from(Buffer.from(lines[0], 'hex'));\n\
const dv = new DataView(new ArrayBuffer(8));\n\
const dec = (w, h) => { if (w) { dv.setBigUint64(0, BigInt('0x' + h)); return dv.getFloat64(0); }\n\
  dv.setUint32(0, parseInt(h, 16)); return dv.getFloat32(0); };\n\
const enc = (w, v) => { if (w) { dv.setFloat64(0, v); return dv.getBigUint64(0).toString(16).padStart(16, '0'); }\n\
  dv.setFloat32(0, v); return dv.getUint32(0).toString(16).padStart(8, '0'); };\n\
WebAssembly.instantiate(bytes, {}).then(({ instance }) => {\n\
  const out = [];\n\
  for (const line of lines.slice(1)) {\n\
    const [f, w, ...hs] = line.split(' ');\n\
    const wide = w === '1';\n\
    out.push(enc(wide, instance.exports[f](...hs.map((h) => dec(wide, h)))));\n\
  }\n\
  console.log(out.join('\\n'));\n\
}).catch((err) => { console.error(err); process.exit(1); });\n";

fn wasm_results(bytes: &[u8], cases: &[Case]) -> Vec<f64> {
    let mut payload = encode_hex(bytes);
    for c in cases {
        let _ = write!(payload, "\n{} {}", c.func, u8::from(c.wide));
        for &a in &c.args {
            let _ = write!(payload, " {}", bits_hex(c.wide, a));
        }
    }
    let stdout = run_node_stdin(NODE_DRIVER, &payload, "wasm_float_math");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), cases.len(), "node returned wrong number of results");
    cases.iter().zip(lines).map(|(c, h)| parse_bits(c.wide, h.trim())).collect()
}

#[test]
fn float_math_jit_matches_wasm() {
    let _guard = lock_and_reset();
    let module = check_sal(&wrapper_source());
    let artifact = compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM compile failed: {e:?}"));
    let sections = parse_wasm_sections(&artifact.bytes);
    assert!(sections.iter().all(|&(id, _)| id != 2), "float math must not import anything: {sections:?}");
    let cases = cases();
    assert!(cases.len() > 1000, "expected a broad sweep, got {}", cases.len());
    let jit = jit_results(&module, &cases);
    if !node_available() {
        eprintln!("node unavailable; skipping WASM half of float-math differential");
        return;
    }
    let wasm = wasm_results(&artifact.bytes, &cases);
    let mut failures = Vec::new();
    for ((c, &j), &w) in cases.iter().zip(&jit).zip(&wasm) {
        if !agrees(c, j, w) {
            failures.push(format!("{}({:?}): jit={j:e} wasm={w:e}", c.func, c.args));
        }
    }
    assert!(failures.is_empty(), "{} mismatches:\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn float_math_helpers_are_lazy() {
    let _guard = lock_and_reset();
    let exact = check_sal(
        "function r(a: Float64, b: Float32) returns Float64\n  effects none\ndo\n  \
         return f64Sqrt(a) + f64Min(a, 1.0) + (f32Floor(b) as Float64)\nend\n",
    );
    let trig = check_sal(
        "function r(a: Float64, b: Float32) returns Float64\n  effects none\ndo\n  \
         return f64Sqrt(a) + f64Min(a, 1.0) + (f32Floor(b) as Float64) + f64Sin(a)\nend\n",
    );
    let small = compile_module_wasm(&exact).unwrap_or_else(|e| panic!("{e:?}")).bytes;
    let big = compile_module_wasm(&trig).unwrap_or_else(|e| panic!("{e:?}")).bytes;
    assert!(parse_wasm_sections(&small).iter().all(|&(id, _)| id != 2));
    assert!(parse_wasm_sections(&big).iter().all(|&(id, _)| id != 2));
    assert!(big.len() > small.len() + 200, "sin should pull in its kernel: {} vs {}", big.len(), small.len());
    assert!(small.len() < 400, "Tier 1 ops must be single opcodes, module was {} bytes", small.len());
}
