//! WGSL lowering of the float-math builtins and `gpuSample{R,G,B,A}` texture reads, plus the
//! fail-closed rejection of texture reads on every CPU emitter.

mod common;

use common::{assert_emit_unsupported, check_sal, emit_checked};
use sal_emit::EmitTarget;

const SHADER_SAL: &str = "\
function shade(u: Float32, v: Float32) returns Float32\n  effects none\ndo\n\
  let r: Float32 = gpuSampleR(u, v)\n  let g: Float32 = gpuSampleG(u, v)\n\
  let b: Float32 = gpuSampleB(u, v)\n  let a: Float32 = gpuSampleA(u, v)\n\
  let d: Float32 = f32Sqrt(u * u + v * v) + f32Sin(u) * f32Cos(v) + f32Exp(u * 0.5)\n\
  let e: Float32 = f32Pow(f32Max(r, 0.001), 2.2) + f32Atan2(v, u) + f32Floor(g * 4.0) + f32Min(b, a)\n\
  return d + e\nend\n";

const PURE_SAL: &str = "\
function wave(x: Float32, y: Float32) returns Float32\n  effects none\ndo\n\
  return f32Abs(x) + f32Ceil(y) + f32Trunc(x) + f32Tan(y) + f32Ln(f32Abs(x) + 1.0)\nend\n";

const CPU_TARGETS: [(EmitTarget, &str); 6] = [
    (EmitTarget::C, "c"),
    (EmitTarget::Rust, "rust"),
    (EmitTarget::Swift, "swift"),
    (EmitTarget::Kotlin, "kotlin"),
    (EmitTarget::Js, "js"),
    (EmitTarget::St, "st"),
];

#[test]
fn wgsl_lowers_float_math_and_texture_samples() {
    let wgsl = emit_checked(SHADER_SAL, EmitTarget::Wgsl);
    for needle in [
        "@group(1) @binding(0) var sal_tex: texture_2d<f32>;",
        "@group(1) @binding(1) var sal_samp: sampler;",
        "sqrt(",
        "sin(",
        "cos(",
        "exp(",
        "pow(",
        "atan2(",
        "floor(",
        "min(",
        "max(",
    ] {
        assert!(wgsl.contains(needle), "missing `{needle}`:\n{wgsl}");
    }
    for ch in ['r', 'g', 'b', 'a'] {
        let needle = format!("textureSampleLevel(sal_tex, sal_samp, vec2<f32>(u, v), 0.0).{ch}");
        assert!(wgsl.contains(&needle), "missing `{needle}`:\n{wgsl}");
    }
    common::naga_validate_if_available(&wgsl);
}

#[test]
fn wgsl_omits_texture_bindings_without_samples() {
    let wgsl = emit_checked(PURE_SAL, EmitTarget::Wgsl);
    assert!(!wgsl.contains("sal_tex"), "texture bindings must be lazy:\n{wgsl}");
    for needle in ["abs(", "ceil(", "trunc(", "tan(", "log("] {
        assert!(wgsl.contains(needle), "missing `{needle}`:\n{wgsl}");
    }
    common::naga_validate_if_available(&wgsl);
}

#[test]
fn cpu_emitters_reject_texture_samples() {
    let module = check_sal(SHADER_SAL);
    for (target, tname) in CPU_TARGETS {
        assert_emit_unsupported(&module, target, tname, "gpuSample");
    }
}

#[test]
fn cpu_emitters_spell_float_math() {
    let expected: [(EmitTarget, &[&str]); 6] = [
        (EmitTarget::C, &["#include <math.h>", "fabsf(", "ceilf(", "truncf(", "tanf(", "logf("]),
        (EmitTarget::Rust, &["f32::abs(", "f32::ceil(", "f32::trunc(", "f32::tan(", "f32::ln("]),
        (EmitTarget::Swift, &["import Foundation", "rounded(.up)", "rounded(.towardZero)", "tan(", "log("]),
        (EmitTarget::Kotlin, &["kotlin.math.abs(", "kotlin.math.ceil(", "kotlin.math.truncate(", "kotlin.math.ln("]),
        (EmitTarget::Js, &["Math.fround(Math.abs(", "Math.ceil(", "Math.trunc(", "Math.tan(", "Math.log("]),
        (EmitTarget::St, &["ABS(", "SAL_CEIL_REAL(", "SAL_TRUNC_REAL(", "TAN(", "LN("]),
    ];
    for (target, needles) in expected {
        let out = emit_checked(PURE_SAL, target);
        for needle in needles {
            assert!(out.contains(needle), "{target:?}: missing `{needle}`:\n{out}");
        }
    }
}

#[test]
fn wgsl_rejects_float64_math() {
    let module = check_sal("function w(x: Float64) returns Float64\n  effects none\ndo\n  return f64Sqrt(x)\nend\n");
    assert!(sal_emit::emit_module(&module, EmitTarget::Wgsl).is_err(), "WGSL has no f64 math");
}
