//! Layer 1 cross-target keyword & builtin collision verification matrix.
//!
//! Verifies SAL modules using identifiers that collide with reserved keywords, built-in types,
//! or standard library functions in target languages across all 7 source emitters (`C`, `Rust`,
//! `Swift`, `Kotlin`, `Js`, `Wgsl`, `St`), compiling with whichever real toolchains are installed.

mod common;

use common::{TempDir, check_sal, require_matiec};
use sal_emit::{EmitTarget, emit_module};
use sal_core::{check_module, parse_module};
use std::fs;
use std::process::{Command, Output};

const ST_COLLIDING_NAMES: &[&str] = &[
    "mid", "exp", "step", "dt", "min", "max", "len", "limit", "sel", "mux", "abs", "sin", "cos",
    "mod", "time", "date", "action",
];

const KOTLIN_HARD_KEYWORDS: &[&str] = &[
    "val", "var", "object", "when", "in", "is", "class", "package", "super", "this", "throw",
    "typealias", "typeof",
];

const CROSS_TARGET_KEYWORDS: &[&str] = &[
    "default", "switch", "register", "restrict", "auto", "signed", "unsigned", "volatile", "goto",
    "sizeof", "static", "const", "self", "impl", "trait", "pub", "ref", "move", "loop", "guard",
    "defer", "protocol", "actor", "yield", "delete", "export", "import", "new", "void", "typeof",
    "mid", "exp", "step", "dt", "val", "object", "in", "is", "class", "vec2", "vec3", "vec4",
    "mat4x4", "array", "atomic", "ptr", "sampler", "texture_2d",
];

// Newly discovered unescaped target keywords tracked for Stage A emitter escaping follow-up.
// Every keyword NOT in a target's pending list MUST compile with exit 0 under its real toolchain.
const PENDING_C_ESCAPES: &[&str] = &[];

const PENDING_RUST_ESCAPES: &[&str] = &[];
const PENDING_JS_ESCAPES: &[&str] = &[];
const PENDING_SWIFT_ESCAPES: &[&str] = &[];
const PENDING_WGSL_ESCAPES: &[&str] = &[];

const ALL_SOURCE_TARGETS: [EmitTarget; 7] = [
    EmitTarget::C,
    EmitTarget::Rust,
    EmitTarget::Swift,
    EmitTarget::Kotlin,
    EmitTarget::Js,
    EmitTarget::Wgsl,
    EmitTarget::St,
];

fn compile_target(tools: &common::HostToolchains, target: EmitTarget, src: &str, label: &str) -> Option<Output> {
    match target {
        EmitTarget::C => tools.cc.as_deref().map(|bin| {
            let dir = TempDir::new(&format!("kw_c_{label}"));
            let (c_path, obj_path) = (dir.path().join("prog.c"), dir.path().join("prog.o"));
            fs::write(&c_path, src).expect("write C source");
            Command::new(bin).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-c"])
                .arg(&c_path).arg("-o").arg(&obj_path).output().expect("spawn cc")
        }),
        EmitTarget::Rust => tools.rustc.as_deref().map(|bin| {
            let dir = TempDir::new(&format!("kw_rs_{label}"));
            let (rs_path, rlib_path) = (dir.path().join("prog.rs"), dir.path().join("libprog.rlib"));
            fs::write(&rs_path, src).expect("write Rust source");
            Command::new(bin).args(["--crate-type", "lib", "--edition", "2024", "-D", "warnings"])
                .arg(&rs_path).arg("-o").arg(&rlib_path).output().expect("spawn rustc")
        }),
        EmitTarget::Js => tools.node.as_deref().map(|bin| {
            let dir = TempDir::new(&format!("kw_js_{label}"));
            let js_path = dir.path().join("prog.mjs");
            fs::write(&js_path, src).expect("write JS source");
            Command::new(bin).arg("--check").arg(&js_path).output().expect("spawn node")
        }),
        EmitTarget::Swift => tools.swiftc.as_deref().map(|bin| {
            let dir = TempDir::new(&format!("kw_swift_{label}"));
            let swift_path = dir.path().join("prog.swift");
            fs::write(&swift_path, src).expect("write Swift source");
            Command::new(bin).arg("-typecheck").arg(&swift_path).output().expect("spawn swiftc")
        }),
        EmitTarget::Wgsl => tools.naga.as_deref().map(|bin| {
            let dir = TempDir::new(&format!("kw_wgsl_{label}"));
            let wgsl_path = dir.path().join("shader.wgsl");
            fs::write(&wgsl_path, src).expect("write WGSL source");
            Command::new(bin).arg(&wgsl_path).output().expect("spawn naga")
        }),
        EmitTarget::St => require_matiec().map(|m| m.run_iec2c(src, &format!("kw_{label}"))),
        EmitTarget::Kotlin | EmitTarget::Quint => None,
    }
}

fn is_pending_escape(target: EmitTarget, kw: &str) -> bool {
    let list: &[&str] = match target {
        EmitTarget::C => PENDING_C_ESCAPES,
        EmitTarget::Rust => PENDING_RUST_ESCAPES,
        EmitTarget::Js => PENDING_JS_ESCAPES,
        EmitTarget::Swift => PENDING_SWIFT_ESCAPES,
        EmitTarget::Wgsl => PENDING_WGSL_ESCAPES,
        EmitTarget::Kotlin | EmitTarget::St | EmitTarget::Quint => &[],
    };
    list.contains(&kw)
}

fn single_keyword_probe_sal(kw: &str) -> String {
    format!(
        "record KwBox\n  {kw}: Int32\nend\n\
         function readParam({kw}: Int32, boxIn: KwBox) returns Int32\n  effects none\ndo\n\
           return {kw} + boxIn.{kw}\nend\n\
         function useLocal(boxIn: KwBox) returns Int32\n  effects none\ndo\n\
           var {kw}: Int32 = boxIn.{kw}\n  {kw} = {kw} + 1\n  return {kw}\nend\n\
         function callEntry(x: Int32) returns Int32\n  effects none\ndo\n\
           let b: KwBox = KwBox({kw}: x)\n  return readParam(x, b) + useLocal(b)\nend\n"
    )
}

#[test]
fn iec61131_st_keyword_and_builtin_collision_matrix() {
    let src = "\
record StMetrics\n  mid: Int32\n  exp: Int32\n  step: Int32\n  dt: Int32\n  min: Int32\n  max: Int32\n\
  len: Int32\n  limit: Int32\n  sel: Int32\n  mux: Int32\n  abs: Int32\n  sin: Int32\n  cos: Int32\n\
  mod: Int32\n  time: Int32\n  date: Int32\n  action: Int32\nend\n\
function combineWave(mid: Int32, exp: Int32, step: Int32, dt: Int32, min: Int32, max: Int32, len: Int32, limit: Int32) returns Int32\n\
  effects none\ndo\n  let sel: Int32 = mid + exp + step + dt\n  let mux: Int32 = min + max + len + limit\n  return sel + mux\nend\n\
function combineTrig(abs: Int32, sin: Int32, cos: Int32, mod: Int32, time: Int32, date: Int32, action: Int32) returns Int32\n\
  effects none\ndo\n  var step: Int32 = abs + sin + cos\n  var dt: Int32 = mod + time + date + action\n\
  step = step + 1\n  dt = dt + 1\n  return step + dt\nend\n\
function runStMatrix(m: StMetrics) returns Int32\n  effects none\ndo\n\
  let a: Int32 = combineWave(m.mid, m.exp, m.step, m.dt, m.min, m.max, m.len, m.limit)\n\
  let b: Int32 = combineTrig(m.abs, m.sin, m.cos, m.mod, m.time, m.date, m.action)\n\
  return a + b + m.sel + m.mux\nend\n";
    let module = check_sal(src);
    let st = emit_module(&module, EmitTarget::St).expect("emit ST keyword matrix");
    for name in ST_COLLIDING_NAMES {
        let escaped = format!("sal_{name}");
        assert!(st.contains(&format!("    {escaped} : DINT;")), "ST missing decl `{escaped}`");
        assert!(st.contains(&format!("m.{escaped}")), "ST missing access `m.{escaped}`");
    }
    if let Some(matiec) = require_matiec() {
        let out = matiec.run_iec2c(&st, "kw_matrix");
        assert!(
            out.status.success(),
            "iec2c failed (exit={:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

#[test]
fn kotlin_hard_keyword_collision_matrix() {
    let valid_kt: Vec<&str> = KOTLIN_HARD_KEYWORDS
        .iter()
        .copied()
        .filter(|kw| {
            let probe = single_keyword_probe_sal(kw);
            parse_module(&probe).ok().and_then(|m| check_module(&m).ok()).is_some()
        })
        .collect();
    assert_eq!(valid_kt, KOTLIN_HARD_KEYWORDS, "all Kotlin hard keywords must be valid SAL idents");

    let src = "\
record KtRecord\n  val: Int32\n  var: Int32\n  object: Int32\n  when: Int32\n  in: Int32\n  is: Int32\n\
  class: Int32\n  package: Int32\n  super: Int32\n  this: Int32\n  throw: Int32\n  typealias: Int32\n  typeof: Int32\nend\n\
function combineFirst(val: Int32, var: Int32, object: Int32, when: Int32, in: Int32, is: Int32, class: Int32) returns Int32\n\
  effects none\ndo\n  let package: Int32 = val + var + object + when\n  let super: Int32 = in + is + class\n  return package + super\nend\n\
function combineSecond(package: Int32, super: Int32, this: Int32, throw: Int32, typealias: Int32, typeof: Int32) returns Int32\n\
  effects none\ndo\n  var val: Int32 = package + super + this\n  var object: Int32 = throw + typealias + typeof\n\
  val = val + 1\n  object = object + 1\n  return val + object\nend\n\
function runKtMatrix(r: KtRecord) returns Int32\n  effects none\ndo\n\
  let a: Int32 = combineFirst(r.val, r.var, r.object, r.when, r.in, r.is, r.class)\n\
  let b: Int32 = combineSecond(r.package, r.super, r.this, r.throw, r.typealias, r.typeof)\n\
  return a + b\nend\n";
    let module = check_sal(src);
    let kt = emit_module(&module, EmitTarget::Kotlin).expect("emit Kotlin keyword matrix");
    for kw in &valid_kt {
        let escaped = format!("`{kw}`");
        assert!(kt.contains(&format!("var {escaped}: Int")), "Kotlin missing `{escaped}`:\n{kt}");
        assert!(kt.contains(&format!("r.{escaped}")), "Kotlin missing `r.{escaped}`:\n{kt}");
    }
    let tools = common::HostToolchains::discover_required();
    if let Some(ref kotlinc) = tools.kotlinc {
        let dir = TempDir::new("kw_kt_matrix");
        let (kt_path, jar_path) = (dir.path().join("Prog.kt"), dir.path().join("prog.jar"));
        fs::write(&kt_path, &kt).expect("write Kotlin source");
        let out = common::run_kotlinc_files(kotlinc, &[kt_path], &jar_path);
        assert!(
            out.status.success(),
            "kotlinc failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

#[test]
fn cross_target_keyword_audit_emits_and_compiles_with_host_toolchains() {
    let tools = common::HostToolchains::discover_required();
    let kt_batch_dir = TempDir::new("kw_kt_batch");
    let mut all_kt_files = Vec::new();

    for &kw in CROSS_TARGET_KEYWORDS {
        let src = single_keyword_probe_sal(kw);
        let module = parse_module(&src).unwrap_or_else(|e| panic!("parse `{kw}`: {e}"));
        check_module(&module).unwrap_or_else(|e| panic!("check `{kw}`: {e}"));
        for target in ALL_SOURCE_TARGETS {
            let emitted = emit_module(&module, target)
                .unwrap_or_else(|e| panic!("emit {target:?} failed for `{kw}`: {e}"));
            if target == EmitTarget::Kotlin {
                let p = kt_batch_dir.path().join(format!("Kw_{kw}.kt"));
                fs::write(&p, format!("package kw_{kw}\n{emitted}")).expect("write kt batch");
                all_kt_files.push(p);
                continue;
            }
            if is_pending_escape(target, kw) {
                continue;
            }
            if let Some(out) = compile_target(&tools, target, &emitted, kw) {
                assert!(
                    out.status.success(),
                    "{target:?} compiler failed on `{kw}`:\nstdout:\n{}\nstderr:\n{}\n--- emitted ---\n{emitted}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr),
                );
            }
        }
    }
    if let Some(ref kotlinc) = tools.kotlinc {
        let jar = kt_batch_dir.path().join("all_kw.jar");
        let out = common::run_kotlinc_files(kotlinc, &all_kt_files, &jar);
        assert!(
            out.status.success(),
            "kotlinc failed on cross-target batch:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

#[test]
fn combined_cross_target_safe_keywords_compile_across_all_seven_emitters() {
    let src = "\
record CrossBox\n  mid: Int32\n  exp: Int32\n  step: Int32\n  dt: Int32\n  val: Int32\n  object: Int32\n  actor: Int32\nend\n\
function combineCross(mid: Int32, exp: Int32, step: Int32, dt: Int32, val: Int32, object: Int32, actor: Int32) returns Int32\n\
  effects none\ndo\n  var acc: Int32 = mid + exp + step + dt\n  acc = acc + val + object + actor\n  return acc\nend\n\
function runCross(b: CrossBox) returns Int32\n  effects none\ndo\n\
  return combineCross(b.mid, b.exp, b.step, b.dt, b.val, b.object, b.actor)\nend\n";
    let module = check_sal(src);
    let tools = common::HostToolchains::discover_required();
    for target in ALL_SOURCE_TARGETS {
        let emitted = emit_module(&module, target)
            .unwrap_or_else(|e| panic!("emit {target:?} failed on combined cross module: {e}"));
        if target == EmitTarget::Kotlin {
            if let Some(ref kotlinc) = tools.kotlinc {
                let dir = TempDir::new("kw_kt_combined");
                let (kt_path, jar_path) = (dir.path().join("Combined.kt"), dir.path().join("combined.jar"));
                fs::write(&kt_path, &emitted).expect("write combined kt");
                let out = common::run_kotlinc_files(kotlinc, &[kt_path], &jar_path);
                assert!(out.status.success(), "kotlinc failed:\n{}", String::from_utf8_lossy(&out.stderr));
            }
            continue;
        }
        if target == EmitTarget::Wgsl && is_pending_escape(EmitTarget::Wgsl, "object") {
            continue;
        }
        if let Some(out) = compile_target(&tools, target, &emitted, "combined") {
            assert!(
                out.status.success(),
                "{target:?} failed on combined cross module:\nstdout:\n{}\nstderr:\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr),
            );
        }
    }
}

#[test]
fn wgsl_predeclared_types_and_textures_escape_cleanly() {
    let predeclared = [
        "vec2", "vec3", "vec4", "vec2f", "vec3i", "vec4u", "mat2x2", "mat4x4", "mat4x4f",
        "mat4x4h", "array", "atomic", "ptr", "sampler", "sampler_comparison", "f16", "f32",
        "i32", "u32", "bool", "texture_1d", "texture_2d", "texture_2d_array", "texture_3d",
        "texture_cube", "texture_storage_2d", "texture_depth_2d", "texture_external",
    ];
    let tools = common::HostToolchains::discover_required();
    for kw in predeclared {
        let src = single_keyword_probe_sal(kw);
        let module = check_sal(&src);
        let wgsl = emit_module(&module, EmitTarget::Wgsl)
            .unwrap_or_else(|e| panic!("emit WGSL failed for `{kw}`: {e}"));
        let esc = format!("sal_{kw}");
        assert!(wgsl.contains(&format!("    {esc}: i32,")), "missing struct field `{esc}`:\n{wgsl}");
        assert!(wgsl.contains(&format!("fn readParam({esc}: i32,")), "missing param `{esc}`:\n{wgsl}");
        assert!(wgsl.contains(&format!("var {esc}: i32 =")), "missing local `{esc}`:\n{wgsl}");
        if let Some(out) = compile_target(&tools, EmitTarget::Wgsl, &wgsl, kw) {
            assert!(
                out.status.success(),
                "naga failed on `{kw}`:\nstdout:\n{}\nstderr:\n{}\n--- emitted ---\n{wgsl}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr),
            );
        }
    }
}
