mod common;

use common::{check_sal, node_available, parse_wasm_sections, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;

#[test]
fn compiles_and_executes_bank_wasm() {
    let src = include_str!("../../../examples/bank.sal");
    let module = check_sal(src);

    let artifact = compile_module_wasm(&module).expect("compile bank.sal to wasm");
    eprintln!("bank.sal wasm size: {} bytes", artifact.bytes.len());
    let sections = parse_wasm_sections(&artifact.bytes);
    let section_ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
    assert_eq!(section_ids, vec![1, 3, 5, 6, 7, 10]);
    for (id, len) in sections {
        assert!(len > 0, "section {id} must be non-empty");
    }
    assert!(artifact.exports.contains(&"transferDemo".to_string()));
    assert!(artifact.exports.contains(&"fibonacci".to_string()));
    assert!(artifact.exports.contains(&"applyTransfer".to_string()));
    assert!(artifact.js_loader.contains("export async function instantiateSal"));
    assert!(artifact.js_loader.contains("transferDemo:"));
    assert!(artifact.js_loader.contains("fibonacci:"));

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "if (e.transferDemo(1000n, 250n) !== 250n) throw new Error('transferDemo(1000,250)');\n\
             if (e.transferDemo(100n, 250n) !== -2n) throw new Error('transferDemo(100,250)');\n\
             if (e.transferDemo(100n, -5n) !== -1n) throw new Error('transferDemo(100,-5)');\n\
             if (e.fibonacci(40n) !== 102334155n) throw new Error('fibonacci(40)');\n\
             if (loaded.transferDemo(1000, 250) !== 250n) throw new Error('js_loader transferDemo');\n\
             if (loaded.fibonacci(40) !== 102334155n) throw new Error('js_loader fibonacci');\n\
             for (let k = 0; k < 200; k++) {\n\
               if (e.transferDemo(500n, 125n) !== 125n) throw new Error('stack leak check');\n\
             }",
        );
    }
}

#[test]
fn compiles_and_executes_plc_interlock_wasm() {
    let src = include_str!("../../../examples/plc_interlock.sal");
    let module = check_sal(src);

    let artifact = compile_module_wasm(&module).expect("compile plc_interlock.sal to wasm");
    let sections = parse_wasm_sections(&artifact.bytes);
    let section_ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
    assert_eq!(section_ids, vec![1, 3, 5, 6, 7, 10]);
    assert!(artifact.exports.contains(&"pressMotorAllowed".to_string()));
    assert!(artifact.exports.contains(&"pressScan".to_string()));

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "if (e.pressMotorAllowed(1n, 1n, 1n, 50n, 100n) !== 0n) throw new Error('estop');\n\
             if (e.pressMotorAllowed(0n, 1n, 1n, 120n, 100n) !== 0n) throw new Error('overpressure');\n\
             if (e.pressMotorAllowed(0n, 1n, 1n, 80n, 100n) !== 1n) throw new Error('safe run');\n\
             if (loaded.pressMotorAllowed(0, 1, 1, 80, 100) !== 1n) throw new Error('js_loader safe');\n\
             const mem = new BigInt64Array(e.memory.buffer), u8mem = new Uint8Array(e.memory.buffer);\n\
             u8mem[0] = 0; u8mem[1] = 1; u8mem[2] = 1; mem[1] = 80n;\n\
             e.pressScan(0, 100n, 64);\n\
             if (u8mem[64] !== 1 || u8mem[65] !== 0 || u8mem[66] !== 0) throw new Error('pressScan safe');\n\
             u8mem[0] = 1;\n\
             e.pressScan(0, 100n, 64);\n\
             if (u8mem[64] !== 0 || u8mem[65] !== 1 || u8mem[66] !== 1) throw new Error('pressScan estop');",
        );
    }
}

#[test]
fn executes_f64_unit_bool_and_es_loader_wasm() {
    let src = r#"
unit Meters: Float

record Vec2
  x: Meters
  y: Meters
end

function negateAndScale(edit v: Vec2, factor: Float) returns Unit
  effects none
do
  v.x = -(v.x as Float * factor) Meters
  v.y = (v.y as Float / factor) Meters
  return
end

function computeNormSquared(ax: Float, ay: Float, scale: Float) returns Float
  effects none
do
  let mut pt = Vec2(x: ax Meters, y: ay Meters)
  negateAndScale(edit pt, scale)
  let dx = pt.x as Float
  let dy = pt.y as Float
  return dx * dx + dy * dy
end

function logicCheck(a: Bool, b: Bool) returns Int
  effects none
do
  if not a or b
    return 1
  end
  return 0
end
"#;
    let module = check_sal(src);

    let artifact = compile_module_wasm(&module).expect("compile float module to wasm");
    let _ = parse_wasm_sections(&artifact.bytes);

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "const r = e.computeNormSquared(3.0, 8.0, 2.0);\n\
             if (Math.abs(r - 52.0) > 1e-9) throw new Error('computeNormSquared=' + r);\n\
             const r2 = loaded.computeNormSquared(3.0, 8.0, 2.0);\n\
             if (Math.abs(r2 - 52.0) > 1e-9) throw new Error('js_loader computeNormSquared=' + r2);\n\
             if (e.logicCheck(1n, 0n) !== 0n) throw new Error('logicCheck(T,F)');\n\
             if (e.logicCheck(0n, 0n) !== 1n) throw new Error('logicCheck(F,F)');\n\
             if (e.logicCheck(1n, 1n) !== 1n) throw new Error('logicCheck(T,T)');",
        );
    }
}

#[test]
fn extern_bool_uses_i32_abi_in_wasm() {
    let src = r#"
extern function hostGate(enabled: Bool, level: Int) returns Bool effects [ffi]

function runGate(enabled: Bool, level: Int) returns Int
  effects [ffi]
do
  let ok: Bool = hostGate(enabled, level)
  if ok and ok == true
    return 100
  end
  return 0
end
"#;
    let module = check_sal(src);
    let artifact = compile_module_wasm(&module).expect("compile extern bool wasm");
    let sections = parse_wasm_sections(&artifact.bytes);
    assert!(sections.iter().any(|(id, _)| *id == 2), "expected WASM import section");

    if node_available() {
        let tmp = common::TempDir::new("wasm_extern_bool");
        let wasm_path = tmp.path().join("mod.wasm");
        let loader_path = tmp.path().join("loader.mjs");
        let runner_path = tmp.path().join("run.mjs");
        std::fs::write(&wasm_path, &artifact.bytes).expect("write wasm");
        std::fs::write(&loader_path, &artifact.js_loader).expect("write loader");
        let runner = format!(
            "import fs from 'node:fs';
             import {{ instantiateSal }} from 'file://{}';
             const bytes = fs.readFileSync('{}');
             const seen = [];
             const hostGate = (enabled, level) => {{
               if (typeof enabled !== 'number') throw new Error('expected i32 number bool param, got ' + typeof enabled);
               if (typeof level !== 'bigint') throw new Error('expected i64 bigint param');
               seen.push([enabled, level]);
               if (enabled === 1 && level > 10n) return 7;
               return enabled === 1 && level === 5n;
             }};
             const loaded = await instantiateSal(bytes, {{ env: {{ hostGate }} }});
             if (loaded.runGate(1, 20) !== 100n) throw new Error('expected 100 for truthy i32');
             if (loaded.runGate(1, 5) !== 100n) throw new Error('expected 100 for JS boolean true');
             if (loaded.runGate(1, 2) !== 0n) throw new Error('expected 0 for JS boolean false');
             if (loaded.runGate(0, 20) !== 0n) throw new Error('expected 0 when disabled');
             if (seen.length !== 4 || seen[0][0] !== 1 || seen[3][0] !== 0) throw new Error('unexpected param log');
",
            loader_path.display(),
            wasm_path.display()
        );
        std::fs::write(&runner_path, runner).expect("write runner");
        let out = std::process::Command::new("node")
            .arg(&runner_path)
            .output()
            .expect("run node");
        assert!(
            out.status.success(),
            "node extern bool test failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Two 4 KiB `Big` frames: 25 leaked frames (100 KiB) would exhaust the 64 KiB shadow stack.
fn big_frame_sal() -> String {
    let zeros = vec!["0"; 512].join(", ");
    format!(
        "record Big\n  a: Array<Int, 512>\nend\n\
         function inner(i: Int) returns Int\n  let b = Big(a: [{zeros}])\n  return arrayGet(b.a, i) + 7\nend\n\
         function outer(i: Int) returns Int\n  let b = Big(a: [{zeros}])\n  return inner(i) + arrayGet(b.a, 0)\nend\n"
    )
}

/// P0-3: bounds traps restore `$sp` in the trapping frame, and the loader restores it across
/// nested frames, so repeated caught traps never wedge the instance.
#[test]
fn repeated_wasm_traps_never_leak_the_shadow_stack() {
    let module = check_sal(&big_frame_sal());
    let artifact = compile_module_wasm(&module).expect("compile big-frame module to wasm");
    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "for (let k = 0; k < 25; k++) mustTrap('raw inner ' + k, () => e.inner(600n));\n\
             if (e.inner(0n) !== 7n) throw new Error('raw inner(0) after 25 traps');\n\
             for (let k = 0; k < 25; k++) mustTrap('inner ' + k, () => loaded.inner(600));\n\
             if (loaded.inner(0) !== 7n) throw new Error('inner(0) after 25 traps');\n\
             for (let k = 0; k < 25; k++) mustTrap('outer ' + k, () => loaded.outer(600));\n\
             if (loaded.outer(0) !== 7n) throw new Error('outer(0) after 25 nested traps');",
        );
    }
}

/// P2-8: parameters named `sret` or after JS reserved words still yield a valid loader.
#[test]
fn es_loader_names_parameters_positionally() {
    let src = "record Pair\n  a: Int\n  b: Int\nend\n\
               function mk(sret: Int, class: Int) returns Pair\n  return Pair(a: sret, b: class)\nend\n\
               function pick(default: Int) returns Int\n  return default + 1\nend\n";
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile reserved-name module to wasm");
    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            false,
            "loaded.mk(3, 4, 64);\n\
             const m = new BigInt64Array(loaded.memory.buffer);\n\
             if (m[8] !== 3n || m[9] !== 4n) throw new Error('mk wrote ' + m[8] + ',' + m[9]);\n\
             if (loaded.pick(1) !== 2n) throw new Error('pick(1)');",
        );
    }
}

/// P2-9: a narrow integer returned by a host import is re-canonicalized to its width.
#[test]
fn extern_narrow_int_results_are_masked_in_wasm() {
    let src = "extern function hostByte(k: Int) returns UInt8 effects [ffi]\n\
               function viaHost(k: Int) returns Int\n  effects [ffi]\ndo\n  let b = hostByte(k)\n  return b as Int\nend\n";
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile extern narrow wasm");
    if !node_available() {
        return;
    }
    let tmp = common::TempDir::new("wasm_extern_narrow");
    let (wasm_path, loader_path, runner_path) = (tmp.path().join("m.wasm"), tmp.path().join("l.mjs"), tmp.path().join("r.mjs"));
    std::fs::write(&wasm_path, &artifact.bytes).expect("write wasm");
    std::fs::write(&loader_path, &artifact.js_loader).expect("write loader");
    let runner = format!(
        "import fs from 'node:fs';\nimport {{ instantiateSal }} from 'file://{}';\n\
         const loaded = await instantiateSal(fs.readFileSync('{}'), {{ env: {{ hostByte: (k) => Number(k) + 290 }} }});\n\
         const got = loaded.viaHost(10);\n\
         if (got !== 44n) throw new Error('expected UInt8 300 & 0xFF = 44, got ' + got);\n",
        loader_path.display(),
        wasm_path.display()
    );
    std::fs::write(&runner_path, runner).expect("write runner");
    let out = std::process::Command::new("node").arg(&runner_path).output().expect("run node");
    assert!(out.status.success(), "node extern narrow test failed: {}", String::from_utf8_lossy(&out.stderr));
}

/// Neon P0-1: a borrowed `Array<T, N>` parameter lives in host-allocated shadow-stack memory,
/// so one larger than the 64 KiB stack fails closed at compile time (64000 bytes still fits).
#[test]
fn standalone_arrays_over_the_wasm_stack_fail_closed() {
    for src in [
        "function big(a: Array<Int, 9000>) returns Int\n  return arrayGet(a, 0)\nend\n",
        "extern function hostBig(a: Array<Int, 9000>) returns Int effects [ffi]\n",
    ] {
        let err = compile_module_wasm(&check_sal(src)).map(|_| ()).expect_err("over-stack array must fail closed").to_string();
        assert!(err.contains("Array<Int64, 9000>") && err.contains("shadow stack"), "{err}");
    }
    let fits = "function small(a: Array<Int, 8000>) returns Int\n  return arrayGet(a, 0)\nend\n";
    compile_module_wasm(&check_sal(fits)).expect("a 64000-byte borrowed array fits the shadow stack");
}
