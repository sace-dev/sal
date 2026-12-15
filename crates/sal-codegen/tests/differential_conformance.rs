mod common;
mod diff_gen;

use common::{check_sal, encode_hex, run_node_stdin};
use diff_gen::{eval_program, generate_program, render_sal};
use sal_codegen::{compile_module_native, compile_module_wasm};
use sal_core::{check_module, parse_module};
use std::collections::BTreeMap;
use std::fmt::Write as _;

const ORACLE_INVALID_CASES: [(&str, &str, &str, &str); 10] = [
    (
        "err_unit_mismatch",
        "bad",
        "unit Cents: Int\nunit Millis: Int\nfunction bad() returns Int\ndo\n  let x = 10 Cents + 5 Millis\n  return 0\nend\n",
        "mismatched types `Cents` and `Millis`",
    ),
    (
        "err_secret_log",
        "bad",
        "function sink(s: Secret<Int>) returns Unit\n  effects [log]\ndo\n  return\nend\nfunction bad(s: Secret<Int>) returns Unit\n  effects [log, ffi]\ndo\n  sink(s)\n  return\nend\n",
        "information-flow violation",
    ),
    (
        "err_secret_net",
        "bad",
        "function sink(s: Secret<Int>) returns Unit\n  effects [net]\ndo\n  return\nend\nfunction bad(s: Secret<Int>) returns Unit\n  effects [net, ffi]\ndo\n  sink(s)\n  return\nend\n",
        "information-flow violation",
    ),
    (
        "err_secret_io",
        "bad",
        "function sink(s: Secret<Int>) returns Unit\n  effects [io]\ndo\n  return\nend\nfunction bad(s: Secret<Int>) returns Unit\n  effects [io, ffi]\ndo\n  sink(s)\n  return\nend\n",
        "information-flow violation",
    ),
    (
        "err_secret_ffi",
        "bad",
        "extern function sink(s: Secret<Int>) returns Unit effects [ffi]\nfunction bad(s: Secret<Int>) returns Unit\n  effects [ffi]\ndo\n  sink(s)\n  return\nend\n",
        "information-flow violation",
    ),
    (
        "err_pure_emit_io",
        "bad",
        "function emitIo(x: Int) returns Int\n  effects [io]\ndo\n  return x\nend\nfunction bad() returns Int\ndo\n  return emitIo(1)\nend\n",
        "effect violation",
    ),
    (
        "err_use_after_move",
        "bad",
        "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction bad() returns Int effects [ffi]\ndo\n  let t = Ticket(id: 1)\n  let a = finish(take t)\n  return finish(take t)\nend\n",
        "use of moved value `t`",
    ),
    (
        "err_read_must",
        "bad",
        "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction bad() returns Int effects [ffi]\ndo\n  let t = Ticket(id: 1)\n  let copy = t\n  let a = finish(take t)\n  return finish(take copy)\nend\n",
        "cannot copy or read linear `must` value `t: Ticket`",
    ),
    (
        "err_leaked_must",
        "bad",
        "must record Ticket\n  id: Int\nend\nfunction bad() returns Int\ndo\n  let t = Ticket(id: 1)\n  return 0\nend\n",
        "linear `must` value `t: Ticket`",
    ),
    (
        "err_asym_ite_must",
        "bad",
        "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction bad(flag: Bool) returns Int effects [ffi]\ndo\n  let t = Ticket(id: 1)\n  if flag\n    let a = finish(take t)\n  else\n    let b = 0\n  end\n  return 0\nend\n",
        "consumed on only one branch of `if`",
    ),
];

fn run_wasm_entry_batch(modules: &[(&str, &str, &[i64], &[u8])]) -> BTreeMap<String, Option<i64>> {
    let mut stdin_buf = String::new();
    for (name, fn_name, args, bytes) in modules {
        assert!(bytes.starts_with(b"\0asm\x01\0\0\0"), "{name}: bad WASM magic");
        let args_str: Vec<String> = args.iter().map(ToString::to_string).collect();
        let _ = writeln!(stdin_buf, "{name}:{fn_name}:{}:{}", args_str.join(","), encode_hex(bytes));
    }
    let script = "\
const fs = require('fs');\n\
const lines = fs.readFileSync(0, 'utf8').trim().split('\\n').filter(Boolean);\n\
(async () => {\n\
  const out = [];\n\
  for (const line of lines) {\n\
    const [name, fnName, argsCsv, hex] = line.split(':');\n\
    const args = argsCsv ? argsCsv.split(',').map((s) => BigInt(s)) : [];\n\
    const bytes = Uint8Array.from(Buffer.from(hex, 'hex'));\n\
    const { instance } = await WebAssembly.instantiate(bytes, {});\n\
    try {\n\
      const v = instance.exports[fnName](...args);\n\
      out.push(name + '=ok:' + v.toString());\n\
    } catch (e) {\n\
      if (e instanceof WebAssembly.RuntimeError) {\n\
        out.push(name + '=trap');\n\
      } else {\n\
        throw e;\n\
      }\n\
    }\n\
  }\n\
  process.stdout.write(out.join('\\n') + '\\n');\n\
})().catch((err) => { console.error(err); process.exit(1); });\n";

    let stdout = run_node_stdin(script, &stdin_buf, "node WASM batch");
    let mut results = BTreeMap::new();
    for line in stdout.lines() {
        if let Some((name, val)) = line.split_once('=') {
            let parsed = if let Some(num) = val.strip_prefix("ok:") {
                Some(num.parse::<i64>().expect("parse WASM i64 output"))
            } else {
                assert_eq!(val, "trap", "{name}: unexpected WASM result `{val}`");
                None
            };
            results.insert(name.to_string(), parsed);
        }
    }
    results
}

fn assert_rejected(name: &str, target_symbol: &str, src: &str, needle: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("{name}: parse failed: {e}"));
    let err = check_module(&module)
        .expect_err(&format!("{name}: expected Stage 0 checker rejection"));
    assert!(
        err.diagnostics
            .iter()
            .any(|d| d.symbol == target_symbol && d.message.contains(needle)),
        "{name}: expected diagnostic on `{target_symbol}` containing `{needle}`, got {:?}",
        err.diagnostics
    );
}

#[test]
fn lean_oracle_corpus_conformance() {
    type OracleCase<'a> = (&'a str, &'a str, &'a [i64], &'a str, Option<i64>);
    let runnable_valid: [OracleCase<'_>; 6] = [
        (
            "nominal_cents_add",
            "entry",
            &[],
            "unit Cents: Int\nfunction entry() returns Int\ndo\n  let s = 10 Cents + 32 Cents\n  return s as Int\nend\n",
            Some(42),
        ),
        (
            "pure_arith",
            "entry",
            &[],
            "function entry() returns Int\ndo\n  return 17 + 25\nend\n",
            Some(42),
        ),
        (
            "pure_arith_overflow_traps",
            "entry",
            &[],
            "function entry() returns Int\ndo\n  return 9223372036854775807 + 1\nend\n",
            None,
        ),
        (
            "nested_let_ite",
            "entry",
            &[],
            "function entry() returns Int\ndo\n  let x = 10\n  let y = 32\n  if true\n    return x + y\n  else\n    return 0\n  end\nend\n",
            Some(42),
        ),
        (
            "budget_narrow_emit",
            "entry",
            &[],
            "function emitIo(x: Int) returns Int\n  effects [io]\ndo\n  return x - x\nend\nfunction entry() returns Int\n  effects [log, io]\ndo\n  return emitIo(7)\nend\n",
            Some(0),
        ),
        (
            "secret_no_sink",
            "keepSecret",
            &[42],
            "function keepSecret(s: Secret<Int>) returns Secret<Int>\ndo\n  let held = s\n  return held\nend\n",
            Some(42),
        ),
    ];

    let check_only_valid: [(&str, &str); 2] = [
        (
            "must_take_consume",
            "must record Ticket\n  id: Int\nend\nextern function finishTicket(take t: Ticket) returns Int effects [ffi]\nfunction entry() returns Int effects [ffi]\ndo\n  let t = Ticket(id: 1)\n  return finishTicket(take t)\nend\n",
        ),
        (
            "must_ite_both_consume",
            "must record Ticket\n  id: Int\nend\nextern function finishTicket(take t: Ticket) returns Int effects [ffi]\nfunction entry() returns Int effects [ffi]\ndo\n  let t = Ticket(id: 1)\n  if false\n    return finishTicket(take t)\n  else\n    return finishTicket(take t)\n  end\nend\n",
        ),
    ];

    let mut wasm_blobs: Vec<(&str, &str, &[i64], Vec<u8>)> =
        Vec::with_capacity(runnable_valid.len());
    for (name, fn_name, args, src, expected) in runnable_valid {
        let module = check_sal(src);
        let native = compile_module_native(&module).unwrap_or_else(|e| panic!("{name}: jit: {e}"));
        let jit_val = native.call_i64(fn_name, args).ok();
        assert_eq!(jit_val, expected, "{name}: Cranelift JIT != checked spec");
        let wasm = compile_module_wasm(&module).unwrap_or_else(|e| panic!("{name}: wasm: {e}"));
        wasm_blobs.push((name, fn_name, args, wasm.bytes));
    }

    for (_name, src) in check_only_valid {
        let _ = check_sal(src);
    }

    let batch_refs: Vec<(&str, &str, &[i64], &[u8])> = wasm_blobs
        .iter()
        .map(|(n, f, a, b)| (*n, *f, *a, b.as_slice()))
        .collect();
    let wasm_results = run_wasm_entry_batch(&batch_refs);
    for (name, _, _, _, expected) in runnable_valid {
        assert_eq!(
            wasm_results.get(name).copied(),
            Some(expected),
            "{name}: WASM 1.0 != checked spec"
        );
    }
    for (name, target, src, needle) in ORACLE_INVALID_CASES {
        assert_rejected(name, target, src, needle);
    }
}

#[test]
fn seeded_differential_jit_wasm_and_interpreter_120_programs() {
    const COUNT: usize = 120;
    let mut expected_map: Vec<(String, Option<i64>, Option<i64>, String)> = Vec::with_capacity(COUNT);
    let mut wasm_blobs: Vec<(String, Vec<u8>)> = Vec::with_capacity(COUNT);

    for idx in 0..COUNT {
        let seed = 0x5A1_D1FF_0000_0001u64.wrapping_add(u64::try_from(idx).unwrap_or(0));
        let prog = generate_program(seed);
        let src = render_sal(&prog);
        let ref_val = eval_program(&prog);
        let name = format!("prog_{idx:03}");

        let module = check_sal(&src);
        let native = compile_module_native(&module)
            .unwrap_or_else(|e| panic!("{name} (seed={seed}): JIT compile failed: {e}\n{src}"));
        let jit_val = native.call_i64("entry", &[]).ok();
        assert_eq!(ref_val, jit_val, "{name} (seed={seed}): reference ({ref_val:?}) != Cranelift JIT ({jit_val:?})\n{src}");

        let wasm = compile_module_wasm(&module)
            .unwrap_or_else(|e| panic!("{name} (seed={seed}): WASM compile failed: {e}\n{src}"));
        wasm_blobs.push((name.clone(), wasm.bytes));
        expected_map.push((name, ref_val, jit_val, src));
    }

    let batch_refs: Vec<(&str, &str, &[i64], &[u8])> =
        wasm_blobs.iter().map(|(n, b)| (n.as_str(), "entry", &[][..], b.as_slice())).collect();
    let wasm_results = run_wasm_entry_batch(&batch_refs);
    assert_eq!(wasm_results.len(), COUNT, "expected all 120 WASM outputs");

    let (mut ok_count, mut trap_count) = (0usize, 0usize);
    for (name, ref_val, jit_val, src) in expected_map {
        let wasm_val = *wasm_results.get(&name).unwrap_or_else(|| panic!("{name}: missing WASM result"));
        assert_eq!(ref_val, wasm_val, "{name}: reference ({ref_val:?}) != WASM ({wasm_val:?}) [jit={jit_val:?}]\n{src}");
        assert_eq!(jit_val, wasm_val, "{name}: Cranelift JIT ({jit_val:?}) != WASM ({wasm_val:?})\n{src}");
        if ref_val.is_some() { ok_count += 1; } else { trap_count += 1; }
    }
    assert!(ok_count > 0 && trap_count > 0, "expected both ok ({ok_count}) and trap ({trap_count}) differential cases");
}

#[test]
fn short_circuit_and_block_scoping_conformance() {
    let cases: [(&str, &str, i64); 2] = [
        (
            "short_circuit_div_guard",
            "function scAnd(a: Int, b: Int) returns Int\ndo\n  if b != 0 and (a / b) > 0\n    return 1\n  else\n    return 0\n  end\nend\n\
             function scOr(a: Int, b: Int) returns Int\ndo\n  if b == 0 or (a / b) > 0\n    return 1\n  else\n    return 0\n  end\nend\n\
             function entry() returns Int\ndo\n  let c1 = scAnd(10, 0)\n  let c2 = scAnd(10, 2)\n  let c3 = scAnd(-10, 2)\n\
               let c4 = scOr(10, 0)\n  let c5 = scOr(10, 2)\n  let c6 = scOr(-10, 2)\n\
               let mut i = 0\n  let mut acc = 0\n  while i < 3 and (i == 0 or (10 / i) > 0)\n    acc = acc + 1\n    i = i + 1\n  end\n\
               return c1 * 1000000 + c2 * 100000 + c3 * 10000 + c4 * 1000 + c5 * 100 + c6 * 10 + acc\nend\n",
            101_103,
        ),
        (
            "block_scoped_let_shadowing",
            "function entry() returns Int\ndo\n  let x = 10\n  let mut sum = 0\n\
               if true\n    let x = 200\n    sum = sum + x\n  else\n    let x = 300\n    sum = sum + x\n  end\n\
               sum = sum + x\n\
               if false\n    let x = 400\n    sum = sum + x\n  else\n    let x = 50\n    sum = sum + x\n  end\n\
               sum = sum + x\n\
               let mut i = 0\n  while i < 3\n    let x = 1000 + i\n    sum = sum + x\n    i = i + 1\n  end\n\
               return sum + x\nend\n",
            3283,
        ),
    ];

    let mut wasm_blobs: Vec<(&str, Vec<u8>)> = Vec::with_capacity(cases.len());
    for (name, src, expected) in cases {
        let module = check_sal(src);
        let native = compile_module_native(&module).unwrap_or_else(|e| panic!("{name}: jit: {e}"));
        let jit_val = native
            .call_i64("entry", &[])
            .unwrap_or_else(|e| panic!("{name}: jit run: {e}"));
        assert_eq!(jit_val, expected, "{name}: Cranelift JIT != Reference");
        let wasm = compile_module_wasm(&module).unwrap_or_else(|e| panic!("{name}: wasm: {e}"));
        wasm_blobs.push((name, wasm.bytes));
    }

    let batch_refs: Vec<(&str, &str, &[i64], &[u8])> = wasm_blobs
        .iter()
        .map(|(n, b)| (*n, "entry", &[][..], b.as_slice()))
        .collect();
    let wasm_results = run_wasm_entry_batch(&batch_refs);
    for (name, _, expected) in cases {
        assert_eq!(
            wasm_results.get(name).copied(),
            Some(Some(expected)),
            "{name}: WASM != Reference"
        );
    }
}

#[test]
fn negative_rejection_matrix_matches_lean_spec() {
    let matrix: [(&str, &str, &str, &str); 14] = [
        ("unit_mismatch", "f", "unit Cents: Int\nunit Millis: Int\nfunction f() returns Int\ndo\n  let x = 1 Cents + 2 Millis\n  return 0\nend\n", "mismatched types `Cents` and `Millis`"),
        ("pure_calls_io", "pureHelper", "function ioOp() returns Int\n  effects [io]\ndo\n  return 1\nend\nfunction pureHelper() returns Int\ndo\n  return ioOp()\nend\n", "effect violation"),
        ("secret_to_log", "g", "function f(s: Secret<String>) returns Unit\n  effects [log]\ndo\n  return\nend\nfunction g(s: Secret<String>) returns Unit\n  effects [log, ffi]\ndo\n  f(s)\n  return\nend\n", "information-flow violation"),
        ("secret_to_net", "g", "function f(s: Secret<String>) returns Unit\n  effects [net]\ndo\n  return\nend\nfunction g(s: Secret<String>) returns Unit\n  effects [net, ffi]\ndo\n  f(s)\n  return\nend\n", "information-flow violation"),
        ("secret_to_io", "g", "function f(s: Secret<String>) returns Unit\n  effects [io]\ndo\n  return\nend\nfunction g(s: Secret<String>) returns Unit\n  effects [io, ffi]\ndo\n  f(s)\n  return\nend\n", "information-flow violation"),
        ("secret_to_ffi", "g", "extern function f(s: Secret<String>) returns Unit effects [ffi]\nfunction g(s: Secret<String>) returns Unit\n  effects [ffi]\ndo\n  f(s)\n  return\nend\n", "information-flow violation"),
        ("secret_to_hw", "g", "extern function f(s: Secret<String>) returns Unit effects [hw, ffi]\nfunction g(s: Secret<String>) returns Unit\n  effects [hw, ffi]\ndo\n  f(s)\n  return\nend\n", "information-flow violation"),
        ("mvs_edit_edit", "bad", "record Boxed\n  v: Int\nend\nfunction two(edit a: Boxed, edit b: Boxed) returns Int\ndo\n  return 0\nend\nfunction bad() returns Int\ndo\n  let mut b = Boxed(v: 1)\n  return two(edit b, edit b)\nend\n", "MVS aliasing violation"),
        ("mvs_take_read", "bad", "record Boxed\n  v: Int\nend\nfunction both(take a: Boxed, b: Boxed) returns Int\ndo\n  return b.v\nend\nfunction bad() returns Int\ndo\n  let b = Boxed(v: 1)\n  return both(take b, b)\nend\n", "MVS aliasing violation"),
        ("mvs_read_take", "bad", "record Boxed\n  v: Int\nend\nfunction both(a: Boxed, take b: Boxed) returns Int\ndo\n  return a.v\nend\nfunction bad() returns Int\ndo\n  let b = Boxed(v: 1)\n  return both(b, take b)\nend\n", "MVS aliasing violation"),
        ("leaked_must", "bad", "must record Token\n  id: Int\nend\nfunction bad() returns Int\ndo\n  let tok = Token(id: 9)\n  return 0\nend\n", "linear `must` value `tok: Token`"),
        ("double_take_uam", "bad", "must record Token\n  id: Int\nend\nextern function dropTok(take tok: Token) returns Int effects [ffi]\nfunction bad() returns Int effects [ffi]\ndo\n  let tok = Token(id: 9)\n  let x = dropTok(take tok)\n  return dropTok(take tok)\nend\n", "use of moved value `tok`"),
        ("non_exhaustive_match", "code", "choice Mode\n  Idle\n  Run\n  Fault\nend\nfunction code(m: Mode) returns Int\ndo\n  match m\n    case Idle\n      return 0\n    case Run\n      return 1\n  end\n  return 2\nend\n", "missing variant `Fault`"),
        ("return_moved_must", "bad", "must record Token\n  id: Int\nend\nextern function dropTok(take tok: Token) returns Int effects [ffi]\nfunction bad() returns Token effects [ffi]\ndo\n  let tok = Token(id: 9)\n  let x = dropTok(take tok)\n  return tok\nend\n", "use of moved value `tok`"),
    ];
    for (name, target, src, needle) in matrix {
        assert_rejected(name, target, src, needle);
    }
}
