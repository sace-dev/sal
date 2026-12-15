//! Hostile byte/UTF-8/deep-nesting/token-soup fuzzer asserting zero panics and zero stack overflows.

use crate::gen_ast::{generate_ast_program, render_ast_program};
use crate::rng::Rng;
use crate::shrink::BugRegistry;
use crate::telemetry::Telemetry;
use sal_codegen::{compile_module_native, compile_module_object, compile_module_wasm, emit_module};
use sal_core::{check_module, parse_module, pretty_print_module, tokenize};
use std::fmt::Write as _;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

const TOKENS: [&str; 43] = [
    "function", "record", "must", "choice", "unit", "interface", "extern", "returns", "effects",
    "none", "do", "end", "if", "else", "while", "match", "case", "let", "mut", "return", "edit",
    "take", "as", "and", "or", "not", "true", "false", "Int", "Int32", "UInt32", "UInt64", "Int8",
    "Float32", "Decimal", "Secret", "Pool", "List", "Map", "Bytes", "Array", "arrayGet",
    "arrayLength",
];

const WEIRD_LITERALS: [&str; 12] = [
    "0",
    "-0",
    "9223372036854775808",
    "18446744073709551615",
    "18446744073709551616",
    "999999999999999999999999999999999999999",
    "0.000000000000000000000000000000001",
    "1e9999",
    "\"unterminated",
    "\"\\x00\\n\\t🌍\"",
    "-- comment\n",
    "(",
];

fn gen_raw_utf8_chaos(rng: &mut Rng) -> String {
    let len = 1 + rng.range(256);
    let mut bytes = Vec::with_capacity(len);
    for _ in 0..len {
        let b = match rng.range(5) {
            0 => u8::try_from(rng.range(256)).unwrap_or(0),
            1 => 0x00,
            2 => 0xEF,
            3 => u8::try_from(0x20 + rng.range(95)).unwrap_or(b' '),
            _ => b'\n',
        };
        bytes.push(b);
    }
    let mut s = String::from_utf8_lossy(&bytes).into_owned();
    if rng.next_bool() {
        s.insert(0, '\u{FEFF}');
        s.push('\u{202E}');
    }
    s
}

fn gen_deep_nesting(rng: &mut Rng) -> String {
    let depth = 64 + rng.range(360);
    match rng.range(6) {
        0 => format!("function f() returns Int\ndo\n  return {}1{}\nend\n", "(".repeat(depth), ")".repeat(depth)),
        1 => format!("function f() returns Bool\ndo\n  return {}true\nend\n", "not ".repeat(depth)),
        2 => format!("function f(x: {}Int{}) returns Int\ndo\n  return 0\nend\n", "Option<".repeat(depth), ">".repeat(depth)),
        3 => format!("function f() returns Int\ndo\n{}  return 1\n{}end\n", "  if true\n".repeat(depth), "  end\n".repeat(depth)),
        4 => {
            let chain: String = std::iter::repeat_n("1", depth).collect::<Vec<_>>().join(" + ");
            format!("function f() returns Int\ndo\n  return {chain}\nend\n")
        }
        _ => format!("function f(x: Int) returns Int\ndo\n  return x{}\nend\n", " as Int".repeat(depth)),
    }
}

fn gen_token_soup(rng: &mut Rng) -> String {
    let count = 4 + rng.range(48);
    let mut out = String::new();
    for _ in 0..count {
        match rng.range(5) {
            0 | 1 => out.push_str(TOKENS[rng.range(TOKENS.len())]),
            2 => out.push_str(WEIRD_LITERALS[rng.range(WEIRD_LITERALS.len())]),
            3 => {
                let p = ["(", ")", ",", ":", "<", ">", "+", "-", "*", "/", "%", "==", "!=", "."];
                out.push_str(p[rng.range(p.len())]);
            }
            _ => {
                let _ = write!(out, "id{}", rng.range(16));
            }
        }
        out.push(if rng.range(5) == 0 { '\n' } else { ' ' });
    }
    out
}

fn gen_mutated_valid(rng: &mut Rng) -> String {
    let seed = rng.next_u64();
    let prog = generate_ast_program(rng, seed, true);
    let mut bytes = render_ast_program(&prog).into_bytes();
    let flips = 1 + rng.range(8);
    for _ in 0..flips {
        if bytes.is_empty() {
            break;
        }
        let pos = rng.range(bytes.len());
        match rng.range(3) {
            0 => bytes[pos] = u8::try_from(rng.range(256)).unwrap_or(b' '),
            1 => {
                let _ = bytes.remove(pos);
            }
            _ => {
                let end = (pos + 1 + rng.range(16)).min(bytes.len());
                bytes.drain(pos..end);
            }
        }
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

fn gen_adversarial_graph(rng: &mut Rng) -> String {
    match rng.range(6) {
        0 => "unit A: B\nunit B: C\nunit C: A\nfunction f(x: A) returns A\ndo\n  return x\nend\n".to_string(),
        1 => "record Node\n  next: Node\n  val: Int\nend\nfunction f(n: Node) returns Int\ndo\n  return n.val\nend\n".to_string(),
        2 => "function dup() returns Int\ndo\n  return 1\nend\nfunction dup() returns Int\ndo\n  return 2\nend\n".to_string(),
        3 => "function recGpu(n: Int32) returns Int32\n  effects none\ndo\n  if n <= 0\n    return 0\n  end\n  return recGpu(n - 1)\nend\n".to_string(),
        4 => "function badArr(a: Array<Float32, 0>) returns Float32\n  effects none\ndo\n  return 0.0\nend\n".to_string(),
        _ => {
            let n = 10 + rng.range(40);
            let params: String = (0..n).map(|i| format!("p{i}: Int")).collect::<Vec<_>>().join(", ");
            format!("function wide({params}) returns Int\ndo\n  return p0\nend\n")
        }
    }
}

fn gen_hostile_input(rng: &mut Rng) -> String {
    match rng.range(6) {
        0 => gen_raw_utf8_chaos(rng),
        1 => gen_deep_nesting(rng),
        2 => gen_token_soup(rng),
        3 => gen_mutated_valid(rng),
        4 => gen_adversarial_graph(rng),
        _ => {
            const EDGE: [&str; 6] = ["", "   \r\n\t\r", "-- only comment", "\0\0\0", "end end end", "function ()"];
            EDGE[rng.range(EDGE.len())].to_string()
        }
    }
}

fn exercise_pipeline_no_panic(src: &str) -> Result<(), String> {
    let res = catch_unwind(AssertUnwindSafe(|| {
        let _ = tokenize(src);
        let Ok(module) = parse_module(src) else {
            return;
        };
        let printed = pretty_print_module(&module);
        let _ = parse_module(&printed);
        if check_module(&module).is_err() {
            return;
        }
        for target in crate::quality_suites::TARGETS {
            let _ = emit_module(&module, target);
        }
        let _ = compile_module_native(&module);
        let _ = compile_module_wasm(&module);
        let _ = compile_module_object(&module);
    }));
    match res {
        Ok(()) => Ok(()),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("non-string panic payload");
            Err(msg.to_string())
        }
    }
}

pub fn run_hostile_step(rng: &mut Rng, telemetry: &Telemetry, bugs: &BugRegistry) {
    let case_seed = rng.next_u64();
    let src = gen_hostile_input(rng);
    if let Err(msg) = exercise_pipeline_no_panic(&src) {
        let sig = format!("hostile_panic_{}", msg.chars().take(48).collect::<String>());
        let _ = bugs.record_classified_bug(
            "hostile",
            &sig,
            &format!("pipeline panicked on hostile input: {msg}"),
            case_seed,
            &src,
            |cand| {
                exercise_pipeline_no_panic(cand)
                    .err()
                    .map(|m| format!("hostile_panic_{}", m.chars().take(48).collect::<String>()))
            },
        );
    }
    telemetry.hostile_inputs.fetch_add(1, Ordering::Relaxed);
}

pub fn run_hostile_worker(
    seed: u64,
    telemetry: Arc<Telemetry>,
    bugs: Arc<BugRegistry>,
    stop: Arc<AtomicBool>,
) {
    let mut rng = Rng::new(seed);
    while !stop.load(Ordering::Acquire) {
        run_hostile_step(&mut rng, &telemetry, &bugs);
    }
}
