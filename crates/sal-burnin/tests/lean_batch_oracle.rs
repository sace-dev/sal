#![cfg(unix)]
#![forbid(unsafe_code)]

mod common;

use sal_burnin::lean_oracle::{LeanBatchOracle, LeanOracleResult};
use sal_burnin::rng::Rng;
use sal_codegen::jit::{JitError, compile_module_native};
use sal_codegen::runtime;
use sal_codegen::wasm::{WasmError, compile_module_wasm, run_wasm_with_runtime};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write as _};
use std::process::{Command, Stdio};

const NUMERIC_SAL: &str = r"
function addition(x: Int, y: Int) returns Int do return x + y end
function subtraction(x: Int, y: Int) returns Int do return x - y end
function multiplication(x: Int, y: Int) returns Int do return x * y end
function division(x: Int, y: Int) returns Int do return x / y end
function remainder(x: Int, y: Int) returns Int do return x % y end
function negate(x: Int) returns Int do return -x end
function narrow(x: Int) returns Int do return (x as Int8) as Int end
function widen(x: Int) returns Int do return (x as UInt8) as Int end
function branch(condition: Int, yes: Int, no: Int) returns Int do
 if condition == 1 return yes end
 return no
end
function storedScale(mantissa: Int, scale: Int) returns Int do
 return decimalScale(decimalFromScaled(mantissa, scale))
end
function truncateDecimal(mantissa: Int, scale: Int) returns Int do
 return decimalFromScaled(mantissa, scale) as Int
end
function compareDecimal(x: Int, s: Int, y: Int, t: Int) returns Int
do
 let left = decimalFromScaled(x, s)
 let right = decimalFromScaled(y, t)
 if left == right return 0 end
 if left < right return -1 end
 return 1
end
function coefficientOverflow() returns Int
do
 let left: Decimal = 9999999999999999999999999999999999.0
 let right: Decimal = 1.0
 return decimalScale(left + right)
end
";

const INTEGER_BINARY: [(&str, &str); 5] = [
    ("add", "addition"),
    ("sub", "subtraction"),
    ("mul", "multiplication"),
    ("div", "division"),
    ("rem", "remainder"),
];

const COMPARISONS: [(&str, &str, &str); 6] = [
    ("eq", "equal", "=="),
    ("ne", "different", "!="),
    ("lt", "less", "<"),
    ("le", "atMost", "<="),
    ("gt", "greater", ">"),
    ("ge", "atLeast", ">="),
];

const DECIMAL_BINARY: [(&str, &str, &str); 3] = [
    ("dadd", "decimalSum", "+"),
    ("dsub", "decimalDifference", "-"),
    ("dmul", "decimalProduct", "*"),
];

struct NumericCase {
    query: String,
    export: &'static str,
    second_export: Option<String>,
    args: Vec<i64>,
    fault_kind: Option<&'static str>,
}

fn scalar(query: impl Into<String>, export: &'static str, args: &[i64]) -> NumericCase {
    NumericCase {
        query: query.into(),
        export,
        second_export: None,
        args: args.to_vec(),
        fault_kind: None,
    }
}

fn fault(
    query: impl Into<String>,
    export: &'static str,
    args: &[i64],
    kind: &'static str,
) -> NumericCase {
    NumericCase {
        fault_kind: Some(kind),
        ..scalar(query, export, args)
    }
}

fn integer_cases(rng: &mut Rng) -> Vec<NumericCase> {
    let min = i64::MIN;
    let max = i64::MAX;
    let mut cases = vec![
        fault(format!("add {max} 1"), "addition", &[max, 1], "overflow"),
        fault(format!("sub {min} 1"), "subtraction", &[min, 1], "overflow"),
        fault(
            format!("mul {max} 2"),
            "multiplication",
            &[max, 2],
            "overflow",
        ),
        fault(format!("div {min} -1"), "division", &[min, -1], "overflow"),
        fault(format!("rem {min} -1"), "remainder", &[min, -1], "overflow"),
        fault("div 1 0", "division", &[1, 0], "divByZero"),
        fault("rem 0 0", "remainder", &[0, 0], "divByZero"),
        fault(format!("neg {min}"), "negate", &[min], "overflow"),
        scalar(format!("add {max} 0"), "addition", &[max, 0]),
        scalar(format!("div {min} 1"), "division", &[min, 1]),
        scalar("div -7 3", "division", &[-7, 3]),
        scalar("rem -7 3", "remainder", &[-7, 3]),
        scalar("neg -7", "negate", &[-7]),
        scalar("cast i64 i8 -128", "narrow", &[-128]),
        scalar("cast i64 i8 127", "narrow", &[127]),
        fault("cast i64 i8 128", "narrow", &[128], "outOfRange"),
        fault("cast i64 i8 -129", "narrow", &[-129], "outOfRange"),
        scalar("cast u8 i64 255", "widen", &[255]),
        scalar(format!("if 1 {min} {max}"), "branch", &[1, min, max]),
        scalar(format!("if 0 {min} {max}"), "branch", &[0, min, max]),
    ];
    for (op, export) in INTEGER_BINARY {
        for index in 0..12 {
            let x = i64::from_ne_bytes(rng.next_u64().to_ne_bytes());
            let y = i64::from_ne_bytes(rng.next_u64().to_ne_bytes()) >> (index * 5);
            cases.push(scalar(format!("{op} {x} {y}"), export, &[x, y]));
        }
    }
    for (op, export, _) in COMPARISONS {
        let x = i64::from_ne_bytes(rng.next_u64().to_ne_bytes());
        for y in [i64::MIN, x, i64::MAX] {
            cases.push(scalar(format!("{op} {x} {y}"), export, &[x, y]));
        }
    }
    cases
}

fn decimal_cases(rng: &mut Rng) -> Vec<NumericCase> {
    let mut cases = vec![
        fault(
            "dadd 9999999999999999999999999999999999 0 1 0",
            "coefficientOverflow",
            &[],
            "overflow",
        ),
        fault(
            "dmul 1 28 1 1",
            "decimalProduct",
            &[1, 28, 1, 1],
            "scaleOverflow",
        ),
        fault("dscale 0 29", "storedScale", &[0, 29], "scaleOverflow"),
        scalar("dscale 100 4", "storedScale", &[100, 4]),
        scalar("dtrunc -199 2", "truncateDecimal", &[-199, 2]),
        scalar("dtrunc 199 2", "truncateDecimal", &[199, 2]),
        scalar("dcmp 100 2 1 0", "compareDecimal", &[100, 2, 1, 0]),
        scalar("dcmp -1 28 0 0", "compareDecimal", &[-1, 28, 0, 0]),
        scalar("dcmp 1 28 0 0", "compareDecimal", &[1, 28, 0, 0]),
    ];
    for (op, export, _) in DECIMAL_BINARY {
        for [x, s, y, t] in std::iter::once([1, 1, 2, 1]).chain((0..12).map(|_| {
            [
                i64::try_from(rng.next_u64() % 1000).unwrap() - 500,
                i64::try_from(rng.next_u64() % 6).unwrap(),
                i64::try_from(rng.next_u64() % 1000).unwrap() - 500,
                i64::try_from(rng.next_u64() % 6).unwrap(),
            ]
        })) {
            cases.push(NumericCase {
                second_export: Some(format!("{export}Scale")),
                ..scalar(format!("{op} {x} {s} {y} {t}"), export, &[x, s, y, t])
            });
        }
    }
    cases
}

fn numeric_source() -> String {
    let mut source = NUMERIC_SAL.to_owned();
    for (_, export, operator) in COMPARISONS {
        writeln!(source, "function {export}(x: Int, y: Int) returns Int do\n if x {operator} y\n  return 1\n end\n return 0\nend").unwrap();
    }
    for (_, export, operator) in DECIMAL_BINARY {
        for (suffix, projection) in [("", "decimalMantissa"), ("Scale", "decimalScale")] {
            writeln!(
                source,
                "function {export}{suffix}(x: Int, s: Int, y: Int, t: Int) returns Int do\n return {projection}(decimalFromScaled(x, s) {operator} decimalFromScaled(y, t))\nend"
            )
            .unwrap();
        }
    }
    source
}

fn assert_numeric_backend<E: std::fmt::Debug>(
    case: &NumericCase,
    verdict: &LeanOracleResult,
    backend: &str,
    call: impl Fn(&str, &[i64]) -> Result<i64, E>,
    is_trap: impl Fn(&E) -> bool,
) {
    let context = format!("{backend} query {}", case.query);
    let evaluate = |export| call(export, &case.args);
    match verdict {
        LeanOracleResult::Value(value) => {
            let first =
                evaluate(case.export).unwrap_or_else(|error| panic!("{context}: {error:?}"));
            let actual = if let Some(export) = &case.second_export {
                let second =
                    evaluate(export).unwrap_or_else(|error| panic!("{context}: {error:?}"));
                format!("{first},{second}")
            } else {
                first.to_string()
            };
            assert_eq!(&actual, value, "{context}");
        }
        LeanOracleResult::Fault(kind) => {
            assert!(
                matches!(
                    kind.as_str(),
                    "overflow" | "divByZero" | "outOfRange" | "scaleOverflow"
                ),
                "{context}: unexpected oracle fault {kind}"
            );
            // Both backends deliberately collapse these fault kinds into one trap.
            let result = evaluate(case.export);
            assert!(
                result.as_ref().is_err_and(&is_trap),
                "{context}: {kind}, got {result:?}"
            );
            if let Some(export) = &case.second_export {
                let result = evaluate(export);
                assert!(
                    result.as_ref().is_err_and(&is_trap),
                    "{context}: {kind} (scale), got {result:?}"
                );
            }
        }
    }
}

#[test]
fn numeric_batch_matches_cranelift_and_wasm() {
    let mut rng = Rng::new(0x05a1_1ea4);
    let mut cases = integer_cases(&mut rng);
    cases.extend(decimal_cases(&mut rng));
    assert!(cases.len() >= 100);
    let queries = cases.iter().map(|case| &case.query).collect::<Vec<_>>();
    let oracle = LeanBatchOracle::discover_or_build().unwrap();
    let verdicts = oracle.run_batch(&queries).unwrap();
    let module = common::check_sal(&numeric_source());
    let jit = compile_module_native(&module).unwrap();
    let wasm = compile_module_wasm(&module).unwrap();
    for (case, verdict) in cases.iter().zip(&verdicts) {
        if let Some(kind) = case.fault_kind {
            assert_eq!(
                verdict,
                &LeanOracleResult::Fault(kind.to_owned()),
                "{}",
                case.query
            );
        }
        assert_numeric_backend(
            case,
            verdict,
            "Cranelift",
            |name, args| jit.call_i64(name, args),
            |error| matches!(error, JitError::RuntimeTrap { .. }),
        );
        assert_numeric_backend(
            case,
            verdict,
            "Wasm",
            |name, args| run_wasm_with_runtime(&wasm.bytes, name, args),
            |error| matches!(error, WasmError::Trap { message, .. } if message == "unreachable"),
        );
    }
}

const POOL_SAL: &str = r"
extern function sal_rt_pool_new_bounded(capacity: Int) returns Int effects [alloc]
extern function sal_rt_pool_alloc(pool: Int, value: Int) returns Int effects [alloc]
extern function sal_rt_pool_get(pool: Int, handle: Int) returns Int
extern function sal_rt_pool_is_live(pool: Int, handle: Int) returns Int
extern function sal_rt_pool_free(pool: Int, handle: Int) returns Int effects [alloc]
extern function sal_rt_pool_drop(pool: Int) returns Int effects [alloc]

function probePool(pool: Int, first: Int, second: Int, probe: Int) returns Int effects [alloc] do
 let original = sal_rt_pool_alloc(pool, first)
 if original == -1 or probe == 0 return original end
 if probe == 1 return sal_rt_pool_get(pool, original) end
 let freed = sal_rt_pool_free(pool, original)
 if probe == 2 or freed != 1 return freed end
 if probe != 3
  let current = sal_rt_pool_alloc(pool, second)
  if current == -1 or probe == 4 return current end
  if probe == 5 return sal_rt_pool_get(pool, current) end
  if probe == 7 return sal_rt_pool_alloc(pool, first) end
 end
 if sal_rt_pool_is_live(pool, original) == 0
  return -2
 end
 return -3
end
function entry(capacity: Int, first: Int, second: Int, probe: Int) returns Int effects [alloc] do
 let pool = sal_rt_pool_new_bounded(capacity)
 let result = probePool(pool, first, second, probe)
 if sal_rt_pool_drop(pool) == 1 return result end
 return -3
end
";

// WASM supports extern imports. Bind Pool externs to the same runtime as the JIT.
// The Node process only executes Wasm and relays each import back to Rust.
const WASM_POOL_HOST: &str = r"
const fs = require('node:fs');
const moduleBytes = Buffer.from(process.argv[1], 'hex');
const mod = new WebAssembly.Module(moduleBytes);
function call(name, args) {
  fs.writeSync(1, [name, ...args].join(' ') + '\n');
  const byte = Buffer.alloc(1);
  let line = '';
  for (;;) {
    let length;
    try { length = fs.readSync(0, byte, 0, 1, null); }
    catch (error) { if (error.code === 'EAGAIN') continue; throw error; }
    if (length === 0) throw new Error('missing Pool host response');
    if (byte[0] === 10) return BigInt(line);
    line += String.fromCharCode(byte[0]);
  }
}
const env = Object.fromEntries(
  WebAssembly.Module.imports(mod).map(({name}) => [name, (...args) => call(name, args)])
);
const instance = new WebAssembly.Instance(mod, {env});
const value = instance.exports.entry(...process.argv.slice(2).map(BigInt));
fs.writeSync(1, 'result ' + value + '\n');
";

fn dispatch_pool_host(line: &str) -> i64 {
    let mut fields = line.split_ascii_whitespace();
    let operation = fields.next().unwrap();
    let arguments = fields
        .map(|arg| arg.parse::<i64>().unwrap())
        .collect::<Vec<_>>();
    match (operation, arguments.as_slice()) {
        ("sal_rt_pool_new_bounded", [capacity]) => runtime::sal_rt_pool_new_bounded(*capacity),
        ("sal_rt_pool_alloc", [pool, value]) => runtime::sal_rt_pool_alloc(*pool, *value),
        ("sal_rt_pool_get", [pool, handle]) => runtime::sal_rt_pool_get(*pool, *handle),
        ("sal_rt_pool_is_live", [pool, handle]) => runtime::sal_rt_pool_is_live(*pool, *handle),
        ("sal_rt_pool_free", [pool, handle]) => runtime::sal_rt_pool_free(*pool, *handle),
        ("sal_rt_pool_drop", [pool]) => runtime::sal_rt_pool_drop(*pool),
        _ => panic!("unexpected WASM Pool host call {line}"),
    }
}

fn run_wasm_pool(bytes: &[u8], args: &[i64]) -> i64 {
    let mut hex = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(hex, "{byte:02x}").unwrap();
    }
    let mut child = Command::new("node")
        .args(["-e", WASM_POOL_HOST, &hex])
        .args(args.iter().map(i64::to_string))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut result = None;
    for line in BufReader::new(child.stdout.take().unwrap()).lines() {
        let line = line.unwrap();
        if let Some(value) = line.strip_prefix("result ") {
            assert!(result.replace(value.parse().unwrap()).is_none());
        } else {
            writeln!(stdin, "{}", dispatch_pool_host(&line)).unwrap();
        }
    }
    assert!(child.wait().unwrap().success());
    result.expect("Wasm Pool result")
}

#[test]
fn pool_batch_matches_cranelift_and_wasm() {
    let mut rng = Rng::new(0x5a1_ba11);
    let mut cases = vec![("pool 0 alloc:123".to_owned(), [0, 123, 0, 0])];
    for _ in 0..4 {
        let first = i64::try_from(rng.next_u64() % 10_000).unwrap() + 1;
        let second = i64::try_from(rng.next_u64() % 10_000).unwrap() + 1;
        // Capacity one makes the proved first-free model and runtime LIFO
        // select the same slot while exercising generations and reuse.
        let alloc = format!("pool 1 alloc:{first}");
        let freed = format!("{alloc} free:0");
        let reused = format!("{freed} alloc:{second}");
        for (probe, query) in [
            (0, alloc.clone()),
            (1, format!("{alloc} read:0")),
            (2, freed.clone()),
            (3, format!("{freed} read:0")),
            (4, reused.clone()),
            (5, format!("{reused} read:4294967296")),
            (6, format!("{reused} read:0")),
            (7, format!("{reused} alloc:{first}")),
        ] {
            cases.push((query, [1, first, second, probe]));
        }
    }
    let queries = cases.iter().map(|(query, _)| query).collect::<Vec<_>>();
    let verdicts = LeanBatchOracle::discover_or_build()
        .unwrap()
        .run_batch(&queries)
        .unwrap();
    // Raw `sal_rt_pool_*` externs: `sal check` reserves those names, the backends still run them.
    let module = sal_core::parse_module(POOL_SAL).unwrap();
    let jit = compile_module_native(&module).unwrap();
    let wasm = compile_module_wasm(&module).unwrap();

    for ((query, args), verdict) in cases.iter().zip(verdicts) {
        let mapped = |value| match value {
            -1 => LeanOracleResult::Fault("outOfMemory".to_owned()),
            -2 => LeanOracleResult::Fault("staleHandle".to_owned()),
            value => LeanOracleResult::Value(value.to_string()),
        };
        // Runtime Ids are `slot | unique generation << 24`; the model's are `slot | reuse << 32`.
        let model_id = |v: i64| if v >= 0 && matches!(args[3], 0 | 4) { (v & 0xFF_FFFF) | (i64::from(args[3] == 4) << 32) } else { v };
        assert_eq!(
            verdict,
            mapped(model_id(jit.call_i64("entry", args).unwrap())),
            "Cranelift {query}"
        );
        assert_eq!(
            verdict,
            mapped(model_id(run_wasm_pool(&wasm.bytes, args))),
            "Wasm {query}"
        );
    }
}
