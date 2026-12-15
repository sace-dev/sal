//! Stress-test Wave 5A regressions. Structured Text: locals renamed away from enumerators,
//! `TYPE`s, `FUNCTION`s and MatIEC library POUs (P0-19a, P1-31), narrow `wrapping*` reduced to
//! the target width (P0-19b), named array types passed by reference, per-type mangling of shared
//! variants, `case _`-only matches and trailing-underscore names (P1-31). Rust: `edit` slice
//! views inside blocks and `subSliceEdit` lend `&mut` (P1-29). C / Rust / JS `Decimal`: float
//! conversions bit-for-bit with the native runtime, and `-` keeps the scale (P0-20a/b/c). Each
//! case runs when its toolchain (MatIEC `iec2c` + `cc`, `rustc`, `node`) is installed.

mod common;

use common::{TempDir, check_sal, node_available};
use sal_emit::{EmitTarget, emit_module};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const SRC_NAMES: &str = "choice ValveCommand\n  Hold\n  Vent\nend\n\nchoice Light\n  Red\n  Green\nend\n\n\
record Limits\n  maxTemp: Int\nend\n\nrecord Car\n  floor: Int32\nend\n\n\
function commandCode(c: ValveCommand) returns Int\n  return match c\n    case Hold\n      0\n    case Vent\n      1\n  end\nend\n\n\
function decide(estop: Int, wasVenting: Int) returns Int\n  let vent = if wasVenting != 0\n    Vent\n  else\n    Hold\n  end\n\
  let next = if estop != 0\n    Vent\n  else\n    vent\n  end\n  return commandCode(next)\nend\n\n\
function gain(x: Int) returns Int\n  requires x >= -1000 and x <= 1000\n  return x * 2\nend\n\n\
function boosted(x: Int) returns Int\n  requires x >= -1000 and x <= 1000\n  let gain = gain(x) + 1\n  return gain\nend\n\n\
function piStep(setpoint: Int32, measured: Int32, ramp: Int32) returns Int32\n\
  requires setpoint >= -10000 and setpoint <= 10000\n  requires measured >= -10000 and measured <= 10000\n\
  requires ramp >= 0 and ramp <= 10000\n  let integral = setpoint - measured\n  let derivative = integral - ramp\n\
  return integral / 4 + derivative / 8\nend\n\n\
function overLimit(limits: Limits, temp: Int) returns Bool\n  return temp > limits.maxTemp\nend\n\n\
function overHeat(t: Int) returns Int\n  if overLimit(Limits(maxTemp: 50), t)\n    return 1\n  end\n  return 0\nend\n\n\
function nextFloor(car: Car) returns Int32\n  requires car.floor >= 0 and car.floor <= 100\n  return car.floor + 1\nend\n\n\
function floorAfter(f: Int32) returns Int32\n  requires f >= 0 and f <= 100\n  return nextFloor(Car(floor: f))\nend\n\n\
function goCount(lamp: Light, cars: Int) returns Int\n  requires cars >= 0 and cars <= 1000\n  let green = cars * 2\n\
  if lamp == Green\n    return green\n  end\n  return 0\nend\n";

const SRC_WRAP: &str = "function wraps(counter: UInt8, step: UInt8) returns Bool\n  return wrappingAdd(counter, step) < counter\nend\n\n\
function wrapped(c: Int, s: Int) returns Int\n  if wraps(c as UInt8, s as UInt8)\n    return 1\n  end\n  return 0\nend\n\n\
function rolls(counter: UInt16) returns Bool\n  return wrappingAdd(counter, 1) == 0\nend\n\n\
function rolledOver(c: Int) returns Int\n  if rolls(c as UInt16)\n    return 1\n  end\n  return 0\nend\n\n\
function expired(now: UInt16, start: UInt16, preset: UInt16) returns Bool\n  return wrappingSub(now, start) >= preset\nend\n\n\
function timerExpired(now: Int, start: Int, preset: Int) returns Int\n\
  if expired(now as UInt16, start as UInt16, preset as UInt16)\n    return 1\n  end\n  return 0\nend\n\n\
function mul16(a: Int, b: Int) returns Int\n  return wrappingMul(a as UInt16, b as UInt16) as Int\nend\n\n\
function subU32(a: Int, b: Int) returns Int\n  return wrappingSub(a as UInt32, b as UInt32) as Int\nend\n\n\
function addI8(a: Int, b: Int) returns Int\n  return wrappingAdd(a as Int8, b as Int8) as Int\nend\n\n\
function mulI16(a: Int, b: Int) returns Int\n  return wrappingMul(a as Int16, b as Int16) as Int\nend\n";

const SRC_ARRAYS: &str = "record Triplex\n  channels: Array<Int, 3>\nend\n\n\
function first(xs: Array<Int, 3>) returns Int\n  return xs[0]\nend\n\n\
function callFirst(a: Int) returns Int\n  let xs = [a, 2, 3]\n  return first(xs)\nend\n\n\
function wrap(a: Int) returns Int\n  let xs = [a, 5, 6]\n  let t = Triplex(channels: xs)\n  return t.channels[1] + first(t.channels)\nend\n\n\
function firstOf(window: Array<Int32, 4>) returns Int32\n  return window[0]\nend\n\n\
function corner(grid: Array<Array<Int32, 3>, 2>) returns Int32\n  return grid[1][2]\nend\n\n\
function ramp3(base: Int32) returns Array<Int32, 3>\n  requires base >= 0 and base <= 1000\n  return [base, base + 1, base + 2]\nend\n\n\
function entry(k: Int) returns Int\n  requires k >= 0 and k <= 1000\n  let w: Array<Int32, 4> = [7, 8, 9, 10]\n\
  let row: Array<Int32, 3> = [1, 2, 3]\n  let g: Array<Array<Int32, 3>, 2> = [row, ramp3(k as Int32)]\n\
  return (firstOf(w) as Int) * 1000 + (corner(g) as Int)\nend\n";

const SRC_MISC: &str = "choice Valve\n  Open\n  Closed\nend\n\nchoice Breaker\n  Open\n  Tripped\nend\n\nchoice Gear\n  Low\n  High\nend\n\n\
function valveCode(v: Valve) returns Int\n  return match v\n    case Open\n      1\n    case Closed\n      0\n  end\nend\n\n\
function breakerCode(b: Breaker) returns Int\n  return match b\n    case Breaker::Open\n      1\n    case Tripped\n      2\n  end\nend\n\n\
function torque(g: Gear) returns Int\n  return match g\n    case _\n      42\n  end\nend\n\n\
function trail_(x_: Int) returns Int\n  requires x_ >= 0 and x_ <= 100\n  return x_ + 1\nend\n";

const SRC_SLICES: &str = "function pokeR(edit s: Slice<UInt8>) returns Result<Int, Int>\n  sliceSet(edit s, 0, 7)\n  return Ok(1)\nend\n\n\
function loopPlain() returns Int\n  var scratch: Array<UInt8, 4> = [0; 4]\n  var acc = 0\n  for i in 0..3\n\
    acc = acc + unwrapOr(pokeR(asEditSlice(edit scratch)), 0)\n  end\n  return acc\nend\n\n\
function viaReturnMatch() returns Int\n  var raw: Array<UInt8, 4> = [0; 4]\n  return match pokeR(asEditSlice(edit raw))\n\
    case Ok(n)\n      n\n    case Err(e)\n      e\n  end\nend\n\n\
function viaIfMatch(flag: Bool) returns Int\n  var raw: Array<UInt8, 4> = [0; 4]\n  var status = 0\n  if flag\n\
    match pokeR(asEditSlice(edit raw))\n      case Ok(n)\n        status = n\n      case Err(e)\n        status = e\n    end\n  end\n\
  return status + (raw[0] as Int)\nend\n\n\
function fill(edit s: Slice<UInt8>)\n  sliceSet(edit s, 0, 9)\nend\n\n\
function loopFill() returns Int\n  var buf: Array<UInt8, 4> = [0; 4]\n  for i in 0..2\n    fill(asEditSlice(edit buf))\n  end\n\
  return arrayGet(buf, 0) as Int\nend\n\n\
function zero(edit s: Slice<UInt8>) returns Int\n  for i in 0..sliceLength(s)\n    sliceSet(edit s, i, 0)\n  end\n  return sliceLength(s)\nend\n\n\
function subEntry(cut: Int) returns Int\n  var buf: Array<UInt8, 8> = [7; 8]\n  let n = zero(subSliceEdit(asEditSlice(edit buf), 0, cut))\n\
  return n * 100 + (arrayGet(buf, 0) as Int) * 10 + (arrayGet(buf, 7) as Int)\nend\n";

/// The `app_28` / `app_22` repros (float casts, `-` on a scaled `Decimal`).
const SRC_DEC: &str = "function tenthScale() returns Int\n  let f: Float64 = 0.1\n  return decimalScale(f as Decimal)\nend\n\n\
function tenthMantissa() returns Int\n  let f: Float64 = 0.1\n  return decimalMantissa(f as Decimal)\nend\n\n\
function tinyScale() returns Int\n  let f: Float64 = 0.00000000000000000001\n  return decimalScale(f as Decimal)\nend\n\n\
function hugeDigits() returns Int\n  let f: Float64 = 10000000000000000000000000000000000.0\n  let d: Decimal = f as Decimal\n  return 1\nend\n\n\
function microsOf1005() returns Int\n  let d: Decimal = 1.005\n  let f: Float64 = d as Float64\n  return (f * 1000000.0) as Int\nend\n\n\
function tinyMatches() returns Int\n  let d: Decimal = 0.0000000000000000000000000001\n  let f: Float64 = d as Float64\n\
  let expected: Float64 = 0.0000000000000000000000000001\n  return if f == expected\n    1\n  else\n    0\n  end\nend\n\n\
function priceMatches() returns Int\n  let d: Decimal = 1.23456789\n  let f: Float64 = d as Float64\n  let expected: Float64 = 1.23456789\n\
  return if f == expected\n    1\n  else\n    0\n  end\nend\n\n\
function negScale() returns Int\n  let d = decimalFromScaled(150, 2)\n  return decimalScale(-d)\nend\n\n\
function negZeroScale() returns Int\n  return decimalScale(-decimalFromScaled(0, 5))\nend\n";

/// Pseudo-random sweeps folded into checksums: `f2dSweep` (`Float64 as Decimal` of `n / d`),
/// `d2fSweep` (`Decimal as Float64`, exact bits via `fbits`), `pow2Sweep` (`2^k`, `2^k ± ulp`).
const SRC_SWEEP: &str = "function lcg(x: Int) returns Int\n  return wrappingAdd(wrappingMul(x, 6364136223846793005), 1442695040888963407)\nend\n\n\
function pos(x: Int, m: Int) returns Int\n  requires m > 0\n  let a = (x / 4294967296) % m\n  if a < 0\n    return 0 - a\n  end\n  return a\nend\n\n\
function fbits(f: Float64) returns Int\n  var v = f\n  var e = 0\n  if v == 0.0\n    return 0\n  end\n  if v < 0.0\n    v = 0.0 - v\n    e = 5000\n  end\n\
  while v >= 9007199254740992.0\n    v = v / 2.0\n    e = e + 1\n  end\n  while v < 4503599627370496.0\n    v = v * 2.0\n    e = e - 1\n  end\n\
  return wrappingAdd(wrappingMul(v as Int, 4099), e)\nend\n\n\
function fold(acc: Int, d: Decimal) returns Int\n  return wrappingAdd(wrappingMul(acc, 1000003), wrappingAdd(wrappingMul(decimalMantissa(d), 31), decimalScale(d)))\nend\n\n\
function f2dSweep(seed: Int, count: Int) returns Int\n  var x = seed\n  var acc = 0\n  for i in 0..count\n    x = lcg(x)\n    let n = pos(x, 1000000000) + 1\n\
    x = lcg(x)\n    let d = pos(x, 1000000000) + 1\n    var f = (n as Float64) / (d as Float64)\n    if pos(x, 2) == 1\n      f = 0.0 - f\n    end\n\
    acc = fold(acc, f as Decimal)\n  end\n  return acc\nend\n\n\
function d2fSweep(seed: Int, count: Int) returns Int\n  var x = seed\n  var acc = 0\n  for i in 0..count\n    x = lcg(x)\n    let hi = pos(x, 1000000000)\n\
    x = lcg(x)\n    let lo = pos(x, 1000000000)\n    x = lcg(x)\n    let f = decimalFromScaled(hi * 1000000000 + lo, pos(x, 29)) as Float64\n\
    acc = wrappingAdd(wrappingMul(acc, 1000003), fbits(f))\n  end\n  return acc\nend\n\n\
function pow2Sweep() returns Int\n  var acc = 0\n  var p = 1.0\n  for i in 0..30\n    p = p / 2.0\n  end\n  for k in 0..91\n    acc = fold(acc, p as Decimal)\n\
    acc = fold(acc, (p + p / 4503599627370496.0) as Decimal)\n    acc = fold(acc, (p - p / 9007199254740992.0) as Decimal)\n    p = p * 2.0\n  end\n  return acc\nend\n";

fn emit(src: &str, target: EmitTarget) -> String {
    emit_module(&check_sal(src), target).unwrap_or_else(|e| panic!("emit {target:?}: {e}\n{src}"))
}

fn tool_ok(bin: &Path, arg: &str) -> bool {
    Command::new(bin).arg(arg).output().is_ok_and(|o| o.status.success())
}

/// MatIEC `iec2c` and its library directory (with `C/iec_std_lib.h`), plus `cc`.
fn matiec() -> Option<(PathBuf, PathBuf)> {
    let home = PathBuf::from(std::env::var("HOME").unwrap_or_default());
    let mut bins: Vec<PathBuf> = std::env::var("SAL_IEC2C_BIN").map(PathBuf::from).into_iter().collect();
    bins.extend([PathBuf::from("iec2c"), home.join(".local/bin/iec2c")]);
    let iec2c = bins.into_iter().find(|b| tool_ok(b, "-v") || tool_ok(b, "-h"))?;
    let libs = [home.join(".local/share/matiec/lib"), PathBuf::from("/usr/share/matiec/lib"), PathBuf::from("/usr/local/share/matiec/lib")];
    let lib = libs.into_iter().find(|d| d.join("C/iec_std_lib.h").is_file())?;
    tool_ok(Path::new("cc"), "--version").then_some((iec2c, lib))
}

/// `iec2c` must accept `st`; its C (via `cc`) must return `want` from each `(FUNCTION, args)`
/// call without raising `SAL_FAULT`.
fn st_exec(label: &str, st: &str, calls: &[(&str, &[i64], i64)]) {
    let Some((iec2c, lib)) = matiec() else { return };
    let dir = TempDir::new(label);
    let (st_path, out) = (dir.path().join("prog.st"), dir.path().join("out"));
    fs::create_dir_all(&out).and_then(|()| fs::write(&st_path, st)).expect("write ST");
    let iec = Command::new(&iec2c).args(["-f", "-l", "-p", "-I"]).arg(&lib).arg("-T").arg(&out).arg(&st_path).output().expect("run iec2c");
    assert!(iec.status.success(), "iec2c rejected `{label}`:\n{}{}\n{st}", String::from_utf8_lossy(&iec.stdout), String::from_utf8_lossy(&iec.stderr));
    let pous = fs::read_to_string(out.join("POUS.c")).expect("POUS.c");
    let mut main = String::from("#include \"iec_std_lib.h\"\n#include \"accessor.h\"\n#include \"POUS.h\"\n#include \"POUS.c\"\n#include <stdio.h>\n\
        TIME __CURRENT_TIME;\nBOOL __DEBUG;\nint main(void) {\n  BOOL eno = 0, fault = 0; DINT code = 0; long long v = 0;\n");
    for (name, args, want) in calls {
        let c_fn = pous.lines().find_map(|l| {
            let (_, rest) = l.trim_start().trim_start_matches("static ").split_once(' ')?;
            let f = rest.split_once('(')?.0.trim();
            f.trim_start_matches('_').eq_ignore_ascii_case(name).then(|| f.to_string())
        });
        let c_fn = c_fn.unwrap_or_else(|| panic!("`{label}`: no C function for `{name}`"));
        let a: String = args.iter().map(|x| format!(", (LINT){x}")).collect();
        let _ = writeln!(main, "  v = (long long){c_fn}(1, &eno{a}, &fault, &code);\n  if (fault || v != {want}LL) {{ printf(\"{name}: %lld fault=%d\\n\", v, (int)fault); return 1; }}");
    }
    main.push_str("  return 0;\n}\n");
    fs::write(out.join("main.c"), main).expect("write main.c");
    let exe = out.join("run");
    let cc = Command::new("cc").args(["-O1", "-w"]).arg(format!("-I{}", lib.join("C").display())).arg(format!("-I{}", out.display()))
        .arg(out.join("main.c")).arg("-o").arg(&exe).arg("-lm").output().expect("run cc");
    assert!(cc.status.success(), "cc rejected MatIEC C for `{label}`:\n{}", String::from_utf8_lossy(&cc.stderr));
    let run = Command::new(&exe).output().expect("run ST binary");
    assert!(run.status.success(), "`{label}` ST result mismatch: {}", String::from_utf8_lossy(&run.stdout));
}

/// `call` with every integer literal as a JS `BigInt` (`f(3, -4)` -> `f(3n, -4n)`).
fn js_bigint_args(call: &str) -> String {
    let (mut out, mut word) = (String::new(), String::new());
    for c in call.chars().chain(std::iter::once(' ')) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        if !word.is_empty() && word.bytes().all(|b| b.is_ascii_digit()) {
            word.push('n');
        }
        out.push_str(&word);
        out.push(c);
        word.clear();
    }
    out.pop();
    out
}

#[derive(Clone, Copy, Debug)]
enum Host {
    C,
    Rust,
    Js,
}

/// Emits `src` for `host`, runs each `call` (SAL call syntax, integer / `true` arguments) in its
/// own process, and checks the result (`None`: the call must trap).
fn host_exec(host: Host, label: &str, src: &str, calls: &[(&str, Option<i64>)]) {
    let (target, ok) = match host {
        Host::C => (EmitTarget::C, tool_ok(Path::new("cc"), "--version")),
        Host::Rust => (EmitTarget::Rust, tool_ok(Path::new("rustc"), "--version")),
        Host::Js => (EmitTarget::Js, node_available()),
    };
    if !ok {
        return;
    }
    let code = emit(src, target);
    let dir = TempDir::new(&format!("{label}_{host:?}"));
    let arms: String = calls.iter().enumerate().map(|(i, (call, _))| match host {
        Host::C => format!("  if (k == {i}) printf(\"%lld\\n\", (long long)({call}));\n"),
        Host::Rust => format!("        {i} => ({call}) as i64,\n"),
        Host::Js => format!("  if (__k === {i}) __v = {};\n", js_bigint_args(call)),
    }).collect();
    let (file, program) = match host {
        Host::C => ("prog.c", format!("{code}\n#include <stdio.h>\n#include <stdlib.h>\nint main(int argc, char **argv) {{\n  int k = argc > 1 ? atoi(argv[1]) : -1;\n{arms}  return 0;\n}}\n")),
        Host::Rust => ("prog.rs", format!("{code}\nfn main() {{\n    let k: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(usize::MAX);\n    let v: i64 = match k {{\n{arms}        _ => 0,\n    }};\n    println!(\"{{v}}\");\n}}\n")),
        Host::Js => ("prog.mjs", format!("{code}\nconst __k = Number(process.argv[2]); let __v;\ntry {{\n{arms}  console.log(String(__v));\n}} catch (e) {{ process.exit(3); }}\n")),
    };
    let (path, exe) = (dir.path().join(file), dir.path().join("prog"));
    fs::write(&path, &program).expect("write program");
    let build = match host {
        Host::C => Some(Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]).arg(&path).arg("-o").arg(&exe).arg("-lm").output()),
        Host::Rust => Some(Command::new("rustc").args(["--edition", "2021", "-O", "-A", "warnings"]).arg(&path).arg("-o").arg(&exe).output()),
        Host::Js => None,
    };
    if let Some(build) = build {
        let build = build.expect("spawn compiler");
        assert!(build.status.success(), "{host:?} build of `{label}` failed:\n{}\n{program}", String::from_utf8_lossy(&build.stderr));
    }
    for (i, (call, want)) in calls.iter().enumerate() {
        let out = match host {
            Host::Js => Command::new("node").arg(&path).arg(i.to_string()).output(),
            _ => Command::new(&exe).arg(i.to_string()).output(),
        }.expect("run program");
        let got = out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().parse::<i64>().ok()).flatten();
        assert_eq!(got, *want, "{host:?} `{label}`: {call}");
    }
}

#[test]
fn st_locals_never_take_an_enumerator_type_function_or_matiec_pou_name() {
    let st = emit(SRC_NAMES, EmitTarget::St);
    for decl in ["vent_1 : ValveCommand;", "gain_1 : LINT;", "integral_1 : DINT;", "derivative_1 : DINT;", "ramp_1 : DINT;", "limits_1 : Limits;", "car_1 : Car;", "green_1 : LINT;"] {
        assert!(st.contains(&format!("    {decl}\n")), "missing `{decl}`:\n{st}");
    }
    st_exec("st_names", &st, &[
        ("decide", &[1, 0], 1), ("decide", &[0, 1], 1), ("decide", &[0, 0], 0), ("boosted", &[4], 9), ("piStep", &[100, 20, 10], 28),
        ("overHeat", &[60], 1), ("overHeat", &[10], 0), ("floorAfter", &[7], 8), ("goCount", &[1, 3], 6), ("goCount", &[0, 3], 0),
    ]);
}

#[test]
fn st_wrapping_arithmetic_is_reduced_to_the_target_width() {
    let st = emit(SRC_WRAP, EmitTarget::St);
    for needle in ["MOD 256)", "MOD 65536)", "MOD 4294967296)", "65536 - UINT_TO_ULINT("] {
        assert!(st.contains(needle), "missing `{needle}`:\n{st}");
    }
    st_exec("st_wrap", &st, &[
        ("wrapped", &[200, 100], 1), ("wrapped", &[100, 100], 0), ("rolledOver", &[65535], 1), ("rolledOver", &[5], 0),
        ("timerExpired", &[100, 65000, 500], 1), ("timerExpired", &[600, 500, 500], 0), ("mul16", &[65535, 65535], 1),
        ("subU32", &[1, 2], 4_294_967_295), ("addI8", &[100, 100], -56), ("mulI16", &[-300, 300], -24464),
    ]);
}

#[test]
fn st_arrays_are_named_types_passed_by_reference() {
    let st = emit(SRC_ARRAYS, EmitTarget::St);
    for needle in ["TYPE SAL_ARR_3_LINT : ARRAY[0..2] OF LINT;", "TYPE SAL_ARR_2_SAL_ARR_3_DINT : ARRAY[0..1] OF SAL_ARR_3_DINT;", "FUNCTION ramp3 : SAL_ARR_3_DINT", "    channels : SAL_ARR_3_LINT;"] {
        assert!(st.contains(needle), "missing `{needle}`:\n{st}");
    }
    assert!(st.lines().filter(|l| l.contains("ARRAY[")).all(|l| l.starts_with("TYPE SAL_ARR_")), "inline ARRAY type:\n{st}");
    let first = st.split_once("FUNCTION first : LINT").map_or("", |(_, rest)| rest.split_once("END_FUNCTION").map_or("", |(f, _)| f));
    assert!(first.contains("VAR_IN_OUT\n    xs : SAL_ARR_3_LINT;"), "array input not by reference:\n{first}");
    st_exec("st_arrays", &st, &[("callFirst", &[5], 5), ("wrap", &[9], 14), ("entry", &[5], 7007)]);
}

#[test]
fn st_shared_variants_wildcard_cases_and_trailing_underscores_are_valid_iec() {
    let st = emit(SRC_MISC, EmitTarget::St);
    for needle in ["TYPE Valve : (Valve_Open, Closed);", "TYPE Breaker : (Breaker_Open, Tripped);", "FUNCTION trail : LINT", "    x : LINT;"] {
        assert!(st.contains(needle), "missing `{needle}`:\n{st}");
    }
    assert!(!st.contains("::") && !st.contains("x_"), "invalid IEC identifier:\n{st}");
    let torque = st.split_once("FUNCTION torque").map_or("", |(_, rest)| rest.split_once("END_FUNCTION").map_or("", |(f, _)| f));
    assert!(!torque.contains("CASE"), "`case _`-only match must not emit an empty CASE:\n{torque}");
    st_exec("st_misc", &st, &[("valveCode", &[0], 1), ("valveCode", &[1], 0), ("breakerCode", &[0], 1), ("breakerCode", &[1], 2), ("torque", &[1], 42), ("trail", &[5], 6)]);
}

#[test]
fn rust_edit_slice_views_in_blocks_and_sub_slices_lend_mut() {
    let rs = emit(SRC_SLICES, EmitTarget::Rust);
    for needle in ["let mut scratch:", "let mut raw:", "let mut buf:", "sal_slice_sub_mut(&mut (buf)[..], "] {
        assert!(rs.contains(needle), "missing `{needle}`:\n{rs}");
    }
    let calls = [("loopPlain()", Some(3)), ("viaReturnMatch()", Some(1)), ("viaIfMatch(true)", Some(8)), ("loopFill()", Some(9)), ("subEntry(3)", Some(307)), ("subEntry(8)", Some(800))];
    host_exec(Host::Rust, "rust_slices", SRC_SLICES, &calls);
    host_exec(Host::Js, "rust_slices", SRC_SLICES, &calls);
}

#[test]
fn decimal_float_casts_and_negation_match_native_on_c_rust_js() {
    let src = format!("{SRC_DEC}\n{SRC_SWEEP}");
    // Expected values are the native runtime's (`sal run`, i.e. `sal_core` `Decimal128`).
    let calls = [
        ("tenthScale()", Some(1)), ("tenthMantissa()", Some(1)), ("tinyScale()", Some(20)), ("hugeDigits()", None),
        ("microsOf1005()", Some(1_004_999)), ("tinyMatches()", Some(1)), ("priceMatches()", Some(1)), ("negScale()", Some(2)), ("negZeroScale()", Some(5)),
        ("f2dSweep(12345, 3000)", Some(-3_999_516_243_346_314_347)), ("f2dSweep(777, 3000)", Some(-6_283_351_274_306_650_839)),
        ("d2fSweep(12345, 3000)", Some(-6_721_625_467_474_102_464)), ("d2fSweep(99, 3000)", Some(7_056_666_985_666_937_237)),
        ("pow2Sweep()", Some(6_143_688_007_497_483_258)),
    ];
    for host in [Host::C, Host::Rust, Host::Js] {
        host_exec(host, "decimal", &src, &calls);
    }
}
