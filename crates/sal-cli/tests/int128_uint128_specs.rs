//! Full-width parity through Int wrappers (the external test ABI is i64).

mod backend_parity;

use backend_parity::{Case, checked, run_object, temp_dir};
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object};

const SOURCE: &str = "
function mix128(x: Int, k: Int) returns Int
  let n: UInt128 = x as UInt128
  let hi: UInt128 = 0xffffffffffffffff0000000000000000
  let word = hi | n
  let rotated = rotateRight(rotateLeft(word, k as UInt32), k as UInt32)
  let quotient = rotated / (n + 1)
  let rem = rotated % (n + 1)
  let back = quotient * (n + 1) + rem
  return popCount(back) + leadingZeros(n) + trailingZeros(hi)
end

function signed128(x: Int) returns Int
  let a: Int128 = x as Int128
  let power: Int128 = 18446744073709551616
  let product = a * power
  let shifted = product >> 64
  return (shifted + product / power + product % power) as Int
end

function limits128(x: Int) returns Int
  let m: UInt128 = 340282366920938463463374607431768211455
  let low: Int128 = -170141183460469231731687303715884105728
  let a = min(m, UInt128::MAX - (x as UInt128))
  let b = max(low, Int128::MIN + (x as Int128))
  return popCount(a) + popCount(b) + popCount(Int128::MAX) + popCount(UInt128::MIN)
end

function match128(x: Int) returns Int
  let word = UInt128::MAX - (x as UInt128)
  return match word
  case 340282366920938463463374607431768211455
    7
  case 0xfffffffffffffffffffffffffffffffe
    8
  else
    9
  end
end

record Row128
  flag: Bool
  value: UInt128
end
function prefixSum(xs: Slice<UInt128>, count: Int) returns Option<UInt128>
  if count < 0 or count > sliceLength(xs)
    return None
  end
  var sum: UInt128 = 0
  for i in 0..count
    let term = sliceGet(xs, i)
    if term > UInt128::MAX - sum
      return None
    end
    sum = sum + term
  end
  return Some(sum)
end
function change128(edit xs: Slice<UInt128>, x: UInt128) returns Unit
  sliceSet(edit xs, 1, x)
end
function getRow128(xs: Slice<Row128>) returns UInt128
  let row = sliceGet(xs, 1)
  return row.value
end
function views128(k: Int) returns Int
  var xs: Array<UInt128, 2> = [0x80000000000000000000000000000000, 0]
  change128(asEditSlice(edit xs), k as UInt128)
  let total = prefixSum(asSlice(xs), 2)
  return popCount(unwrapOr(total, 0))
end
";

fn cases() -> Vec<Case> {
    vec![
        ("views128", vec![3], 3),
        ("match128", vec![0], 7),
        ("match128", vec![1], 8),
        ("match128", vec![2], 9),
        ("mix128", vec![0, 0], 256),
        ("mix128", vec![1, 127], 256),
        ("mix128", vec![3, 64], 256),
        ("signed128", vec![-1], -2),
        ("signed128", vec![1], 2),
        ("limits128", vec![0], 256),
        ("limits128", vec![1], 256),
    ]
}

#[test]
fn native_widths() {
    let module = checked(SOURCE);
    let dir = temp_dir("native128");
    let cases = cases();
    use crate::sal_interp::{EvalOutcome, EvalValue, eval_checked_module_with_args};
    for (name, args, want) in &cases {
        let args: Vec<_> = args.iter().copied().map(EvalValue::Int).collect();
        let got = eval_checked_module_with_args(&module, name, &args, 100_000).expect("burnin");
        assert_eq!(got, EvalOutcome::Value(EvalValue::Int(*want)), "{name}{args:?}");
    }
    let jit = compile_module_native(&module).expect("JIT");
    for (name, args, want) in &cases {
        assert_eq!(jit.call_i64(name, args).expect("call"), *want, "{name}{args:?}");
    }
    if sal_codegen::llvm::find_clang().is_some() {
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM");
            run_object(&format!("llvm_{opt:?}"), &dir, &art.object_bytes, &cases);
        }
        let aot = compile_module_object(&module).expect("AOT");
        run_object("aot", &dir, &aot.object_bytes, &cases);
    }
    if backend_parity::lean_available() {
        backend_parity::run_lean("lean128", &dir, &module, &cases);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[allow(dead_code)]
#[path = "../../sal-burnin/src/bigdec.rs"]
mod bigdec;

#[allow(dead_code)]
#[path = "../../sal-burnin/src/rng.rs"]
mod rng;

#[allow(dead_code)]
#[path = "../../sal-burnin/src/sal_interp.rs"]
mod sal_interp;

#[test]
fn wide_laws() {
    use std::process::Command;
    let dir = temp_dir("laws128");
    let path = dir.join("laws.sal");
    for solver in ["rust", "z3"] {
        if solver == "z3" && std::env::var_os("SAL_Z3").is_none() && Command::new("z3").arg("-version").output().is_err() { continue; }
        for valid in [true, false] {
            let op = if valid { "==" } else { "!=" };
            let src = format!("law wideIdentity(x: UInt128)\n ensures (x ^ 0) {op} x\nend\nlaw signedIdentity(x: Int128)\n ensures (x ^ 0) {op} x\nend\n");
            std::fs::write(&path, src).expect("write law");
            let mut command = Command::new(env!("CARGO_BIN_EXE_sal"));
            command.args(["prove", "--solver", solver, "--no-cache", "--json"]);
            let lean = solver == "rust" && backend_parity::lean_available();
            if lean { command.arg("--lean"); }
            let output = command.arg(&path).output().expect("prove");
            let stdout = String::from_utf8_lossy(&output.stdout);
            let rows: Vec<_> = stdout.lines().filter(|l| l.contains("Ensures")).collect();
            assert_eq!(rows.len(), 2, "{stdout}");
            assert_eq!(output.status.success(), valid, "{solver}: {stdout} {}", String::from_utf8_lossy(&output.stderr));
            for row in rows {
                if valid {
                    assert!(row.contains("\"status\":\"proved\""), "{stdout}");
                    if lean { assert!(row.contains("\"trust\":\"kernel\""), "{stdout}"); }
                } else {
                    assert!(!row.contains("\"trust\":\"kernel\""), "{stdout}");
                    assert!(row.contains("\"status\":\"refuted\"") && row.contains("x = "), "{solver}: {stdout}");
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn wide_c_abi() {
    use std::{fs, process::Command};
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = temp_dir("header128");
    let src = dir.join("wide.sal");
    fs::write(&src, SOURCE).expect("source");
    let sal = |flags: &[&str]| {
        let result = Command::new(env!("CARGO_BIN_EXE_sal")).args(flags).arg(&src).output().expect("sal");
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        result.stdout
    };
    let header = sal(&["emit", "c", "--header"]);
    fs::write(dir.join("wide.h"), &header).expect("header");
    fs::write(dir.join("caller.c"), r#"
#include "wide.h"
#include <stddef.h>
typedef unsigned __int128 Word;
typedef __sal_opt_UInt128 Opt;
_Static_assert(sizeof(Opt)==32 && _Alignof(Opt)==16 && offsetof(Opt,data)==16, "option layout");
_Static_assert(sizeof(Row128)==32 && offsetof(Row128,value)==16, "record layout");
int main(void) {
    Word high = ((Word)1 << 127);
    Word xs[] = {high, 0};
    sal_slice_unsigned___int128 view = {xs,2,0};
    change128(&view, high - 1);
    if (xs[1] != high - 1) return 1;
    Opt result = {0};
    prefixSum(&view, 2, &result);
    if (!result.tag || result.data.__sal_opt_UInt128__Some.value != ~(Word)0) return 2;
    change128(&view, high);
    prefixSum(&view, 2, &result);
    if (result.tag) return 3;
    Row128 rows[2] = {0};
    rows[1].value = high + 7;
    sal_slice_Row128 records = {rows,2,0};
    return getRow128(&records) != high + 7;
}
"#).expect("caller");
    let module = checked(SOURCE);
    let llvm = compile_module_llvm_object(&module, &LlvmBuildOptions::default()).expect("llvm");
    let aot = compile_module_object(&module).expect("aot");
    for bytes in [llvm.object_bytes, aot.object_bytes] {
        fs::write(dir.join("wide.o"), bytes).expect("object");
        let result = Command::new(&clang).current_dir(&dir)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "caller.c", "wide.o", "-o", "caller"])
            .output().expect("clang");
        assert!(result.status.success(), "{}\n{}", String::from_utf8_lossy(&header), String::from_utf8_lossy(&result.stderr));
        assert!(Command::new(dir.join("caller")).status().expect("caller").success());
    }
    fs::write(&src, SOURCE.split("record Row128").next().expect("scalars")).expect("source");
    let rust = sal(&["emit", "rust"]);
    fs::write(dir.join("wide.rs"), rust).expect("rust");
    let result = Command::new("rustc").current_dir(&dir).args(["--edition=2024", "--crate-type=lib", "wide.rs"]).output().expect("rustc");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    fs::write(dir.join("wide.c"), sal(&["emit", "c"])).expect("c");
    let result = Command::new(clang).current_dir(&dir).args(["-std=c11", "-c", "wide.c"]).output().expect("clang");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn wide_traps() {
    use crate::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args};
    use sal_codegen::emit::{LeanEmitOptions, emit_lean_from_module};
    use std::{fmt::Write as _, fs, process::Command};
    let cases = [
        ("Int128::MAX + (x as Int128)", 1, SalFault::Overflow),
        ("Int128::MIN - (x as Int128)", 1, SalFault::Overflow),
        ("UInt128::MIN - (x as UInt128)", 1, SalFault::Overflow),
        ("UInt128::MAX + (x as UInt128)", 1, SalFault::Overflow),
        ("Int128::MIN / (x as Int128)", -1, SalFault::Overflow),
        ("Int128::MIN % (x as Int128)", -1, SalFault::Overflow),
        ("Int128::MAX / (x as Int128)", 0, SalFault::DivByZero),
        ("UInt128::MAX % (x as UInt128)", 0, SalFault::DivByZero),
        ("UInt128::MAX << (x as UInt128)", 128, SalFault::Overflow),
        ("Int128::MAX >> (x as Int128)", 128, SalFault::Overflow),
        ("Int128::MAX << (x as Int128)", -1, SalFault::Overflow),
        ("(x as Int128) as UInt128", -1, SalFault::CastOverflow),
        ("(UInt128::MAX - (x as UInt128)) as Int128", 0, SalFault::CastOverflow),
        ("(Int128::MAX - (x as Int128)) as Int64", 0, SalFault::CastOverflow),
        ("(UInt128::MAX - (x as UInt128)) as UInt64", 0, SalFault::CastOverflow),
        ("UInt128::MAX * (x as UInt128)", 2, SalFault::Overflow),
        ("Int128::MIN * (x as Int128)", -1, SalFault::Overflow),
        ("-(Int128::MIN + (x as Int128))", 0, SalFault::Overflow),
    ];
    let mut src = String::new();
    let mut c = String::from("#include <stdint.h>\n#include <stdlib.h>\n#include <signal.h>\n\
            static void caught(int sig) { (void)sig; _Exit(73); }\n\
            int main(int argc, char **argv) { if(argc!=2)return 0;\n\
            signal(SIGILL,caught); signal(SIGABRT,caught);\n\
            switch(atoi(argv[1])) {\n");
    let mut evals = String::new();
    for (i, (expr, x, _)) in cases.iter().enumerate() {
        writeln!(src, "function fault{i}(x: Int) returns Int\n  let y = {expr}\n  return popCount(y)\nend").expect("source");
        writeln!(c, "case {i}: {{ extern int64_t fault{i}(int64_t); fault{i}({x}); break; }}").expect("C");
        writeln!(evals, "#eval verdict (Parity.fault{i} ({x} : Int64))").expect("Lean");
    }
    c.push_str("} return 0; }");
    let module = checked(&src);
    let jit = compile_module_native(&module).expect("JIT");
    for (i, (expr, x, fault)) in cases.iter().enumerate() {
        let name = format!("fault{i}");
        let got = eval_checked_module_with_args(&module, &name, &[EvalValue::Int(*x)], 10_000).expect("burnin");
        assert_eq!(got, EvalOutcome::Fault(fault.clone()), "{expr}");
        assert!(jit.call_i64(&name, &[*x]).is_err(), "{expr}");
    }
    let dir = temp_dir("trap128");
    if sal_codegen::llvm::find_clang().is_some() {
        let mut objects = vec![compile_module_object(&module).expect("AOT").object_bytes];
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
            objects.push(compile_module_llvm_object(&module, &options).expect("LLVM").object_bytes);
        }
        for bytes in objects {
            let obj = dir.join("fault.o");
            let exe = dir.join("fault");
            fs::write(&obj, bytes).expect("object");
            sal_codegen::aot::link_c_harness(&obj, &c, &exe).expect("link");
            for (i, (expr, _, _)) in cases.iter().enumerate() {
                let status = Command::new(&exe).current_dir(&dir).arg(i.to_string()).status().expect("run");
                assert_eq!(status.code(), Some(73), "did not trap: {expr}");
            }
        }
    }
    if backend_parity::lean_available() {
        let opts = LeanEmitOptions { namespace: "Parity".into(), source: "fault.sal".into(), allow_unproved: true, ..LeanEmitOptions::default() };
        let mut lean = emit_lean_from_module(&module, None, &opts).expect("emit").source;
        lean.push_str("\ndef verdict (v : Except SalRt.SalFault Int64) : Bool := match v with | .error _ => true | .ok _ => false\n");
        lean.push_str(&evals);
        let path = dir.join("Fault.lean");
        fs::write(&path, lean).expect("lean");
        let run = backend_parity::lean_command().arg(path).output().expect("lean");
        let output = String::from_utf8_lossy(&run.stdout);
        assert!(run.status.success(), "{output}");
        assert_eq!(output.lines().filter(|line| *line == "true").count(), cases.len(), "{output}");
    }
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn wide_cast_matrix() {
    use crate::sal_interp::{EvalOutcome, EvalValue, eval_checked_module_with_args};
    use std::fmt::Write as _;
    let mut source = String::new();
    let cases = [
        ("throughInt128toInt8", "Int128", "Int8"),
        ("throughUInt128toInt8", "UInt128", "Int8"),
        ("throughInt128toInt16", "Int128", "Int16"),
        ("throughUInt128toInt16", "UInt128", "Int16"),
        ("throughInt128toInt32", "Int128", "Int32"),
        ("throughUInt128toInt32", "UInt128", "Int32"),
        ("throughInt128toInt64", "Int128", "Int64"),
        ("throughUInt128toInt64", "UInt128", "Int64"),
        ("throughInt128toInt", "Int128", "Int"),
        ("throughUInt128toInt", "UInt128", "Int"),
        ("throughInt128toUInt8", "Int128", "UInt8"),
        ("throughUInt128toUInt8", "UInt128", "UInt8"),
        ("throughInt128toUInt16", "Int128", "UInt16"),
        ("throughUInt128toUInt16", "UInt128", "UInt16"),
        ("throughInt128toUInt32", "Int128", "UInt32"),
        ("throughUInt128toUInt32", "UInt128", "UInt32"),
        ("throughInt128toUInt64", "Int128", "UInt64"),
        ("throughUInt128toUInt64", "UInt128", "UInt64"),
    ];
    for (name, wide, small) in cases {
        writeln!(source, "function {name}(x: Int) returns Int\n  let a = x as {small}\n  let b = a as {wide}\n  return (b as {small}) as Int\nend").expect("source");
    }
    let module = checked(&source);
    let jit = compile_module_native(&module).expect("JIT");
    for (name, _, _) in cases {
        let got = eval_checked_module_with_args(&module, name, &[EvalValue::Int(127)], 10_000).expect("burnin");
        assert_eq!(got, EvalOutcome::Value(EvalValue::Int(127)), "{name}");
        assert_eq!(jit.call_i64(name, &[127]).expect("cast"), 127, "{name}");
    }
    let args: Vec<Case> = cases.iter().map(|&(name, _, _)| (name, vec![127], 127)).collect();
    let dir = temp_dir("cast128");
    if sal_codegen::llvm::find_clang().is_some() {
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
            let obj = compile_module_llvm_object(&module, &options).expect("LLVM");
            run_object("llvm", &dir, &obj.object_bytes, &args);
        }
        let aot = compile_module_object(&module).expect("AOT");
        run_object("aot", &dir, &aot.object_bytes, &args);
    }
    if backend_parity::lean_available() {
        backend_parity::run_lean("casts", &dir, &module, &args);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn refute_upper_half_with_z3() {
    use std::process::Command;
    if std::env::var_os("SAL_Z3").is_none() && Command::new("z3").arg("-version").output().is_err() { return; }
    let dir = temp_dir("upper128");
    let path = dir.join("counterexample.sal");
    std::fs::write(&path, "law notAllOnes(x: UInt128)\n ensures (x ^ 0) != UInt128::MAX\nend\n").expect("law");
    let output = Command::new(env!("CARGO_BIN_EXE_sal")).args(["prove", "--solver", "z3", "--json", "--no-cache"]).arg(&path).output().expect("prove");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success(), "{stdout}");
    assert!(stdout.contains("\"status\":\"refuted\"") && stdout.contains(&u128::MAX.to_string()), "{stdout}");
    let _ = std::fs::remove_dir_all(dir);
}
