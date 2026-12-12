//! `popCount` on the source emitters: every integer width (masking narrow and sign-extended
//! values to their own width) compiles and runs to the reference result on C11, Rust,
//! Swift, JS, Kotlin, IEC 61131-3 ST and WGSL wherever the toolchain is installed, and the
//! WGSL subset rejects a 64-bit operand instead of counting a narrowed value.

mod common;

use common::{TempDir, check_sal, node_available};
use sal_emit::{EmitTarget, emit_module};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const POP_ALL: &str = "function entry(k: Int32) returns Int
  let i8v: Int8 = (k as Int8) - 1
  let u8v: UInt8 = 0xAA
  let i16v: Int16 = (k as Int16) - 32767 - 1
  let u16v: UInt16 = 65535
  let i32v: Int32 = k - 2147483647 - 1
  let u32v: UInt32 = 0x5555_5555
  let i64v: Int = (k as Int) - 1
  let u64v: UInt64 = ~(k as UInt64)
  var r = popCount(i8v) + popCount(u8v) * 100 + popCount(i16v) * 10000 + popCount(u16v) * 1000000
  r = r + popCount(i32v) * 100000000 + popCount(u32v) * 10000000000
  r = r + leadingZeros(i8v) * 100 + trailingZeros(i8v)
  r = r + trailingZeros(i16v) * 10000 + leadingZeros(u64v) * 1000000
  return r + popCount(i64v) * 1000000000000 + popCount(u64v) * 100000000000000
end
";

/// The same counts for the 32-bit-only WGSL subset.
const POP_32: &str = "function entry(k: Int32) returns Int32
  let u32v: UInt32 = 0x5555_5555
  let i32v: Int32 = k - 2147483647 - 1
  return (popCount(u32v) + popCount(i32v) * 100 + leadingZeros(k) * 10000 + trailingZeros(k) * 1000000) as Int32
end
";

const KS: [i32; 3] = [0, 1, 2];

fn ones(v: i64, bits: u32) -> i64 {
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    i64::from((v.cast_unsigned() & mask).count_ones())
}

fn want_all(k: i32) -> i64 {
    let byte = i8::try_from(k - 1).expect("in range");
    let word = i16::try_from(k - 32_768).expect("in range");
    let zeros = byte.leading_zeros() * 100 + byte.trailing_zeros() + word.trailing_zeros() * 10_000;
    let k = i64::from(k);
    i64::from(zeros + (!k).leading_zeros() * 1_000_000) + ones(k - 1, 8) + 4 * 100 + ones(k - 32_768, 16) * 10_000 + 16 * 1_000_000 + ones(k - 2_147_483_648, 32) * 100_000_000
        + 16 * 10_000_000_000 + ones(k - 1, 64) * 1_000_000_000_000 + ones(!k, 64) * 100_000_000_000_000
}

fn want_32(k: i32) -> i64 {
    let zeros = k.leading_zeros() * 10_000 + k.trailing_zeros() * 1_000_000;
    let k = i64::from(k);
    i64::from(zeros) + 16 + ones(k - 2_147_483_648, 32) * 100
}

fn emit(src: &str, target: EmitTarget) -> String {
    emit_module(&check_sal(src), target).unwrap_or_else(|e| panic!("emit {target:?}: {e}"))
}

fn tool(cands: &[&str], probes: &[&str]) -> Option<PathBuf> {
    let ok = |c: &PathBuf, p: &str| Command::new(c).arg(p).output().is_ok_and(|o| o.status.success());
    cands.iter().map(|c| PathBuf::from(c.replace('~', &std::env::var("HOME").unwrap_or_default()))).find(|c| probes.iter().any(|p| ok(c, p)))
}

fn run_ok(cmd: &mut Command, what: &str) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("spawn {what}: {e}"));
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert!(out.status.success(), "{what} failed:\n{}\n{}", text(&out.stdout), text(&out.stderr));
    text(&out.stdout)
}

/// Compiles `source` with `compiler args.. file -o prog`, then checks every `k`.
fn compile_and_check(target: &str, file: &str, source: &str, compiler: &Path, args: &[&str]) {
    let dir = TempDir::new(&format!("popcount_{target}"));
    let (src_path, bin) = (dir.path().join(file), dir.path().join("prog"));
    fs::write(&src_path, source).expect("write source");
    run_ok(Command::new(compiler).args(args).arg(&src_path).arg("-o").arg(&bin), &format!("{target}:\n{source}"));
    for k in KS {
        let out = run_ok(Command::new(&bin).arg(k.to_string()), target);
        assert_eq!(out.trim(), want_all(k).to_string(), "{target} k={k}");
    }
}

#[test]
fn popcount_c11_and_rust_execute() {
    let main = "#include <stdio.h>\n#include <stdlib.h>\nint main(int argc, char **argv) {\n  if (argc < 2) return 2;\n  printf(\"%lld\\n\", (long long)entry((int32_t)atoi(argv[1])));\n  return 0;\n}\n";
    let c = format!("{}\n{main}", emit(POP_ALL, EmitTarget::C));
    assert!(c.contains("sal_popcnt_i8") || c.contains("sal_popcnt_"), "{c}");
    compile_and_check("c11", "prog.c", &c, Path::new("cc"), &["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]);
    let rustc = PathBuf::from(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()));
    let main = "fn main() {\n    let k: i32 = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(0);\n    println!(\"{}\", entry(k));\n}\n";
    compile_and_check("rust", "prog.rs", &format!("{}\n{main}", emit(POP_ALL, EmitTarget::Rust)), &rustc, &["-O", "-D", "warnings"]);
}

#[test]
fn popcount_swift_executes() {
    let Some(swiftc) = tool(&["swiftc", "~/.local/bin/swiftc"], &["--version"]) else { return };
    let main = "let k = Int32(CommandLine.arguments[1]) ?? 0\nprint(entry(k))\n";
    compile_and_check("swift", "main.swift", &format!("{}\n{main}", emit(POP_ALL, EmitTarget::Swift)), &swiftc, &["-Onone"]);
}

#[test]
fn popcount_js_executes() {
    if !node_available() { return }
    let dir = TempDir::new("popcount_js");
    fs::write(dir.path().join("mod.mjs"), emit(POP_ALL, EmitTarget::Js)).expect("write JS");
    fs::write(dir.path().join("run.mjs"), "import { entry } from './mod.mjs';\nconsole.log(String(entry(BigInt(process.argv[2]))));\n").expect("write driver");
    for k in KS {
        let out = run_ok(Command::new("node").arg(dir.path().join("run.mjs")).arg(k.to_string()), "node");
        assert_eq!(out.trim(), want_all(k).to_string(), "js k={k}");
    }
}

#[test]
fn popcount_kotlin_executes() {
    let Some(kotlinc) = tool(&["kotlinc", "~/.local/bin/kotlinc"], &["-version"]) else { return };
    let dir = TempDir::new("popcount_kotlin");
    let mut main = String::from("fun main() {\n");
    for k in KS {
        let _ = writeln!(main, "    println(entry({k}))");
    }
    fs::write(dir.path().join("Pop.kt"), emit(POP_ALL, EmitTarget::Kotlin)).expect("write Kotlin");
    fs::write(dir.path().join("Main.kt"), main + "}\n").expect("write Kotlin main");
    let jar = dir.path().join("pop.jar");
    run_ok(Command::new(&kotlinc).arg(dir.path().join("Pop.kt")).arg(dir.path().join("Main.kt")).args(["-include-runtime", "-nowarn", "-d"]).arg(&jar), "kotlinc");
    let out = run_ok(Command::new("java").arg("-jar").arg(&jar), "java -jar");
    let want: Vec<String> = KS.iter().map(|&k| want_all(k).to_string()).collect();
    assert_eq!(out.lines().collect::<Vec<_>>(), want, "kotlin");
}

#[test]
fn popcount_wgsl_subset() {
    let wgsl = emit(POP_32, EmitTarget::Wgsl);
    assert!(wgsl.contains("countOneBits") && wgsl.contains("countLeadingZeros") && wgsl.contains("countTrailingZeros"), "{wgsl}");
    let wide = "function entry(k: Int32) returns Int32\n  let x: Int = (k as Int) - 1\n  return popCount(x) as Int32\nend\n";
    let err = emit_module(&check_sal(wide), EmitTarget::Wgsl).expect_err("a 64-bit popCount must not narrow");
    assert!(err.to_string().contains("64") || err.to_string().contains("WGSL"), "{err}");
    let Some(runner) = tool(&["sal-wgsl-runner", "~/.local/bin/sal-wgsl-runner"], &["--version"]) else { return };
    let dir = TempDir::new("popcount_wgsl");
    for k in KS {
        let path = dir.path().join(format!("case_{k}.wgsl"));
        fs::write(&path, format!("{wgsl}\nfn p111_case() -> i32 {{\n    return entry({k});\n}}\n")).expect("write WGSL");
        let out = run_ok(Command::new(&runner).arg(&path).args(["--entry", "p111_case"]), "wgsl runner");
        let got = out.trim().strip_prefix("RESULT=").and_then(|r| r.split_whitespace().next()).unwrap_or(out.trim()).to_string();
        assert_eq!(got, want_32(k).to_string(), "wgsl k={k}");
    }
}

/// MatIEC `iec2c` lowers the ST (one bit test per bit in `SAL_POPCNT_<T>`) to C.
#[test]
fn popcount_st_executes() {
    let st = emit(POP_ALL, EmitTarget::St);
    assert!(st.contains("FUNCTION SAL_POPCNT_SINT : LINT") && st.contains("FUNCTION SAL_POPCNT_ULINT : LINT"), "{st}");
    let Some(iec2c) = tool(&["iec2c", "~/.local/bin/iec2c"], &["-v", "-h"]) else { return };
    let home = PathBuf::from(std::env::var("HOME").unwrap_or_default());
    let libs = [PathBuf::from("/usr/share/matiec/lib"), PathBuf::from("/usr/local/share/matiec/lib"), home.join(".local/share/matiec/lib")];
    let Some(lib) = libs.into_iter().find(|d| d.join("C/iec_std_lib.h").is_file()) else { return };
    let dir = TempDir::new("popcount_st");
    let out_dir = dir.path().join("out");
    fs::create_dir_all(&out_dir).and_then(|()| fs::write(dir.path().join("prog.st"), &st)).expect("write ST");
    run_ok(Command::new(&iec2c).args(["-f", "-l", "-p", "-I"]).arg(&lib).arg("-T").arg(&out_dir).arg(dir.path().join("prog.st")), &format!("iec2c\n{st}"));
    let pous = fs::read_to_string(out_dir.join("POUS.c")).expect("POUS.c");
    let c_fn = pous.lines().find_map(|l| {
        let (ty, rest) = l.trim_start().trim_start_matches("static ").split_once(' ')?;
        let fname = rest.split_once('(')?.0.trim();
        (matches!(ty, "LINT" | "DINT") && fname.trim_start_matches('_').eq_ignore_ascii_case("entry")).then(|| fname.to_string())
    }).unwrap_or_else(|| panic!("no ENTRY in POUS.c:\n{pous}"));
    let accessor = if lib.join("C/accessor.h").is_file() { "#include \"accessor.h\"\n" } else { "" };
    let main = format!("#include \"iec_std_lib.h\"\n{accessor}#include \"POUS.h\"\n#include \"POUS.c\"\n#include <stdio.h>\n#include <stdlib.h>\n\
        TIME __CURRENT_TIME;\nBOOL __DEBUG;\nint main(int argc, char **argv) {{\n  (void)argc;\n  BOOL eno = 0, fault = 0; DINT code = 0;\n\
        long long v = (long long){c_fn}(1, &eno, (DINT)atoi(argv[1]), &fault, &code);\n  if (fault) return 3;\n  printf(\"%lld\\n\", v);\n  return 0;\n}}\n");
    let inc = format!("-I{}", lib.join("C").display());
    let main_path = out_dir.join("main.c");
    fs::write(&main_path, main).expect("write main.c");
    let bin = out_dir.join("prog");
    run_ok(Command::new("cc").args(["-O1", "-w", &inc, &format!("-I{}", out_dir.display())]).arg(&main_path).arg("-o").arg(&bin), "cc st");
    for k in KS {
        assert_eq!(run_ok(Command::new(&bin).arg(k.to_string()), "st").trim(), want_all(k).to_string(), "st k={k}");
    }
}
