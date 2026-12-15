//! Stress wave 4B regressions: native symbol hijacking (P0-17a), `__sal_*` helper linkage
//! (P1-05), `Decimal` loop memory (P1-14), the recursion stack guard (P1-22) and native code
//! size (P2-16). Every case builds real objects with `sal build` and links them with `cc`.

use sal_codegen::runtime::{
    live_decimal_bytes_allocations, sal_rt_dec_add, sal_rt_dec_eq, sal_rt_dec_from_scaled, sal_rt_dec_mark,
    sal_rt_dec_release_from, sal_rt_live_allocations,
};
use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

/// Scratch directory removed on drop.
struct SymScratch(PathBuf);

impl Drop for SymScratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sym_scratch(tag: &str) -> SymScratch {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_stress_sym_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("scratch dir");
    SymScratch(dir)
}

fn sym_sal(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).output().expect("run sal")
}

fn sym_text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// `sal <args>` must succeed; returns its output text.
fn sym_sal_ok(dir: &Path, args: &[&str]) -> String {
    let out = sym_sal(dir, args);
    assert!(out.status.success(), "sal {args:?} failed:\n{}", sym_text(&out));
    sym_text(&out)
}

/// Link `objs` with the C `main` in `driver` into `dir/exe` (the system `cc`).
fn sym_link(dir: &Path, driver: &str, objs: &[&str]) -> PathBuf {
    fs::write(dir.join("main.c"), driver).expect("write driver");
    let out = Command::new("cc").current_dir(dir).arg("main.c").args(objs).args(["-o", "exe"]).output().expect("run cc");
    assert!(out.status.success(), "cc {objs:?} failed:\n{}", sym_text(&out));
    dir.join("exe")
}

fn sym_run(dir: &Path, exe: &Path, args: &[&str]) -> Output {
    Command::new(exe).current_dir(dir).args(args).output().expect("run linked binary")
}

/// Summed `.text*` bytes of a little-endian ELF64 object (`None` for any other format).
fn sym_elf_text_bytes(obj: &Path) -> Option<u64> {
    let b = fs::read(obj).ok()?;
    if !b.starts_with(b"\x7fELF") || b.get(4) != Some(&2) {
        return None;
    }
    let word = |off: usize, w: usize| b.get(off..off + w).map(|f| f.iter().rev().fold(0_u64, |a, &x| (a << 8) | u64::from(x)));
    let at = |v: u64| usize::try_from(v).ok();
    let (table, entsize, count, strndx) = (at(word(0x28, 8)?)?, at(word(0x3A, 2)?)?, at(word(0x3C, 2)?)?, at(word(0x3E, 2)?)?);
    let strtab = at(word(table + strndx * entsize + 0x18, 8)?)?;
    let mut total = 0;
    for i in 0..count {
        let hdr = table + i * entsize;
        let name = b.get(strtab + at(word(hdr, 4)?)?..)?;
        let name = &name[..name.iter().position(|&c| c == 0)?];
        if name == b".text" || name.starts_with(b".text.") {
            total += word(hdr + 0x20, 8)?;
        }
    }
    Some(total)
}

const RESERVED_SAL: &str = "\
function memset(a: Int, b: Int) returns Int effects none
do
  return a + b
end

function malloc(n: Int) returns Int effects none
do
  return n * 2
end

function abort(n: Int) returns Int effects none
do
  return n - 1
end

function useAll(x: Int) returns Int effects none
do
  let arr = [x; 64]
  return memset(arr[3], 1) + malloc(x) + abort(x)
end
";

const RESERVED_C: &str = "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\
int64_t useAll(int64_t);\nint main(void) { char *b = malloc(100); memset(b, 7, 100);\n\
  printf(\"%lld %d\\n\", (long long)useAll(5), b[50]); free(b); return 0; }\n";

/// P0-17a: `function memset` / `malloc` / `abort` never become global C symbols. Exporting
/// one is a clean error on both native backends; as an internal helper (`--entry useAll`) it
/// is renamed, so libc's allocator and `memset` keep working and the IR stays valid.
#[test]
fn p0_17a_reserved_c_symbols_never_hijack_libc() {
    let dir = sym_scratch("reserved");
    let d = &dir.0;
    fs::write(d.join("res.sal"), RESERVED_SAL).expect("write");
    assert!(sym_sal_ok(d, &["run", "res.sal", "useAll", "5"]).contains("useAll([5]) = 20"), "the JIT keeps plain names");
    for mode in [&[][..], &["--release"][..]] {
        let args = [&["build", "--target", "native"][..], mode, &["res.sal", "-o", "res.o"]].concat();
        let out = sym_sal(d, &args);
        assert!(!out.status.success() && sym_text(&out).contains("reserved C symbol `memset`"), "{mode:?}: {}", sym_text(&out));
    }
    sym_sal_ok(d, &["build", "--target", "native", "--release", "--entry", "useAll", "res.sal", "-o", "res.o"]);
    let exe = sym_link(d, RESERVED_C, &["res.o"]);
    let out = sym_run(d, &exe, &[]);
    assert!(out.status.success(), "hijacked libc: {out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "20 7");
    let ir = sym_sal_ok(d, &["emit", "llvm", "--entry", "useAll", "res.sal"]);
    assert!(ir.contains("@\".sal.fn.abort\"(") && ir.contains("declare void @abort()"), "{ir}");
}

const LINK_A_SAL: &str = "\
record PtA
  x: Int
  y: Int
end

function aEntry(n: Int) returns Int effects none
do
  let p = PtA(x: n, y: 2)
  let q = PtA(x: n, y: 2)
  let bump = function(v: Int) returns Int do
    return v + 1
  end
  let mut same = 0
  if p == q
    same = 1
  end
  return max(n, 3) + min(n, 1) + bump(n) + same
end
";

/// P1-05: two separately built objects that both carry `__sal_max_Int`, `__sal_min_Int`,
/// `__sal_eq_PtA` and `__sal_closure_0` link into one binary (Cranelift AOT and LLVM).
#[test]
fn p1_05_two_sal_objects_with_synthesized_helpers_link_together() {
    let dir = sym_scratch("link");
    let d = &dir.0;
    fs::write(d.join("a.sal"), LINK_A_SAL).expect("write");
    let b_sal = LINK_A_SAL.replace("aEntry", "bEntry").replace("y: 2)\n  let bump", "y: 3)\n  let bump").replace("v + 1", "v + 2");
    fs::write(d.join("b.sal"), b_sal).expect("write");
    let driver = "#include <stdint.h>\n#include <stdio.h>\nint64_t aEntry(int64_t);\nint64_t bEntry(int64_t);\n\
                  int main(void) { printf(\"%lld %lld\\n\", (long long)aEntry(5), (long long)bEntry(5)); return 0; }\n";
    for mode in [&[][..], &["--release"][..]] {
        for name in ["a", "b"] {
            let (src, obj) = (format!("{name}.sal"), format!("{name}.o"));
            let built = sym_sal_ok(d, &[&["build", "--target", "native"][..], mode, &[src.as_str(), "-o", obj.as_str()]].concat());
            assert!(!built.contains("__sal_"), "{mode:?}: synthesized helpers are not exports:\n{built}");
        }
        let out = sym_run(d, &sym_link(d, driver, &["a.o", "b.o"]), &[]);
        assert!(out.status.success(), "{mode:?}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "13 13", "{mode:?}: each object keeps its own closure and equality");
    }
}

const DECIMAL_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int

function liveAfter(n: Int) returns Int effects [alloc]
do
  let before = sal_rt_live_allocations()
  let mut total: Decimal = 0.00
  let step: Decimal = 0.01
  for i in 0..n
    total = total + step
  end
  return (sal_rt_live_allocations() - before) * 1000000 + decimalMantissa(total)
end
";

/// P1-14: a 50k-iteration `Decimal` accumulation holds O(1) runtime handles (it used to keep
/// one table entry per iteration until the function returned), natively and in the runtime.
#[test]
fn p1_14_decimal_loop_runs_in_constant_memory() {
    let dir = sym_scratch("decimal");
    fs::write(dir.0.join("dec.sal"), DECIMAL_SAL).expect("write");
    let out = sym_sal_ok(&dir.0, &["run", "dec.sal", "liveAfter", "50000"]);
    assert!(out.contains("liveAfter([50000]) = 500\n"), "0 live handles and 500 (normalized) expected:\n{out}");
    let (live, tables) = (sal_rt_live_allocations(), live_decimal_bytes_allocations());
    let mark = sal_rt_dec_mark();
    let (mut acc, step) = (sal_rt_dec_from_scaled(0, 2), sal_rt_dec_from_scaled(1, 2));
    for _ in 0..100_000 {
        acc = sal_rt_dec_add(acc, step);
    }
    assert_eq!(sal_rt_dec_eq(acc, sal_rt_dec_from_scaled(100_000, 2)), 1, "0.01 summed 100k times is 1000");
    assert_eq!((sal_rt_live_allocations(), live_decimal_bytes_allocations()), (live, tables), "packed words own nothing");
    let wide = sal_rt_dec_from_scaled(i64::MAX, 4);
    assert!(wide > 0 && live_decimal_bytes_allocations() == tables + 1, "wide values still use the table");
    assert_eq!(sal_rt_dec_release_from(mark, -1), 1);
    assert_eq!(live_decimal_bytes_allocations(), tables);
}

const RECURSION_SAL: &str = "\
function depth(n: Int) returns Int effects none
do
  if n <= 0
    return 0
  end
  return depth(n - 1) + 1
end

test \"shallow\"
  assertEq(depth(10), 10)
end

test \"deep\"
  assertEq(depth(20000), 20000)
end

test \"bottomless\"
  assertEq(depth(100000000), 100000000)
end

test \"after\"
  assertEq(depth(5), 5)
end
";

/// P1-22: unbounded recursion traps cleanly: `sal test` reports the failing test and runs the
/// next one, and AOT / LLVM binaries stop on a trap signal, never `SIGSEGV`. Non-recursive
/// kernels (the `ci_budgets` fixture) carry no guard.
#[test]
fn p1_22_deep_recursion_traps_cleanly() {
    let dir = sym_scratch("recursion");
    let d = &dir.0;
    fs::write(d.join("rec.sal"), RECURSION_SAL).expect("write");
    let out = sym_sal(d, &["test", "rec.sal"]);
    let report = sym_text(&out);
    assert!(out.status.code().is_some(), "the test runner itself must not die: {out:?}");
    for line in ["PASS test  shallow", "FAIL test  bottomless", "PASS test  after"] {
        assert!(report.contains(line), "missing `{line}`:\n{report}");
    }
    assert!(report.contains("test  deep\n") || report.contains("test  deep:"), "{report}");
    let driver = "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\nint64_t depth(int64_t);\n\
                  int main(int c, char **v) { (void)c; printf(\"%lld\\n\", (long long)depth(atoll(v[1]))); return 0; }\n";
    for mode in [&[][..], &["--release"][..]] {
        sym_sal_ok(d, &[&["build", "--target", "native"][..], mode, &["rec.sal", "-o", "rec.o"]].concat());
        let exe = sym_link(d, driver, &["rec.o"]);
        let ok = sym_run(d, &exe, &["2000"]);
        assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "2000", "{mode:?}");
        let deep = sym_run(d, &exe, &["100000000"]);
        // SIGILL / SIGTRAP (Cranelift hardware trap) or SIGABRT (LLVM `@.sal.trap`), not SIGSEGV.
        assert!(matches!(deep.status.signal(), Some(4..=6)), "{mode:?}: {:?}", deep.status);
    }
    let kernel = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/budget/kernel.sal");
    let ir = sym_sal_ok(d, &["emit", "llvm", "--size", "--entry", "kernel", kernel.to_str().expect("utf-8 path")]);
    assert!(ir.contains("define") && !ir.contains("stack_floor") && !ir.contains("frameaddress"), "{ir}");
}

/// `entry` over a chain of loop helpers that each call the next one four times.
fn sym_helper_chain(depth: usize) -> String {
    let mut src = String::from("function h0(x: Int) returns Int\n  let mut acc = 0\n  for i in 0..x\n    acc = acc + (i % 7) * 3\n  end\n  return acc % 1000\nend\n");
    for k in 1..=depth {
        let p = k - 1;
        src.push_str(&format!(
            "function h{k}(x: Int) returns Int\n  let mut acc = 0\n  for i in 0..x\n    \
             acc = (acc + h{p}(i % 5) + h{p}((i + 1) % 5) + h{p}((i + 2) % 5) + h{p}((i + 3) % 5)) % 100000\n  end\n  return acc\nend\n"
        ));
    }
    src.push_str(&format!("function entry(x: Int) returns Int\n  return h{depth}(x)\nend\n"));
    src
}

/// P2-16: Cranelift fills `[7; 4000]` with one loop (it emitted 4000 stores, about 44 KB of
/// code), and LLVM `-O3` caps cumulative `alwaysinline` so a chain of loop helpers no longer
/// multiplies into `4^depth` copies (a depth-6 chain used to time out clang).
#[test]
fn p2_16_repeat_literals_and_o3_inlining_stay_compact() {
    let dir = sym_scratch("size");
    let d = &dir.0;
    fs::write(d.join("rep.sal"), "function rep(k: Int) returns Int effects none\ndo\n  let a = [7; 4000]\n  return a[k] + a[0]\nend\n").expect("write");
    sym_sal_ok(d, &["build", "--target", "native", "rep.sal", "-o", "rep.o"]);
    let driver = "#include <stdint.h>\n#include <stdio.h>\nint64_t rep(int64_t);\nint main(void) { printf(\"%lld\\n\", (long long)rep(3999)); return 0; }\n";
    let out = sym_run(d, &sym_link(d, driver, &["rep.o"]), &[]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "14");
    if let Some(bytes) = sym_elf_text_bytes(&d.join("rep.o")) {
        println!("[size] cranelift [7; 4000] .text = {bytes} bytes");
        assert!(bytes < 2048, "`[7; 4000]` must be a loop, not 4000 stores: {bytes} bytes");
    }
    fs::write(d.join("chain.sal"), sym_helper_chain(5)).expect("write");
    let expected = sym_sal_ok(d, &["run", "chain.sal", "entry", "7"]);
    let mut sizes = Vec::new();
    for mode in [&["--release"][..], &["--release", "--size"][..]] {
        sym_sal_ok(d, &[&["build", "--target", "native"][..], mode, &["--entry", "entry", "chain.sal", "-o", "chain.o"]].concat());
        let driver = "#include <stdint.h>\n#include <stdio.h>\nint64_t entry(int64_t);\nint main(void) { printf(\"entry([7]) = %lld\\n\", (long long)entry(7)); return 0; }\n";
        let out = sym_run(d, &sym_link(d, driver, &["chain.o"]), &[]);
        assert!(expected.starts_with(String::from_utf8_lossy(&out.stdout).trim()), "{mode:?}: {out:?} vs {expected}");
        sizes.extend(sym_elf_text_bytes(&d.join("chain.o")));
    }
    if let [o3, oz] = sizes[..] {
        println!("[size] helper chain depth 5: -O3 .text = {o3} bytes, -Oz .text = {oz} bytes");
        assert!(o3 < 24 * 1024 && o3 < 16 * oz, "-O3 bloat: {o3} vs -Oz {oz}");
    }
}

const ENTRY_A_SAL: &str = "\
function helper(v: Int) returns Int effects none
do
  return v + 1
end

function aEntry(n: Int) returns Int effects none
do
  return helper(n) * 10
end
";

// @sace-calls sym_scratch
// @sace-calls sym_sal_ok
// @sace-calls sym_link
// @sace-calls sym_run
/// Neon C P1-2 / V2 App 4 P1-A: Cranelift AOT honours `--entry` like LLVM. Two objects that
/// each define a non-entry `helper` link into one binary (the helpers are `Local`), and an
/// internal `function memset` is renamed `.sal.fn.memset` instead of hijacking libc. Exporting
/// `pthread_mutex_lock` / `getrandom` (what `libsal_rt.a` links against) is a clean error.
#[test]
fn p1_aot_entry_objects_keep_helpers_local_and_reject_runtime_symbols() {
    let dir = sym_scratch("aot_entry");
    let d = &dir.0;
    fs::write(d.join("a.sal"), ENTRY_A_SAL).expect("write");
    fs::write(d.join("b.sal"), ENTRY_A_SAL.replace("aEntry", "bEntry").replace("v + 1", "v + 2")).expect("write");
    let driver = "#include <stdint.h>\n#include <stdio.h>\nint64_t aEntry(int64_t);\nint64_t bEntry(int64_t);\n\
                  int main(void) { printf(\"%lld %lld\\n\", (long long)aEntry(5), (long long)bEntry(5)); return 0; }\n";
    for mode in [&[][..], &["--release"][..]] {
        for (name, entry) in [("a", "aEntry"), ("b", "bEntry")] {
            let (src, obj) = (format!("{name}.sal"), format!("{name}.o"));
            let built = sym_sal_ok(d, &[&["build", "--target", "native"][..], mode, &["--entry", entry, src.as_str(), "-o", obj.as_str()]].concat());
            assert!(!built.contains("helper"), "{mode:?}: `helper` is not an export:\n{built}");
        }
        let out = sym_run(d, &sym_link(d, driver, &["a.o", "b.o"]), &[]);
        assert!(out.status.success(), "{mode:?}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "60 70", "{mode:?}: each object keeps its own `helper`");
    }
    fs::write(d.join("res.sal"), RESERVED_SAL).expect("write");
    sym_sal_ok(d, &["build", "--target", "native", "--entry", "useAll", "res.sal", "-o", "res.o"]);
    let out = sym_run(d, &sym_link(d, RESERVED_C, &["res.o"]), &[]);
    assert!(out.status.success(), "Cranelift AOT hijacked libc: {out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "20 7");
    for name in ["pthread_mutex_lock", "getrandom", "posix_memalign", "sigaction", "clock_gettime"] {
        fs::write(d.join("rt.sal"), format!("function {name}(n: Int) returns Int effects none\ndo\n  return n\nend\n")).expect("write");
        for mode in [&[][..], &["--release"][..]] {
            let out = sym_sal(d, &[&["build", "--target", "native"][..], mode, &["rt.sal", "-o", "rt.o"]].concat());
            assert!(!out.status.success() && sym_text(&out).contains(&format!("reserved C symbol `{name}`")), "{name} {mode:?}: {}", sym_text(&out));
        }
    }
}
