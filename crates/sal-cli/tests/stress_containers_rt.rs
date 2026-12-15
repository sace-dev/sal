//! Stress Wave 2A regressions on the JIT (`sal run`), Cranelift AOT and LLVM -O3 (`sal build
//! --target native [--release]` linked with a C driver): retained bare nested containers
//! (P0-13), multi-word `asSlice` views (P0-15), thread-tagged handles (P0-17b), transient
//! borrowed reads that leak nothing (P1-07), bounded container slots (P1-21), tombstoned map
//! removal (P1-26), fail-closed stale handles (P1-27) and pool capacity / foreign-id traps
//! (P1-28). Native runs also pin `sal_rt_live_allocations()` and the sticky error flag.
//!
//! Final Audit Slice 2 ([`final_audit`]): `R5` aliases of borrowed `Packet` / `Tag` reads keep
//! the caller's `String` (Neon B P0-1), `match listGet(..)` bindings that escape own an alias
//! (P0-2), hoisted calls keep evaluation order (P0-3), `sliceGet` of a nested list owns an alias
//! (P0-4), a stale `listSet` traps at any index (P2-1), a null `sal_rt_list_set_words` is a
//! no-op (P2-2) and popped nested containers are released (P2-3).

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

#[path = "stress_containers_rt/sources.rs"]
mod sources;

#[path = "stress_containers_rt/final_audit.rs"]
mod final_audit;

/// A 4097-word element is over `MAX_SLOT_WORDS`: rejected before any code runs.
const SRC_TOO_BIG: &str = "function tooBig() returns Int effects [alloc]\n  let xs: List<Array<Int, 4097>> = listNew()\n  \
    listPush(xs, [7; 4097])\n  let b = listGet(xs, 0)\n  listDrop(xs)\n  return b[0]\nend\n";

/// `(function, argument, result or None for a trap, live allocations after a native call)`.
/// Pools a case never drops are released at scope exit (Stress Wave 2C P1-13), so none stay live.
type Case = (&'static str, i64, Option<i64>, i64);

const CASES: &[Case] = &[
    ("bareListAlias", 0, Some(11), 0),
    ("mapValueAlias", 0, Some(1), 0),
    ("queueAlias", 0, Some(1), 0),
    ("danglingAfterDrop", 0, Some(42), 0),
    ("bareRefCount", 0, Some(2), 0),
    ("fieldRead", 50, Some(2), 0),
    ("matchRead", 0, Some(2), 0),
    ("listSelfSet", 50, Some(2), 0),
    ("mapSelfSet", 50, Some(2), 0),
    ("crossPush", 0, Some(3), 0),
    ("slicePt", 3, Some(2036), 0),
    ("sliceOpt", 4, Some(107), 0),
    ("sliceI128", 5, Some(15), 0),
    ("sliceOob", 1, None, 0),
    ("bigSlot", 41, Some(42), 0),
    ("mapChurnFront", 40_000, Some(799_980_000), 0),
    ("mapChurnFrontInt", 40_000, Some(799_980_000), 0),
    ("keyAtAfterRemove", 30, Some(20_010_290), 0),
    ("keyAtAfterRemove", 100, Some(20_080_990), 0),
    ("wordsKeyAt", 100, Some(20_080_990), 0),
    ("useAfterDrop", 0, None, 0),
    ("doubleDrop", 0, None, 0),
    ("wordsMapAfterDrop", 0, None, 0),
    ("queuePushAfterDrop", 0, None, 0),
    ("capIntPool", -1, None, 0),
    ("capWidePool", -1, None, 0),
    ("capIntPool", 3, Some(35), 0),
    ("capWidePool", 3, Some(35), 0),
    ("crossPoolInt", 0, None, 0),
    ("crossPoolWide", 0, None, 0),
    ("crossPoolFree", 0, Some(22_122), 0),
    ("packetMsg", 0, Some(555), 0),
    // The aliased `xs` child stays pinned with the borrowed `String` it sits next to (a safe
    // leak, as for a record mixing both): one buffer outlives the call.
    ("tagOnly", 3, Some(41_414), 1),
    ("scrutRet", 7, Some(17), 0),
    ("scrutMut", 5, Some(1), 0),
    ("hoistRead", 10, Some(11), 0),
    ("hoistLen", 0, Some(1), 0),
    ("hoistTrap", 42, Some(43), 0),
    ("sliceAlias", 1, Some(12), 0),
    ("setDropped", -1, None, 0),
    ("popNested", 3, Some(6), 0),
    ("popStr", 0, Some(33), 0),
];

/// Thread A builds a list; the main thread then builds its own (same per-thread counter) and
/// reads A's handle, which must trap rather than alias the main thread's list.
const THREAD_C: &str = "static int64_t foreign;\nstatic void *make(void *u) { (void)u; foreign = mkList(3); return 0; }\n\
    static int64_t cross_thread(void) { pthread_t t; pthread_create(&t, 0, make, 0); pthread_join(t, 0);\n  \
    int64_t mine = mkList(1); return total(foreign) + mine; }\n";

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!("sal_stress_rt_{tag}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sal() -> Command {
    Command::new(env!("CARGO_BIN_EXE_sal"))
}

fn write_src(dir: &Path) -> PathBuf {
    let path = dir.join("stress.sal");
    let src = [
        sources::TYPES, sources::NESTED, sources::READS, sources::SLICES, sources::MAPS, sources::TRAPS, sources::POOLS,
        final_audit::ALIAS_SEED, final_audit::SCRUTINEE, final_audit::HOIST_ORDER, final_audit::SLICE_POP,
    ]
    .concat();
    fs::write(&path, src).expect("write source");
    path
}

/// `Ok(result)` of `name(arg)` on the JIT, or `Err(stderr)` when it fails.
fn jit(src: &Path, name: &str, arg: i64) -> Result<i64, String> {
    let out = sal().arg("run").arg(src).arg(name).arg(arg.to_string()).output().expect("sal run");
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let value = text.lines().find_map(|l| l.split_once(") = ").map(|(_, v)| v.trim().to_string()));
    value.and_then(|v| v.parse().ok()).ok_or_else(|| format!("no result in {text}"))
}

#[test]
fn jit_matches_every_case() {
    let dir = TempDir::new("jit");
    let src = write_src(&dir.0);
    for &(name, arg, want, _) in CASES {
        match (jit(&src, name, arg), want) {
            (Ok(got), Some(w)) => assert_eq!(got, w, "JIT {name}({arg})"),
            (Err(e), None) => assert!(e.contains("trap"), "JIT {name}({arg}) must trap cleanly: {e}"),
            (got, want) => panic!("JIT {name}({arg}): got {got:?}, want {want:?}"),
        }
    }
}

/// C driver: `argv[1]` picks a case (`-1` cross-thread, `-2` null drops, `-3` a null
/// `sal_rt_list_set_words`), `argv[2]` is its argument; prints `result live_allocations error_flag`.
fn harness() -> String {
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <pthread.h>\n\
         extern int64_t sal_rt_live_allocations(void);\nextern int64_t sal_rt_has_arith_error(void);\n\
         extern int64_t sal_rt_list_drop(int64_t);\nextern int64_t sal_rt_map_drop(int64_t);\n\
         extern int64_t sal_rt_words_drop(int64_t);\nextern int64_t mkList(int64_t);\nextern int64_t total(int64_t);\n\
         extern int64_t sal_rt_list_set_words(int64_t, int64_t, const int64_t *, const uint8_t *);\n\
         static const int64_t word7[1] = {7};\nstatic const uint8_t kind0[1] = {0};\n",
    );
    let mut arms = String::new();
    let mut declared: Vec<&str> = Vec::new();
    for (idx, (name, ..)) in CASES.iter().enumerate() {
        if !declared.contains(name) {
            declared.push(name);
            let _ = writeln!(c, "extern int64_t {name}(int64_t);");
        }
        let _ = writeln!(arms, "    case {idx}: r = {name}(n); break;");
    }
    let _ = write!(
        c,
        "{THREAD_C}int main(int argc, char **argv) {{\n  int64_t r = 0, n = argc > 2 ? atoll(argv[2]) : 0;\n  \
         switch (argc > 1 ? atoi(argv[1]) : -9) {{\n{arms}    case -1: r = cross_thread(); break;\n    \
         case -2: r = sal_rt_list_drop(0) + sal_rt_map_drop(0) + sal_rt_words_drop(0); break;\n    \
         case -3: r = sal_rt_list_set_words(0, 0, word7, kind0); break;\n    default: return 99;\n  }}\n  \
         printf(\"%lld %lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations(), (long long)sal_rt_has_arith_error());\n  \
         return 0;\n}}\n"
    );
    c
}

/// Build the stress module (`release`: LLVM -O3) and link it with the driver.
fn build(dir: &Path, release: bool) -> PathBuf {
    let (src, obj) = (write_src(dir), dir.join("stress.o"));
    let mut cmd = sal();
    cmd.current_dir(dir).args(["build", "--target", "native"]);
    if release {
        cmd.arg("--release");
    }
    let out = cmd.arg(&src).arg("-o").arg(&obj).output().expect("sal build");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "sal build: {}{text}", String::from_utf8_lossy(&out.stderr));
    let flags = text.split_once("(link flags: ").and_then(|(_, rest)| rest.split_once(')')).map_or("", |(f, _)| f);
    let (main_c, exe) = (dir.join("main.c"), dir.join("stress"));
    fs::write(&main_c, harness()).expect("write driver");
    let link = Command::new("cc").arg(&main_c).arg(&obj).arg(dir.join("libsal_rt.a")).args(flags.split_whitespace())
        .arg("-lpthread").arg("-o").arg(&exe).output().expect("cc");
    assert!(link.status.success(), "link: {}", String::from_utf8_lossy(&link.stderr));
    exe
}

/// `[result, live, error flag]` of driver case `case`, or `None` when it trapped.
fn native(exe: &Path, case: &str, arg: i64) -> (Option<Vec<i64>>, Duration) {
    let start = Instant::now();
    let out = Command::new(exe).arg(case).arg(arg.to_string()).output().expect("run driver");
    let took = start.elapsed();
    let words = String::from_utf8_lossy(&out.stdout).split_whitespace().filter_map(|w| w.parse().ok()).collect();
    (out.status.success().then_some(words), took)
}

#[test]
fn aot_and_llvm_o3_match_values_traps_and_leaks() {
    if !Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("skipping native execution: no C compiler");
        return;
    }
    for (label, release) in [("aot", false), ("o3", true)] {
        let dir = TempDir::new(label);
        let exe = build(&dir.0, release);
        for (idx, &(name, arg, want, live)) in CASES.iter().enumerate() {
            let (got, took) = native(&exe, &idx.to_string(), arg);
            match want {
                Some(w) => assert_eq!(got, Some(vec![w, live, 0]), "{label} {name}({arg}): [result, live, error flag]"),
                None => assert_eq!(got, None, "{label} {name}({arg}) must trap"),
            }
            if release && name.starts_with("mapChurn") {
                assert!(took < Duration::from_millis(500), "{label} {name}({arg}) took {took:?}: removal must not be quadratic");
            }
        }
        assert_eq!(native(&exe, "-1", 0).0, None, "{label}: another thread's handle traps instead of aliasing");
        assert_eq!(native(&exe, "-2", 0).0, Some(vec![0, 0, 0]), "{label}: dropping handle 0 stays a no-op");
        assert_eq!(native(&exe, "-3", 0).0, Some(vec![0, 0, 0]), "{label}: a null `sal_rt_list_set_words` is a no-op (P2-2)");
    }
}

#[test]
fn oversized_container_slots_fail_before_running() {
    let dir = TempDir::new("big");
    let src = dir.0.join("big.sal");
    fs::write(&src, SRC_TOO_BIG).expect("write source");
    for args in [&["run"][..], &["build", "--target", "native", "--release"][..]] {
        let mut cmd = sal();
        cmd.current_dir(&dir.0).args(args).arg(&src);
        if args[0] == "run" {
            cmd.arg("tooBig");
        } else {
            cmd.arg("-o").arg(dir.0.join("big.o"));
        }
        let out = cmd.output().expect("sal");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("slot limit"), "{args:?}: {err}");
    }
}
