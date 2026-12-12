//! Red-team #5 end-to-end regressions through the real `sal prove --lean` / `sal build` /
//! `sal emit lean` binaries:
//!
//! - P0-A: a user function named like a generated theorem (`work::noFault`, the loop-site goal
//!   `work::sal_loop0_site0`, `fee::ensures_0_holds`) never forges a kernel proof;
//! - P0-B: a theorem whose proof hits Lean's heartbeat limit (never added to the kernel
//!   environment, yet `#print axioms` calls it axiom-free) stays unproved;
//! - nested namespaces (`work::work`, `a::a::g`) never capture the references of a theorem
//!   statement or a definition body (Lean resolves names innermost-namespace first);
//! - P1: a user function `decide` no longer disables the module's Lean proofs;
//! - P2: Lean runs in a fresh private (`0o700`) scratch directory no other user can predict.
//!
//! Every forged obligation is checked end to end: the proved `--release --proofs` binary must
//! keep the check and abort exactly like the checked one.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Output};

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some() || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_rt5_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

/// Runs `sal <args>` with a private cache key in `dir`.
fn sal(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sal")).args(args).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).output().expect("run sal")
}

fn text(out: &Output) -> String {
    format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// `true` when the `sal prove` report lists obligation `id` as proved by the Lean kernel.
fn kernel_proved(report: &str, id: &str) -> bool {
    report.lines().any(|l| l.starts_with("PROVED") && l.contains(" kernel ") && l.split_whitespace().nth(2) == Some(id))
}

/// `true` when the `sal prove` report lists obligation `id` as proved at any trust level.
fn proved_at_all(report: &str, id: &str) -> bool {
    report.lines().any(|l| l.starts_with("PROVED") && l.split_whitespace().any(|w| w == id))
}

/// Links `obj` with a C driver printing `probe(arg)` and runs it (`None`: no C compiler).
fn run_probe(dir: &Path, obj: &Path, arg: i64) -> Option<ExitStatus> {
    let c = dir.join("driver.c");
    let exe = dir.join(format!("{}_driver", obj.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()));
    let src = "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\nextern int64_t probe(int64_t);\nint main(int argc, char **argv) { (void)argc; printf(\"%lld\\n\", (long long)probe(atoll(argv[1]))); return 0; }\n";
    std::fs::write(&c, src).expect("write driver");
    Command::new("cc").arg(&c).arg(obj).arg("-o").arg(&exe).output().ok().filter(|o| o.status.success())?;
    Command::new(&exe).arg(arg.to_string()).output().ok().map(|o| o.status)
}

/// `sal prove --lean --emit-facts` on `src` (extra prove flags `extra`), then a
/// `--release --proofs` build exporting `probe`: the prove report and the build log (`None`
/// for the build when there is no clang).
fn prove_and_build(dir: &Path, name: &str, src: &str, extra: &[&str]) -> (String, Option<(String, PathBuf)>) {
    let file = dir.join(format!("{name}.sal"));
    std::fs::write(&file, src).expect("write sal");
    let (facts, obj) = (dir.join(format!("{name}.facts")), dir.join(format!("{name}.o")));
    let (file_s, facts_s, obj_s) = (file.to_str().expect("utf8"), facts.to_str().expect("utf8"), obj.to_str().expect("utf8"));
    let mut args = vec!["prove", "--lean", "--no-cache", "--emit-facts", facts_s, "--entry", "probe"];
    args.extend_from_slice(extra);
    args.push(file_s);
    let proved = sal(dir, &args);
    let report = text(&proved);
    assert!(facts.is_file(), "{name}: no facts written:\n{report}");
    let built = sal(dir, &["build", "--release", "--proofs", facts_s, "--entry", "probe", file_s, "-o", obj_s]);
    let log = text(&built);
    if !built.status.success() && log.contains("clang") {
        eprintln!("{name}: skipping the build (no clang)");
        return (report, None);
    }
    assert!(built.status.success(), "{name}: build failed:\n{log}");
    (report, Some((log, obj)))
}

/// Asserts `probe(arg)` of the proved build aborts (the checked program traps on it).
fn assert_traps(dir: &Path, name: &str, build: Option<&(String, PathBuf)>, args: &[i64]) {
    let Some((_, obj)) = build else { return };
    for &arg in args {
        if let Some(status) = run_probe(dir, obj, arg) {
            assert!(!status.success(), "{name}: the proved build must keep the check and abort on probe({arg}), got {status:?}");
        }
    }
}

const P0A_NOFAULT: &str = "namespace work\n  function noFault(i: Int) returns Int\n    return 0\n  end\nend\n\nfunction work(n: Int) returns Int\n  let mut acc = n\n  for i in 0..3\n    acc = acc * acc\n  end\n  return acc\nend\n\nfunction probe(n: Int) returns Int\n  return work(n) + work::noFault(0)\nend\n";
const P0A_LOOP_SITE: &str = "namespace work\n  function sal_loop0_site0(i: Int) returns Int\n    return i / 2\n  end\nend\n\nfunction work(n: Int) returns Int\n  let mut acc = 0\n  for i in 0..n\n    acc = acc + 4611686018427387904\n  end\n  return acc\nend\n\nfunction probe(n: Int) returns Int\n  return work(n) + work::sal_loop0_site0(0)\nend\n";
const P0A_ENSURES: &str = "namespace fee\n  function ensures_0_holds(x: Int) returns Int\n    return 0\n  end\nend\n\nfunction fee(x: Int) returns Int\n  ensures result > 100\n  return x\nend\n\nfunction probe(n: Int) returns Int\n  return fee(n) + fee::ensures_0_holds(0)\nend\n";

#[test]
fn p0a_generated_theorem_names_cannot_be_forged_by_user_functions() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = scratch("p0a");
    for (name, src, forged, arg) in [("nofault", P0A_NOFAULT, "work#s0", 70000), ("loopsite", P0A_LOOP_SITE, "work#s0", 2), ("ensures", P0A_ENSURES, "fee#s0", 5)] {
        let (report, build) = prove_and_build(&dir, name, src, &["--timeout-ms", "1"]);
        assert!(!kernel_proved(&report, forged), "{name}: `{forged}` is false but was kernel-proved:\n{report}");
        if let Some((log, _)) = &build {
            assert!(!log.contains("work: 1 body check") && !log.contains("fee ensures 0"), "{name}: the false obligation was elided:\n{log}");
        }
        assert_traps(&dir, name, build.as_ref(), &[arg]);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const P0B_OOB: &str = "function g(x: Int, y: Int) returns Int\n  requires x >= 1 and x <= 7\n  requires y >= -2 and y != 0\n  return (x as Int8) as Int + (y as Int16) as Int\nend\n\nfunction probe(n: Int) returns Int\n  let mut acc = 0\n  let mut kk = 0\n  for i in 0..5\nacc = acc + ((1) as Int8) as Int\nacc = acc + ((n % 3) as Int8) as Int\n  end\nacc = acc + g((acc * 2), 2)\nacc = acc * 1\nacc = acc + arrayGet([3, 1, 4, 1, 5, 9, 2, 6], (n * 2))\n  return acc\nend\n";
const P0B_REQUIRES: &str = "function g(x: Int, y: Int) returns Int\n  requires x >= -10 and x <= 3\n  requires y > 0\n  return (x as Int8) as Int + (y as Int16) as Int\nend\n\nfunction probe(n: Int) returns Int\n  requires n >= -2 and n <= 5\n  let mut acc = 0\n  let mut kk = 1\n  for i in (-2)..3\nacc = acc + g(n + 1, kk + 1)\n  end\nacc = acc + g(-1, acc + 1)\nacc = acc + 50 / (kk + 1)\nkk = kk + 2\n  return acc\nend\n";

#[test]
fn p0b_heartbeat_timed_out_theorems_stay_unknown() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = scratch("p0b");
    // `--timeout-ms 1`: the SMT replay refuter cannot mask what the Lean check accepts.
    for (name, src, false_sites, args) in [("oob", P0B_OOB, &["probe#s6", "probe#s7", "probe#s11"][..], &[0, 3, -100, 100][..]), ("requires", P0B_REQUIRES, &["probe#s2", "probe#s6"][..], &[3][..])] {
        let (report, build) = prove_and_build(&dir, name, src, &["--timeout-ms", "1"]);
        // These sites are false (the checked program traps on them): no tier may prove them, and
        // their facts must not let the build drop the `arrayGet` bounds check or `g`'s requires.
        for site in false_sites {
            assert!(!proved_at_all(&report, site), "{name}: `{site}` is false (its theorem timed out) but was proved:\n{report}");
        }
        if let Some((log, _)) = &build {
            assert!(log.contains("proved contract checks elided: none"), "{name}: `g`'s requires must stay checked:\n{log}");
        }
        assert_traps(&dir, name, build.as_ref(), args);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const NEST_THEOREM: &str = "namespace work\n  function work(n: Int) returns Int\n    return 0\n  end\nend\n\nfunction work(n: Int) returns Int\n  return n * n * n * n\nend\n\nfunction probe(n: Int) returns Int\n  return work(n) + work::work(0)\nend\n";
const NEST_DEF: &str = "namespace a\n  function g(n: Int) returns Int\n    if n == 5\n      return 9223372036854775807\n    end\n    return 0\n  end\n  namespace a\n    function g(n: Int) returns Int\n      return 0\n    end\n  end\n  function f(n: Int) returns Int\n    return g(n) + 1\n  end\nend\n\nfunction probe(n: Int) returns Int\n  return a::f(n) + a::a::g(0)\nend\n";

#[test]
fn nested_namespaces_never_capture_theorem_or_definition_references() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = scratch("nest");
    for (name, src, forged, arg) in [("theorem", NEST_THEOREM, "work#s0", 3_037_000_500), ("def", NEST_DEF, "a::f#s0", 5)] {
        let (report, build) = prove_and_build(&dir, name, src, &["--timeout-ms", "1"]);
        assert!(!kernel_proved(&report, forged), "{name}: `{forged}` is false but was kernel-proved:\n{report}");
        assert!(!report.contains("SOUNDNESS ERROR"), "{name}: the Lean check itself must not accept the false theorem:\n{report}");
        assert_traps(&dir, name, build.as_ref(), &[arg]);
    }
    // `sal emit lean --prove` runs the same check: the nested-`def` module has a false theorem.
    let file = dir.join("def.sal");
    let out = sal(&dir, &["emit", "lean", "--prove", file.to_str().expect("utf8")]);
    assert!(!out.status.success() && !String::from_utf8_lossy(&out.stdout).contains("proved "), "a false theorem was reported proved:\n{}", text(&out));
    let _ = std::fs::remove_dir_all(&dir);
}

const P1_DECIDE: &str = "function decide(x: Int) returns Int\n  return x\nend\n\nfunction g(x: Int) returns Int\n  requires x > 0 and x < 100\n  return 1000 / x\nend\n\nfunction probe(a: Int) returns Int\n  if a > 0 and a < 50\n    return g(a) + decide(a)\n  end\n  return 0\nend\n";

#[test]
fn p1_a_user_function_named_decide_keeps_every_kernel_proof() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = scratch("p1");
    let file = dir.join("p1.sal");
    std::fs::write(&file, P1_DECIDE).expect("write sal");
    let out = sal(&dir, &["prove", "--lean", "--no-cache", file.to_str().expect("utf8")]);
    let report = text(&out);
    for id in ["g#s0", "g#s1", "probe#s0"] {
        assert!(kernel_proved(&report, id), "`{id}` must be kernel-proved despite `function decide`:\n{report}");
    }
    let lean = sal(&dir, &["emit", "lean", file.to_str().expect("utf8")]);
    let lean_text = String::from_utf8_lossy(&lean.stdout);
    // The module part (after the prelude, which elaborates before any user declaration exists).
    let module = lean_text.split_once("namespace P1\n").map_or("", |(_, m)| m);
    assert!(module.contains("_root_.Decidable.decide (") && !module.contains(" decide ("), "every `decide` must be qualified:\n{module}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lean_extraction_rejects_name_collisions_and_core_name_shadowing() {
    let dir = scratch("names");
    let clash = "function f(x: Int) returns Int\n  requires x > 0\n  return x\nend\n\nnamespace f\n  function requires_0(x: Int) returns Bool\n    return true\n  end\nend\n";
    let core = "function Int64(x: Int) returns Int\n  return x\nend\n";
    for (name, src, why) in [("clash", clash, "two declarations named `f.requires_0`"), ("core", core, "would shadow a Lean core name")] {
        let file = dir.join(format!("{name}.sal"));
        std::fs::write(&file, src).expect("write sal");
        let out = sal(&dir, &["emit", "lean", file.to_str().expect("utf8")]);
        assert!(!out.status.success() && text(&out).contains(why), "{name}: expected `{why}`:\n{}", text(&out));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A fake `lean` that records the directory of the file it is given (`ls -ld`) and fails.
#[cfg(unix)]
fn fake_lean(dir: &Path) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let script = dir.join("fake_lean.sh");
    let log = dir.join("fake_lean.log");
    let body = format!("#!/bin/sh\nfor a in \"$@\"; do last=\"$a\"; done\nd=$(dirname \"$last\")\nls -ld \"$d\" >> '{}'\nsleep 1\nexit 1\n", log.display());
    std::fs::write(&script, body).expect("write fake lean");
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    script
}

#[cfg(unix)]
#[test]
fn p2_lean_scratch_dir_is_private_unpredictable_and_never_follows_a_planted_symlink() {
    let dir = scratch("p2");
    let tmp = dir.join("tmp");
    let victim = dir.join("victim");
    std::fs::create_dir_all(&tmp).expect("tmp");
    std::fs::create_dir_all(&victim).expect("victim");
    let file = dir.join("p2.sal");
    std::fs::write(&file, P1_DECIDE).expect("write sal");
    let child = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["prove", "--lean", "--no-cache", "--solver", "rust", file.to_str().expect("utf8")])
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .env("SAL_LEAN", fake_lean(&dir))
        .env("TMPDIR", &tmp)
        .spawn()
        .expect("spawn sal");
    // The predictable name of the old scheme, planted as a symlink to a directory we own (sal
    // is still parsing and proving when it lands).
    let pid = child.id();
    let _ = std::os::unix::fs::symlink(&victim, tmp.join(format!("sal-prove-lean-{pid}")));
    let out = child.wait_with_output().expect("wait sal");
    assert_eq!(std::fs::read_dir(&victim).expect("victim").count(), 0, "lean input landed in a planted symlink target:\n{}", text(&out));
    let log = std::fs::read_to_string(dir.join("fake_lean.log")).unwrap_or_default();
    assert!(!log.is_empty(), "the fake lean never ran:\n{}", text(&out));
    for line in log.lines() {
        assert!(line.starts_with("drwx------"), "the scratch dir must be mode 0700: {line}");
        assert!(!line.trim_end().ends_with(&format!("/sal-prove-lean-{pid}")), "predictable scratch dir: {line}");
    }
    let left: Vec<_> = std::fs::read_dir(&tmp).expect("tmp").filter_map(Result::ok).filter(|e| e.file_type().is_ok_and(|t| t.is_dir())).collect();
    assert!(left.is_empty(), "scratch dirs must be removed: {left:?}");
    let _ = std::fs::remove_dir_all(&dir);
}
