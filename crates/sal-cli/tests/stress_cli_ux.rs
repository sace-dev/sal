//! Stress P2-14 / P2-18 CLI regressions: multi-file `replay:` hints, `requires`-guided law
//! generation (a false law behind a narrow precondition never passes), relocated `sal build`
//! runtime staging without a stray `.o`, unsigned `sal run` values, UTF-8 BOM sources,
//! file-local `(bound at line N)` in multi-file diagnostics, and runaway law cases (V2 App 1)
//! that are discarded one by one instead of skipping the whole law.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static UX_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct UxTempDir(PathBuf);

impl Drop for UxTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn ux_temp_dir(tag: &str) -> UxTempDir {
    let n = UX_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_stress_cli_ux_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    UxTempDir(dir)
}

fn ux_write(dir: &Path, name: &str, src: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, src).expect("write source");
    path
}

/// Runs `sal` (`bin`) and returns the output with stdout + stderr joined.
fn ux_run(bin: &Path, args: &[&str], cwd: Option<&Path>) -> (Output, String) {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let out = cmd.output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

fn ux_sal(args: &[&str]) -> (Output, String) {
    ux_run(Path::new(env!("CARGO_BIN_EXE_sal")), args, None)
}

fn ux_str(path: &Path) -> &str {
    path.to_str().expect("UTF-8 temp path")
}

#[test]
fn multi_file_replay_names_every_input_and_reproduces_the_failure() {
    let tmp = ux_temp_dir("replay");
    let a = ux_write(&tmp.0, "a.sal", "function helperOne() returns Int\n  return 1\nend\n");
    let b = ux_write(&tmp.0, "b.sal", "law brokenMulti(a: UInt16)\n  ensures a < 100\nend\n");
    let (out, text) = ux_sal(&["test", "--no-prop-cache", ux_str(&a), ux_str(&b)]);
    assert!(!out.status.success(), "{text}");
    let replay = text.lines().find_map(|l| l.strip_prefix("    replay: ")).unwrap_or_default();
    assert!(replay.contains(ux_str(&a)) && replay.contains(ux_str(&b)), "replay must name every input: {text}");
    let args: Vec<&str> = replay.split_whitespace().collect();
    assert_eq!(args.first(), Some(&"sal"), "{replay}");
    let (again, replayed) = ux_sal(&args[1..]);
    assert!(!again.status.success(), "the copied replay must fail again:\n{replayed}");
    assert!(replayed.contains("FAIL law   brokenMulti ") && !replayed.contains("no tests found"), "{replayed}");
}

const NARROW_LAWS: &str = "\
law narrowFalse(x: Int64)\n  requires x >= 200 and x <= 300\n  ensures x <= 290\nend\n\n\
law narrowTrue(x: Int64)\n  requires 200 <= x and x < 301 and x != 250\n  ensures x >= 200 and x <= 300 and x != 250\nend\n\n\
law sparseNoBounds(x: Int64)\n  requires x % 200 == 7\n  ensures true\nend\n";

#[test]
fn requires_bounds_guide_generation_and_mostly_discarded_laws_never_pass() {
    let tmp = ux_temp_dir("narrow");
    let file = ux_write(&tmp.0, "narrow.sal", NARROW_LAWS);
    for seed in ["1", "2", "0x5eed"] {
        let (out, text) = ux_sal(&["test", "--no-prop-cache", "--prop-seed", seed, ux_str(&file)]);
        assert!(!out.status.success(), "seed {seed}:\n{text}");
        assert!(!text.contains("PASS law   narrowFalse"), "a false law behind `requires` must not pass (seed {seed}):\n{text}");
        let x = text
            .lines()
            .skip_while(|l| !l.starts_with("FAIL law   narrowFalse "))
            .find_map(|l| l.strip_prefix("    x = "))
            .and_then(|v| v.parse::<i64>().ok());
        assert!(x.is_some_and(|x| (291..=300).contains(&x)), "seed {seed}: in-range counterexample expected:\n{text}");
        assert!(text.contains("PASS law   narrowTrue (1000 cases, "), "seed {seed}:\n{text}");
        assert!(text.contains("requires-guided cases"), "seed {seed}:\n{text}");
        assert!(text.contains("FAIL law   sparseNoBounds: too many discarded inputs ("), "seed {seed}:\n{text}");
        assert_eq!(text.lines().rfind(|l| l.contains(" passed, ") && l.contains(" failed")), Some("1 passed, 2 failed"));
    }
}

const ALLOC_SAL: &str =
    "function listDemo() returns Int\n  effects [alloc]\ndo\n  let xs = listNew()\n  let ys = listPush(xs, 10)\n  return listLength(xs)\nend\n";

/// `sal build` from a copy of the binary with no target dir: the rlib build is forced to fail
/// (`RUSTC` points nowhere), so staging must use a prebuilt archive or remove the `.o`.
fn ux_relocated_build(bin: &Path, work: &Path) -> (Output, String) {
    let out = Command::new(bin)
        .args(["build", "--target", "native", "alloc.sal", "-o", "alloc.o"])
        .current_dir(work)
        .env_remove("CARGO_TARGET_DIR")
        .env("RUSTC", work.join("no-such-rustc"))
        .output()
        .expect("run relocated sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

#[test]
fn relocated_sal_stages_a_prebuilt_runtime_or_leaves_no_stray_object() {
    let tmp = ux_temp_dir("relocated");
    let (bin_dir, lib_dir, work) = (tmp.0.join("bin"), tmp.0.join("lib"), tmp.0.join("work"));
    for d in [&bin_dir, &lib_dir, &work] {
        fs::create_dir_all(d).expect("mkdir");
    }
    let bin = bin_dir.join("sal");
    fs::copy(env!("CARGO_BIN_EXE_sal"), &bin).expect("copy sal");
    ux_write(&work, "alloc.sal", ALLOC_SAL);

    let (out, text) = ux_relocated_build(&bin, &work);
    assert!(!out.status.success(), "no runtime source anywhere must fail:\n{text}");
    assert!(text.contains("native runtime staticlib error") && text.contains("hint:"), "{text}");
    assert!(!work.join("alloc.o").exists(), "a failed runtime staging must not leave a stray .o:\n{text}");
    assert!(!work.join("libsal_rt.a").exists(), "{text}");

    let archive = b"!<arch>\nprebuilt-next-to-exe\n";
    fs::write(bin_dir.join("libsal_rt.a"), archive).expect("write prebuilt");
    let (out, text) = ux_relocated_build(&bin, &work);
    assert!(out.status.success(), "prebuilt next to the executable:\n{text}");
    assert!(work.join("alloc.o").is_file() && text.contains("runtime archive:"), "{text}");
    assert_eq!(fs::read(work.join("libsal_rt.a")).ok().as_deref(), Some(&archive[..]));

    fs::remove_file(bin_dir.join("libsal_rt.a")).expect("rm prebuilt");
    fs::remove_file(work.join("libsal_rt.a")).expect("rm staged");
    let lib_archive = b"!<arch>\nprebuilt-in-lib\n";
    fs::write(lib_dir.join("libsal_rt.a"), lib_archive).expect("write lib prebuilt");
    let (out, text) = ux_relocated_build(&bin, &work);
    assert!(out.status.success(), "prebuilt in ../lib:\n{text}");
    assert_eq!(fs::read(work.join("libsal_rt.a")).ok().as_deref(), Some(&lib_archive[..]));
}

const UNSIGNED_SAL: &str = "\
function idU(x: UInt64) returns UInt64\n  return x\nend\n\n\
function wrapU(x: UInt64) returns UInt64\n  return x / 2 + 9223372036854775807\nend\n\n\
function narrowU(x: UInt8) returns UInt8\n  return x\nend\n\n\
function idI(x: Int) returns Int\n  return x\nend\n";

/// The result line of `sal run`: the line before the `[target: ...]` timing line.
fn ux_run_result(text: &str) -> &str {
    text.lines().find(|l| l.contains(") = ")).unwrap_or_default()
}

#[test]
fn sal_run_treats_unsigned_parameters_and_results_as_unsigned() {
    let tmp = ux_temp_dir("unsigned");
    let file = ux_write(&tmp.0, "unsigned.sal", UNSIGNED_SAL);
    let f = ux_str(&file);
    let max = u64::MAX.to_string();
    let (out, text) = ux_sal(&["run", f, "idU", &max]);
    assert!(out.status.success(), "{text}");
    assert_eq!(ux_run_result(&text), format!("idU([{max}]) = {max}"), "{text}");
    let (out, text) = ux_sal(&["run", f, "wrapU", &max]);
    assert!(out.status.success(), "{text}");
    assert_eq!(ux_run_result(&text), format!("wrapU([{max}]) = {}", u64::MAX / 2 + 9_223_372_036_854_775_807), "{text}");
    // Narrow widths are range-checked before the JIT call (which takes only `i64`-ABI functions).
    for (func, bad) in [("narrowU", "256"), ("idU", "-1"), ("idU", "18446744073709551616")] {
        let (out, text) = ux_sal(&["run", f, func, bad]);
        assert!(!out.status.success() && text.contains(&format!("argument `{bad}` is not a valid U")), "{func} {bad}:\n{text}");
    }
    let (out, text) = ux_sal(&["run", f, "idI", "-5"]);
    assert!(out.status.success() && ux_run_result(&text) == "idI([-5]) = -5", "{text}");
}

#[test]
fn utf8_bom_sources_check_and_run() {
    let tmp = ux_temp_dir("bom");
    let file = ux_write(&tmp.0, "bom.sal", "\u{FEFF}function answer() returns Int\n  return 41 + 1\nend\n");
    let (out, text) = ux_sal(&["check", ux_str(&file)]);
    assert!(out.status.success(), "a UTF-8 BOM must not be a lexer error:\n{text}");
    let (out, text) = ux_sal(&["run", ux_str(&file), "answer"]);
    assert!(out.status.success() && ux_run_result(&text) == "answer([]) = 42", "{text}");
    let second = ux_write(&tmp.0, "second.sal", "\u{FEFF}function twice() returns Int\n  return answer() * 2\nend\n");
    let (out, text) = ux_sal(&["check", ux_str(&file), ux_str(&second)]);
    assert!(out.status.success(), "a BOM in a later projection file:\n{text}");
}

#[test]
fn multi_file_bound_at_line_is_file_local() {
    let tmp = ux_temp_dir("bound");
    let a = ux_write(&tmp.0, "a.sal", "must record Lease\n  id: Int\nend\n\nfunction padOne() returns Int\n  return 1\nend\n");
    let b = ux_write(&tmp.0, "b.sal", "function padTwo() returns Int\n  return 2\nend\n\nfunction leak(take l: Lease) returns Int\n  return 0\nend\n");
    let (out, text) = ux_sal(&["check", ux_str(&a), ux_str(&b)]);
    assert!(!out.status.success(), "{text}");
    let diag = text.lines().find(|l| l.contains("(bound at")).unwrap_or_default();
    assert!(diag.starts_with(&format!("{}:", ux_str(&b))), "the leak is reported in b.sal:\n{text}");
    assert!(diag.contains("(bound at line 5)"), "binding line must be local to b.sal (merged line is 12):\n{text}");
}

/// V2 App 1 (P1): `slowAtZero(0)` runs away (two billion iterations); every other input returns 1.
const RUNAWAY_AT_ZERO: &str = "\
function slowAtZero(x: UInt32) returns Int\n  if x == 0\n    var c = 0\n    for k in 0..2000000000\n      c = c ^ 1\n    end\n    return c\n  end\n  return 1\nend\n\n\
law randomDomain(x: UInt32)\n  ensures slowAtZero(x) == 0\nend\n";

/// Every input of `spin` runs away, so `spinIsFinite` cannot be tested at all.
const RUNAWAY_EVERYWHERE: &str = "\
function spin(x: UInt8) returns Int\n  var c = 0\n  for k in 0..2000000000\n    c = c ^ 1\n  end\n  return c + (x as Int)\nend\n\n\
law spinIsFinite(x: UInt8)\n  ensures spin(x) >= 0\nend\n";

/// One runaway case used to SKIP the whole law with exit 0, so a law false for every other input
/// passed `sal test`. A runaway case is now one discard: the next inputs refute the law, and a
/// law with too few completed cases fails the run instead of being skipped.
#[test]
fn one_runaway_input_never_skips_a_false_law() {
    let tmp = ux_temp_dir("runaway");
    let start = std::time::Instant::now();
    let file = ux_write(&tmp.0, "slow.sal", RUNAWAY_AT_ZERO);
    let (out, text) = ux_sal(&["test", "--no-prop-cache", ux_str(&file)]);
    assert!(!out.status.success(), "a refuted law must fail the run:\n{text}");
    assert!(text.contains("FAIL law   randomDomain") && !text.contains("SKIP law   randomDomain"), "{text}");
    let x = text.lines().skip_while(|l| !l.starts_with("FAIL law   randomDomain")).find_map(|l| l.strip_prefix("    x = "));
    assert!(x.is_some_and(|x| x != "0"), "the counterexample is an input that terminates:\n{text}");
    let file = ux_write(&tmp.0, "spin.sal", RUNAWAY_EVERYWHERE);
    let (out, text) = ux_sal(&["test", "--no-prop-cache", ux_str(&file)]);
    assert!(!out.status.success(), "an untestable law must never exit 0:\n{text}");
    assert!(text.contains("SKIP law   spinIsFinite: case iteration budget exceeded on 64 of 64 cases run, 0 passed"), "{text}");
    assert!(text.contains("counted as a failure") && text.contains("0 passed, 1 failed"), "{text}");
    assert!(start.elapsed().as_secs() < 30, "runaway cases must stay bounded: {:?}", start.elapsed());
}
