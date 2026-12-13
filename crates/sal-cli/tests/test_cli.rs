//! Integration tests for `sal test [--filter <substr>] <file.sal>`: per-test `PASS test` / `FAIL test`
//! lines, failure isolation, filtering, check errors and modules without tests.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PASSING: &str = "\
function sumTo(n: Int) returns Int\n  var total = 0\n  for i in 0..n\n    total = total + i\n  end\n  return total\nend\n\
namespace geo\n  function square(n: Int) returns Int\n    return n * n\n  end\n  test \"square\"\n    assertEq(square(4), 16)\n  end\nend\n\
test \"for loop sum\"\n  assertEq(sumTo(5), 10)\n  var odd = 0\n  for i in 0..10\n    if i % 2 == 0\n      continue\n    end\n    odd = odd + i\n  end\n  assertEq(odd, 25)\nend\n\
test \"bitwise ops\"\n  let a = 0b1100\n  let b = 0b1010\n  assertEq(a & b, 8)\n  assertEq(a | b, 14)\n  assertEq(a ^ b, 6)\n  let x: UInt8 = 0x80\n  assertEq((x >> 7) as Int, 1)\n  assert((1 << 4) == 16)\nend\n\
test \"array sum\"\n  var xs = [10, 20, 30]\n  arraySet(edit xs, 1, 25)\n  var total = 0\n  for i in 0..arrayLength(xs)\n    total = total + arrayGet(xs, i)\n  end\n  assertEq(total, 65)\nend\n\
test \"namespaced call\"\n  assertEq(geo::square(3), 9)\n  assert(true)\nend\n";

const MIXED: &str = "\
function add(a: Int, b: Int) returns Int\n  return a + b\nend\n\
test \"adds\"\n  assertEq(add(2, 3), 5)\nend\n\
test \"assert fails\"\n  assert(add(1, 1) == 3)\nend\n\
test \"assertEq fails\"\n  assertEq(add(2, 2), 5)\nend\n\
test \"still runs\"\n  assert(add(1, 2) == 3)\nend\n";

const TYPE_ERROR: &str = "\
function broken() returns Int\n  return true\nend\n\
test \"never runs\"\n  assertEq(broken(), 1)\nend\n";

const NO_TESTS: &str = "function entry() returns Int\n  return 1\nend\n";

struct TestTempDir(PathBuf);

impl Drop for TestTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_sal(tag: &str, src: &str) -> (TestTempDir, PathBuf) {
    let n = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_cli_test_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    let file = dir.join(format!("{tag}.sal"));
    fs::write(&file, src).expect("write .sal source");
    (TestTempDir(dir), file)
}

fn run_sal_test(flags: &[&str], file: &Path) -> (Output, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .arg("test")
        .args(flags)
        .arg(file)
        .output()
        .expect("run sal test");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    (out, stdout, stderr)
}

fn status_lines(stdout: &str) -> Vec<&str> {
    stdout
        .lines()
        .filter(|line| line.starts_with("PASS ") || line.starts_with("FAIL "))
        .collect()
}

#[test]
fn sal_test_passes_every_test_item() {
    let (_dir, file) = write_sal("passing", PASSING);
    let (out, stdout, stderr) = run_sal_test(&[], &file);
    assert!(out.status.success(), "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(
        status_lines(&stdout),
        [
            "PASS test  geo::square",
            "PASS test  for loop sum",
            "PASS test  bitwise ops",
            "PASS test  array sum",
            "PASS test  namespaced call",
        ],
        "stdout:\n{stdout}"
    );
    assert!(stdout.contains("running 5 test(s)"), "stdout:\n{stdout}");
    assert_eq!(stdout.lines().last(), Some("5 passed, 0 failed"), "stdout:\n{stdout}");
}

#[test]
fn sal_test_isolates_failures_and_exits_nonzero() {
    let (_dir, file) = write_sal("mixed", MIXED);
    let (out, stdout, stderr) = run_sal_test(&[], &file);
    assert!(!out.status.success(), "failing tests must exit non-zero\nstdout:\n{stdout}");
    let lines = status_lines(&stdout);
    assert_eq!(lines.len(), 4, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(lines[0], "PASS test  adds");
    assert!(lines[1].starts_with("FAIL test  assert fails: "), "got `{}`", lines[1]);
    assert!(lines[2].starts_with("FAIL test  assertEq fails: "), "got `{}`", lines[2]);
    assert_eq!(lines[3], "PASS test  still runs", "a failure must not stop later tests");
    for line in &lines[1..3] {
        let reason = line.split_once(": ").map_or("", |(_, r)| r);
        assert!(!reason.trim().is_empty(), "FAIL line must carry a reason: `{line}`");
        assert!(!reason.starts_with("test `"), "reason must not repeat the test name: `{line}`");
    }
    assert_eq!(stdout.lines().last(), Some("2 passed, 2 failed"), "stdout:\n{stdout}");
}

#[test]
fn sal_test_filter_runs_only_matching_tests() {
    let (_dir, file) = write_sal("filter", PASSING);

    let (out, stdout, _) = run_sal_test(&["--filter", "geo"], &file);
    assert!(out.status.success(), "stdout:\n{stdout}");
    assert_eq!(status_lines(&stdout), ["PASS test  geo::square"], "stdout:\n{stdout}");
    assert_eq!(stdout.lines().last(), Some("1 passed, 0 failed, 4 filtered out"));

    let (out, stdout, _) = run_sal_test(&["--filter=a"], &file);
    assert!(out.status.success(), "stdout:\n{stdout}");
    assert_eq!(
        status_lines(&stdout),
        ["PASS test  geo::square", "PASS test  array sum", "PASS test  namespaced call"],
        "stdout:\n{stdout}"
    );
    assert_eq!(stdout.lines().last(), Some("3 passed, 0 failed, 2 filtered out"));

    let (dir_mixed, mixed) = write_sal("filter_mixed", MIXED);
    let (out, stdout, _) = run_sal_test(&["--filter", "adds"], &mixed);
    assert!(out.status.success(), "filtering out failing tests must succeed\nstdout:\n{stdout}");
    assert_eq!(status_lines(&stdout), ["PASS test  adds"]);
    drop(dir_mixed);

    let (out, stdout, _) = run_sal_test(&["--filter", "no-such-test"], &file);
    assert!(out.status.success(), "an empty selection is not a failure\nstdout:\n{stdout}");
    assert!(status_lines(&stdout).is_empty(), "stdout:\n{stdout}");
    assert!(stdout.contains("no tests match filter `no-such-test`"), "stdout:\n{stdout}");
    assert!(stdout.contains("0 passed, 0 failed"), "stdout:\n{stdout}");

    let (out, _, stderr) = run_sal_test(&["--filter"], &file);
    assert!(!out.status.success(), "`--filter` without a value must fail");
    assert!(stderr.contains("--filter"), "stderr:\n{stderr}");
}

#[test]
fn sal_test_type_error_exits_nonzero_with_diagnostics() {
    let (_dir, file) = write_sal("type_error", TYPE_ERROR);
    let (out, stdout, stderr) = run_sal_test(&[], &file);
    assert!(!out.status.success(), "type errors must exit non-zero");
    assert!(status_lines(&stdout).is_empty(), "no test may run on a check failure\nstdout:\n{stdout}");
    let path = file.to_string_lossy();
    assert!(stderr.contains(path.as_ref()), "diagnostic must name the file\nstderr:\n{stderr}");
    assert!(stderr.contains("broken"), "diagnostic must name the symbol\nstderr:\n{stderr}");
}

#[test]
fn sal_test_without_tests_reports_and_succeeds() {
    let (_dir, file) = write_sal("no_tests", NO_TESTS);
    let (out, stdout, stderr) = run_sal_test(&[], &file);
    assert!(out.status.success(), "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert!(stdout.contains("no tests found in"), "stdout:\n{stdout}");
    assert_eq!(stdout.lines().last(), Some("0 passed, 0 failed"), "stdout:\n{stdout}");
}

#[test]
fn sal_test_rejects_bad_arguments() {
    let (_dir, file) = write_sal("bad_args", NO_TESTS);
    let (out, _, stderr) = run_sal_test(&["--bogus"], &file);
    assert!(!out.status.success());
    assert!(stderr.contains("unknown `sal test` flag `--bogus`"), "stderr:\n{stderr}");
    let missing = file.with_file_name("missing.sal");
    let (out, _, stderr) = run_sal_test(&[], &missing);
    assert!(!out.status.success());
    assert!(stderr.contains("error reading"), "stderr:\n{stderr}");
}

#[test]
fn closed_stdout_is_a_clean_exit() {
    use std::process::Stdio;
    for (tag, src) in [("pipe_pass", PASSING), ("pipe_fail", MIXED)] {
        let (_dir, file) = write_sal(tag, src);
        let mut child = Command::new(env!("CARGO_BIN_EXE_sal"))
            .arg("test").arg(file).stdout(Stdio::piped()).stderr(Stdio::piped())
            .spawn().expect("run sal test");
        drop(child.stdout.take());
        let result = child.wait_with_output().expect("wait for sal test");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(141), "{tag}: {stderr}");
        assert!(!stderr.contains("panicked") && !stderr.contains("Broken pipe"), "{tag}: {stderr}");
    }
}
