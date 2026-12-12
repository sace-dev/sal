//! The same symbol graph presented as one file, four files, or a directory.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const PARTS: [&str; 4] = [
    "function answer(n: Int) returns Int\n  return identity(n)\nend -- no trailing newline",
    "function identity(n: Int) returns Int\n  ensures result == n\n  return n\nend",
    "function inc(x: UInt8) returns UInt16\n  return (x as UInt16) + 1\nend\ntest \"cross-file call\"\n  assertEq(answer(42), 42)\nend",
    "law unchanged(x: UInt8)\n  ensures identity(x as Int) == (x as Int)\nend\n",
];

const PROJECTIONS: [&[&str]; 4] = [
    &["whole.sal"],
    &["split"],
    &["split/a.sal", "split/b.sal", "split/c.sal", "split/d.sal"],
    &["split/d.sal", "split/c.sal", "split/b.sal", "split/a.sal"],
];

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(tag: &str) -> Fixture {
    let root = std::env::temp_dir().join(format!("sal_projection_{tag}_{}", std::process::id()));
    fs::create_dir(&root).expect("scratch directory");
    let split = root.join("split");
    fs::create_dir(&split).expect("projections");
    for (name, src) in ["a", "b", "c", "d"].into_iter().zip(PARTS) {
        fs::write(split.join(format!("{name}.sal")), src).expect("part");
    }
    fs::write(root.join("whole.sal"), PARTS.join("\n")).expect("whole");
    Fixture(root)
}

fn invoke(root: &Path, args: &[&str], paths: &[&str], success: bool) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(root)
        .env("SAL_CACHE_KEY_FILE", root.join("key"))
        .args(args)
        .args(paths)
        .output()
        .expect("run CLI");
    let stdout = String::from_utf8(out.stdout).expect("stdout");
    let stderr = String::from_utf8(out.stderr).expect("stderr");
    assert_eq!(out.status.success(), success, "{args:?} {paths:?}\n{stdout}\n{stderr}");
    if success { stdout } else { stderr }
}

#[test]
fn projections_have_identical_codegen_and_test_verdicts() {
    let dir = fixture("codegen");
    let root = &dir.0;
    let mut baseline = None;
    for paths in PROJECTIONS {
        assert!(invoke(root, &["check"], paths, true).contains("5 symbol(s)"));
        let tests = invoke(root, &["test"], paths, true);
        assert!(tests.contains("2 passed, 0 failed"), "{tests}");
        let llvm = invoke(root, &["emit", "llvm"], paths, true);
        assert!(llvm.contains("answer"));
        let c = invoke(root, &["emit", "c"], paths, true);
        let verdict = (tests.lines().skip(1).filter(|line| !line.starts_with("laws:")).collect::<Vec<_>>().join("\n"), llvm, c);
        assert_eq!(baseline.get_or_insert_with(|| verdict.clone()), &verdict);
        invoke(root, &["build", "--release"], &[paths, &["-o", "out.o"]].concat(), true);
        assert!(root.join("out.o").metadata().expect("object").len() > 0);
        fs::remove_file(root.join("out.o")).expect("remove object");
    }
    assert!(invoke(root, &["run", "split", "answer", "42"], &[], true).contains("= 42"));
    assert!(invoke(root, &["bench", "split", "answer", "42"], &[], true).contains("-> 42"));
}

#[test]
fn projections_have_identical_proof_verdicts_and_keys() {
    let dir = fixture("proofs");
    let root = &dir.0;
    let mut baseline = None;
    for paths in PROJECTIONS {
        let report = invoke(root, &["prove", "--solver", "rust", "--no-cache", "--json", "--emit-facts", "facts"], paths, true);
        let rows: Vec<_> = report.lines().filter(|l| l.contains("\"obligation\"")).map(str::to_owned).collect();
        assert!(!rows.is_empty(), "{report}");
        let facts = fs::read(root.join("facts")).expect("signed facts");
        let verdict = (rows, facts);
        assert_eq!(baseline.get_or_insert_with(|| verdict.clone()), &verdict);
    }
    invoke(root, &["prove", "--solver", "rust"], &["split"], true);
    assert!(root.join("split/.sal-cache/proofs/v1").is_dir());
    for paths in PROJECTIONS {
        let cached = invoke(root, &["prove", "--solver", "rust", "--json", "--cache-dir", "split/.sal-cache"], paths, true);
        assert!(cached.contains("\"cached\":true"), "{cached}");
    }
    fs::write(root.join("split/d.sal"), "law broken(x: UInt8)\n  ensures identity(x as Int) != 0\nend").expect("broken law");
    invoke(root, &["test"], PROJECTIONS[3], false);
    assert!(root.join("split/.sal-cache/regressions").is_dir());
}

#[test]
fn lean_checks_the_same_obligations() {
    let dir = fixture("lean");
    let root = &dir.0;
    let has_lean = std::env::var_os("SAL_LEAN").is_some()
        || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists());
    let mut baseline = None;
    for paths in PROJECTIONS {
        let lean = invoke(root, &["emit", "lean"], paths, true);
        assert!(lean.contains("identity"), "{lean}");
        if has_lean {
            let report = invoke(root, &["prove", "--solver", "rust", "--no-cache", "--json", "--lean"], paths, true);
            assert!(report.contains("\"trust\":\"kernel\""), "{report}");
            let rows: Vec<_> = report.lines().filter(|l| l.contains("\"obligation\"")).map(str::to_owned).collect();
            assert_eq!(baseline.get_or_insert_with(|| rows.clone()), &rows);
        }
    }
    #[cfg(unix)]
    if has_lean {
        let name = "split\n#exit\n";
        fs::rename(root.join("split"), root.join(name)).expect("rename directory");
        invoke(root, &["emit", "lean", "--prove", "-o", "proof.lean"], &[name], true);
        let generated = fs::read_to_string(root.join("proof.lean")).expect("generated Lean");
        assert!(!generated.contains("#exit"));
    }
}

#[test]
fn diagnostics_are_local_and_syntax_cannot_cross_files() {
    let dir = fixture("errors");
    let root = &dir.0;
    let a = root.join("split/a.sal");
    let b = root.join("split/b.sal");
    let paths = &["split/b.sal", "split/a.sal"];
    for ending in ["", "\n", "\r\n\r\n"] {
        fs::write(&a, format!("{}{ending}", PARTS[0])).expect("write a");
        fs::write(&b, "function identity(n: Int) returns Int\n  -- comment\n  return true\nend").expect("write b");
        let err = invoke(root, &["check"], paths, false);
        assert!(err.contains("b.sal:3:"), "{err}");
    }
    fs::write(&a, "function f() returns Int\n  return 1").expect("open function");
    fs::write(&b, "end\n").expect("closing end");
    let err = invoke(root, &["check"], paths, false);
    assert!(err.contains("a.sal:") && err.contains("parse error"), "{err}");
    fs::write(&a, PARTS[1]).expect("first");
    fs::write(&b, PARTS[1]).expect("second");
    let err = invoke(root, &["check"], paths, false);
    assert!(err.contains("duplicate") && err.contains("identity") && err.contains("b.sal:1:"), "{err}");
}

#[test]
fn empty_and_overlapping_inputs_fail() {
    let dir = fixture("paths");
    let root = &dir.0;
    fs::create_dir(root.join("empty")).expect("empty");
    fs::write(root.join("empty/not.sal.txt"), PARTS[0]).expect("ignored");
    assert!(invoke(root, &["check"], &["empty", "whole.sal"], false).contains("no .sal files"));
    for paths in [["split", "split/a.sal"], ["whole.sal", "./whole.sal"]] {
        assert!(invoke(root, &["check"], &paths, false).contains("duplicate input path"));
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("split", root.join("alias")).expect("directory link");
        assert!(invoke(root, &["check"], &["alias"], false).contains("symlink"));
        std::os::unix::fs::symlink("a.sal", root.join("split/link.sal")).expect("source link");
        assert!(invoke(root, &["check"], &["split"], false).contains("symlink"));
    }
}
