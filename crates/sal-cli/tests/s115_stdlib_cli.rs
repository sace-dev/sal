//! SAL 1.1.5 Wave 0B: `--stdlib` discovery (`--stdlib=<dir>`, `$SAL_STDLIB_DIR`, `./stdlib`),
//! recursive stdlib collection without following links, deduplication against files named on the
//! command line, `sal build --link`, `libsal_stdlib_ffi.a` staging for `sal_std_*` externs, and
//! the `sal_stdlib_ffi` JIT symbol registry (linked with the `sal-native` runtime its exports call).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const STD_ADD: &str = "function stdAdd(a: Int, b: Int) returns Int\n  return a + b\nend\n";
const STD_TWICE: &str = "function stdTwice(x: Int) returns Int\n  return stdAdd(x, x)\nend\n\ntest \"twice\"\n  assertEq(stdTwice(4), 8)\nend\n";
const USER: &str = "function appMain() returns Int\n  return stdTwice(21)\nend\n";
const STD_EXTERN: &str = "namespace stdlib\n  extern function sal_std_version() returns Int64 effects [ffi]\nend\n";

fn path_str(path: &Path) -> &str {
    path.to_str().expect("UTF-8 temp path")
}

/// Runs `sal args` in `cwd` with `$SAL_STDLIB_DIR` set to `env_dir` (removed when `None`).
fn sal(args: &[&str], cwd: Option<&Path>, env_dir: Option<&Path>) -> (Output, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
    cmd.args(args);
    match env_dir {
        Some(dir) => cmd.env("SAL_STDLIB_DIR", dir),
        None => cmd.env_remove("SAL_STDLIB_DIR"),
    };
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let out = cmd.output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

#[test]
fn explicit_stdlib_dir_adds_nested_files_to_check_and_run() {
    let tmp = std_fixture("explicit");
    let user = tmp.0.join("user.sal");
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let (out, text) = sal(&["check", path_str(&user)], None, None);
    assert!(!out.status.success(), "without --stdlib `stdTwice` is unknown: {text}");
    let (out, text) = sal(&["check", &flag, path_str(&user)], None, None);
    assert!(out.status.success(), "{text}");
    assert!(text.contains("4 symbol(s)"), "stdAdd + stdTwice + test + appMain: {text}");
    let (out, text) = sal(&["run", &flag, path_str(&user), "appMain"], None, None);
    assert!(out.status.success() && text.contains("appMain([]) = 42"), "{text}");
}

#[test]
fn stdlib_alone_checks_and_tests_without_other_paths() {
    let tmp = std_fixture("alone");
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let (out, text) = sal(&["check", &flag], None, None);
    assert!(out.status.success() && text.contains("OK `--stdlib`"), "{text}");
    let (out, text) = sal(&["test", &flag], None, None);
    assert!(out.status.success() && text.contains("PASS test  twice"), "{text}");
    let empty = tmp.0.join("empty");
    fs::create_dir_all(&empty).expect("create empty stdlib");
    let (out, text) = sal(&["check", &format!("--stdlib={}", path_str(&empty))], None, None);
    assert!(!out.status.success() && text.contains("no .sal files"), "{text}");
}

#[test]
fn bare_stdlib_uses_env_then_current_dir() {
    let tmp = std_fixture("env");
    let user = tmp.0.join("user.sal");
    let (out, text) = sal(&["check", "--stdlib", path_str(&user)], None, Some(&tmp.0.join("std")));
    assert!(out.status.success(), "$SAL_STDLIB_DIR: {text}");
    let (out, text) = sal(&["check", "--stdlib", path_str(&user)], None, Some(&tmp.0.join("missing")));
    assert!(!out.status.success() && text.contains("$SAL_STDLIB_DIR"), "an explicit env dir must exist: {text}");
    fs::rename(tmp.0.join("std"), tmp.0.join("stdlib")).expect("rename to ./stdlib");
    let (out, text) = sal(&["check", "--stdlib", "user.sal"], Some(&tmp.0), None);
    assert!(out.status.success(), "./stdlib: {text}");
    let (out, text) = sal(&["check", "--stdlib=/nonexistent/sal/stdlib", "user.sal"], Some(&tmp.0), None);
    assert!(!out.status.success() && text.contains("--stdlib"), "{text}");
}

#[test]
fn stdlib_files_named_on_the_command_line_are_not_duplicates() {
    let tmp = std_fixture("dedup");
    let std = tmp.0.join("std");
    let (a, user) = (std.join("a.sal"), tmp.0.join("user.sal"));
    let flag = format!("--stdlib={}", path_str(&std));
    let (out, text) = sal(&["check", &flag, path_str(&a), path_str(&user)], None, None);
    assert!(out.status.success(), "{text}");
    let (out, text) = sal(&["test", path_str(&std.join("sub").join("b.sal")), &flag], None, None);
    assert!(out.status.success() && text.contains("PASS test  twice"), "{text}");
    let (out, text) = sal(&["check", path_str(&a), path_str(&a)], None, None);
    assert!(!out.status.success() && text.contains("duplicate input path"), "plain duplicates still fail: {text}");
}

#[cfg(unix)]
#[test]
fn stdlib_walk_never_follows_links() {
    let tmp = std_fixture("links");
    let outside = tmp.0.join("outside");
    fs::create_dir_all(&outside).expect("create outside dir");
    fs::write(outside.join("broken.sal"), "function oops( returns\n").expect("write broken.sal");
    std::os::unix::fs::symlink(outside.join("broken.sal"), tmp.0.join("std").join("link.sal")).expect("file link");
    std::os::unix::fs::symlink(&outside, tmp.0.join("std").join("linkdir")).expect("dir link");
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let (out, text) = sal(&["check", &flag, path_str(&tmp.0.join("user.sal"))], None, None);
    assert!(out.status.success(), "links under the stdlib are skipped: {text}");
}

#[test]
fn build_link_inputs_are_validated_and_listed() {
    let tmp = std_fixture("link");
    let (user, obj) = (tmp.0.join("user.sal"), tmp.0.join("user.o"));
    let archive = tmp.0.join("libextra.a");
    fs::write(&archive, b"!<arch>\n").expect("write archive");
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let link_path = format!("--link={}", path_str(&archive));
    let (out, text) = sal(&["build", &flag, "--link", "m", &link_path, path_str(&user), "-o", path_str(&obj)], None, None);
    assert!(out.status.success(), "{text}");
    assert!(text.contains(&format!("extra link inputs: -lm {}", path_str(&archive))), "{text}");
    assert!(fs::metadata(&obj).is_ok_and(|m| m.len() > 0), "the object is written");
    for bad in ["-lfoo", "/nonexistent/libnope.a", "../x"] {
        let (out, text) = sal(&["build", &flag, "--link", bad, path_str(&user), "-o", path_str(&obj)], None, None);
        assert!(!out.status.success() && text.contains("`--link`"), "{bad}: {text}");
    }
    let wasm = tmp.0.join("user.wasm");
    let (out, text) = sal(&["build", "--target", "wasm", &flag, "--link", "m", path_str(&user), "-o", path_str(&wasm)], None, None);
    assert!(!out.status.success() && text.contains("`--link` applies to `--target native`"), "{text}");
}

#[test]
fn sal_std_externs_stage_or_explain_the_stdlib_archive() {
    let tmp = std_fixture("ffi");
    fs::write(tmp.0.join("std").join("version.sal"), STD_EXTERN).expect("write version.sal");
    let (user, obj) = (tmp.0.join("user.sal"), tmp.0.join("user.o"));
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let (out, text) = sal(&["build", &flag, path_str(&user), "-o", path_str(&obj)], None, None);
    assert!(out.status.success(), "a missing archive is a warning, not a failed build: {text}");
    assert!(text.contains("libsal_stdlib_ffi.a") && text.contains("sal_std_version"), "{text}");
    let staged = tmp.0.join("libsal_stdlib_ffi.a");
    assert_eq!(staged.is_file(), text.contains("stdlib FFI archive:"), "{text}");
    let (out, text) = sal(&["build", path_str(&user), "-o", path_str(&obj), &flag], None, None);
    assert!(out.status.success(), "{text}");
    let (_, plain) = sal(&["build", path_str(&tmp.0.join("std").join("a.sal")), "-o", path_str(&obj)], None, None);
    assert!(!plain.contains("libsal_stdlib_ffi.a"), "no sal_std_* extern, no stdlib archive: {plain}");
}

// @sace-calls stdlib_jit_symbols
// @sace-calls sal_std_version
// @sace-calls runtime_symbols
#[test]
fn stdlib_jit_symbols_export_the_version() {
    // The stdlib exports call `sal_rt_*` (`rt_bridge`): a test binary that keeps them must also
    // link the `sal-native` runtime, which nothing else in this crate references.
    assert!(!sal_codegen::runtime::runtime_symbols().is_empty());
    let symbols = sal_stdlib_ffi::stdlib_jit_symbols();
    assert!(symbols.iter().any(|(name, addr)| *name == "sal_std_version" && !addr.is_null()), "{symbols:?}");
    assert_eq!(sal_stdlib_ffi::sal_std_version(), 10105);
    let tmp = std_fixture("jit_ver");
    let src = "namespace stdlib\n  extern function sal_std_version() returns Int\n  function ver() returns Int\n    return sal_std_version()\n  end\nend\ntest \"sal_std_version via jit\"\n  assertEq(stdlib::ver(), 10105)\nend\n";
    fs::write(tmp.0.join("std").join("ver.sal"), src).expect("write ver.sal");
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let (out, text) = sal(&["test", &flag], None, None);
    assert!(out.status.success() && text.contains("PASS") && text.contains("sal_std_version via jit"), "{text}");
}

/// Copies every `.sal` file under `dir` (recursively) flat into `out` as `<prefix>_<name>`.
fn copy_flat(dir: &Path, prefix: &str, out: &Path) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir).expect("read stdlib dir").filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for path in entries {
        let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        if path.is_dir() {
            copy_flat(&path, &format!("{prefix}_{name}"), out);
        } else if path.extension().is_some_and(|ext| ext == "sal") {
            fs::copy(&path, out.join(format!("{prefix}_{name}"))).expect("copy stdlib source");
        }
    }
}

const FS_WRITE: &str = "namespace stdlib.fs\n  extern function sal_std_fs_write_atomic(path: String, data: Bytes) returns Int32 effects [io]\nend\n";

// @sace-calls std_fixture
// @sace-calls sal
// @sace-calls path_str
// @sace-calls copy_flat
/// P0-1 source provenance: a file outside the `--stdlib` root is user code.
#[test]
fn user_files_cannot_forge_stdlib_items_or_externs() {
    let tmp = std_fixture("forge");
    let flag = format!("--stdlib={}", path_str(&tmp.0.join("std")));
    let forged = tmp.0.join("forged.sal");
    fs::write(&forged, "namespace stdlib.forged\n  function stdEvil() returns Int\n    return 1\n  end\nend\n").expect("write forged.sal");
    let (out, text) = sal(&["check", &flag, path_str(&forged)], None, None);
    assert!(!out.status.success() && text.contains("outside the `--stdlib` tree cannot declare items in `namespace stdlib.*`"), "{text}");
    // Without `--stdlib`, user code may re-declare a `sal_std_*` extern only with its exact audited signature.
    fs::write(&forged, FS_WRITE).expect("write exact extern");
    let (out, text) = sal(&["check", path_str(&forged)], None, None);
    assert!(out.status.success(), "the audited declaration itself is fine: {text}");
    for altered in [FS_WRITE.replace("[io]", "[alloc, io]"), FS_WRITE.replace("data: Bytes", "edit data: Bytes"), FS_WRITE.replace("Int32", "Int64")] {
        fs::write(&forged, &altered).expect("write altered extern");
        let (out, text) = sal(&["check", path_str(&forged)], None, None);
        assert!(!out.status.success() && text.contains("must match an audited standard-library declaration"), "{altered}: {text}");
    }
    let (out, text) = sal(&["check", &flag, path_str(&forged)], None, None);
    assert!(!out.status.success() && text.contains("outside the `--stdlib` tree"), "{text}");
    // Byte-identical copies of the whole real stdlib stay accepted as user files.
    let copy = tmp.0.join("copy");
    fs::create_dir_all(&copy).expect("create copy dir");
    copy_flat(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib"), "std", &copy);
    let (out, text) = sal(&["check", path_str(&copy)], None, None);
    assert!(out.status.success(), "a verbatim stdlib copy must check without `--stdlib`: {text}");
}

mod common;

/// Temp fixture dir holding `std/a.sal`, `std/sub/b.sal`, `std/README.txt`, and `user.sal`.
fn std_fixture(tag: &str) -> common::TempDir {
    let dir = common::TempDir::new(tag);
    dir.write("std/a.sal", STD_ADD);
    dir.write("std/sub/b.sal", STD_TWICE);
    dir.write("std/README.txt", "not SAL");
    dir.write("user.sal", USER);
    dir
}
