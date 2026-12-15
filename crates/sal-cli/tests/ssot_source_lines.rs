//! One source-loading and line-splitting authority (`sal_core::lexer::{read_regular_source,
//! strip_bom, split_lines, count_lines}`) and span-erased AST equality (`Module::eq_ignoring_spans`):
//! a file with lone `\r` (or VT/FF/NEL/LS/PS) line breaks no longer shifts the file-local lines of
//! the files joined after it (diagnostics and `-g` metadata), a UTF-8 BOM is accepted by every
//! front end, and every source reader refuses links, special files and files over 16 MiB.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

/// Every lexer line break other than `\n` / `\r\n`; `str::lines` splits on none of them.
const ODD_BREAKS: [&str; 6] = ["\r", "\u{0b}", "\u{0c}", "\u{85}", "\u{2028}", "\u{2029}"];

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn scratch(tag: &str) -> Scratch {
    let dir = std::env::temp_dir().join(format!("sal_ssot_lines_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("scratch dir");
    Scratch(dir)
}

/// `sal` in `dir`, killed after 30 s so a reader that blocks (on a FIFO) fails instead of hanging.
fn sal(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(dir)
        .env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sal");
    let start = Instant::now();
    while child.try_wait().expect("poll sal").is_none() {
        assert!(start.elapsed() < Duration::from_secs(30), "sal {args:?} still running after 30 s");
        std::thread::sleep(Duration::from_millis(20));
    }
    let Output { status, stdout, stderr } = child.wait_with_output().expect("sal output");
    (status.success(), String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned())
}

/// `function one` written with `brk` as its only line break (three lines, closed by one more).
fn one_with(brk: &str) -> String {
    format!("function one() returns Int{brk}  return 1{brk}end{brk}")
}

#[test]
fn odd_line_breaks_keep_later_file_diagnostics_exact() {
    let dir = scratch("diag");
    fs::write(dir.0.join("b.sal"), "function two() returns Int\n  -- comment\n  return true\nend\n").expect("b");
    for brk in ODD_BREAKS.into_iter().chain(["\n", "\r\n"]) {
        fs::write(dir.0.join("a.sal"), one_with(brk)).expect("a");
        let (ok, _, err) = sal(&dir.0, &["check", "a.sal", "b.sal"]);
        assert!(!ok && err.contains("b.sal:3:"), "{brk:?}: the error is on b.sal line 3:\n{err}");
    }
}

#[test]
fn odd_line_breaks_keep_later_file_debug_lines_exact() {
    let dir = scratch("dbg");
    fs::write(dir.0.join("b.sal"), "\nfunction two() returns Int\n  return 2\nend\n").expect("b");
    for brk in ODD_BREAKS {
        fs::write(dir.0.join("a.sal"), one_with(brk)).expect("a");
        let (ok, ir, err) = sal(&dir.0, &["emit", "llvm", "-g", "a.sal", "b.sal"]);
        assert!(ok, "{brk:?}: {err}");
        for (name, line) in [("one", 1), ("two", 2)] {
            let sub = ir.lines().find(|l| l.contains(&format!("DISubprogram(name: \"{name}\""))).expect("subprogram");
            assert!(sub.contains(&format!(" line: {line},")), "{brk:?}: `{name}` is on line {line}: {sub}");
        }
    }
}

#[test]
fn split_and_count_lines_follow_the_lexer() {
    for brk in ODD_BREAKS.into_iter().chain(["\n", "\r\n"]) {
        let src = one_with(brk);
        assert_eq!(sal_core::lexer::split_lines(&src), ["function one() returns Int", "  return 1", "end"], "{brk:?}");
        let eof = sal_core::tokenize(&src).expect("lex").last().expect("eof").span.line;
        assert_eq!(sal_core::lexer::count_lines(&src) + 1, usize::try_from(eof).expect("line"), "{brk:?}");
    }
    assert_eq!(sal_core::lexer::count_lines("a\r\r\nb"), 3);
}

#[test]
fn utf8_bom_is_accepted_by_every_front_end() {
    let body = "function answer() returns Int effects none\ndo\n  return 42\nend\n";
    let bom = format!("\u{FEFF}{body}");
    let parsed = sal_core::parse_module(&bom).expect("parse_module accepts a leading BOM");
    assert!(parsed.eq_ignoring_spans(&sal_core::parse_module(body).expect("plain")));
    let tokens = sal_core::tokenize(&bom).expect("tokenize");
    assert_eq!((tokens[0].span.line, tokens[0].span.col), (1, 1), "the BOM takes no column");
    assert!(sal_core::parse_module(&format!("{body}\u{FEFF}")).is_err(), "only a leading BOM is dropped");
    let dir = scratch("bom");
    fs::write(dir.0.join("bom.sal"), &bom).expect("bom");
    fs::write(dir.0.join("more.sal"), "\u{FEFF}function twice() returns Int\n  return answer() * 2\nend\n").expect("more");
    assert!(sal(&dir.0, &["check", "bom.sal"]).0);
    let (ok, _, err) = sal(&dir.0, &["check", "bom.sal", "more.sal"]);
    assert!(ok, "{err}");
    let (ok, out, err) = sal(&dir.0, &["fmt", "--stdout", "bom.sal"]);
    assert!(ok && out == body, "{err}\n{out}");
}

#[test]
fn eq_ignoring_spans_ignores_layout_only() {
    let tight = "function f(x: Int) returns Int\n  if x > 0\n    return x\n  end\n  return 0 - x\nend\n";
    let loose = "\n\nfunction f(x: Int) returns Int\n\n    if x > 0\n        return x\n    end\n    return 0 - x\nend\n";
    let (a, b) = (sal_core::parse_module(tight).expect("a"), sal_core::parse_module(loose).expect("b"));
    assert_ne!(a, b, "the layouts must differ in their spans");
    assert!(a.eq_ignoring_spans(&b) && b.eq_ignoring_spans(&a));
    let (mut sa, mut sb) = (a.clone(), b.clone());
    sa.strip_spans();
    sb.strip_spans();
    assert_eq!(sa, sb);
    let other = sal_core::parse_module(&tight.replace("0 - x", "1 - x")).expect("c");
    assert!(!a.eq_ignoring_spans(&other), "a different literal is a different program");
}

#[test]
fn fmt_output_reparses_to_the_same_program_for_every_example() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut fixtures: Vec<PathBuf> =
        fs::read_dir(&examples).expect("examples").map(|e| e.expect("entry").path()).filter(|p| p.extension().is_some_and(|x| x == "sal")).collect();
    fixtures.sort();
    assert!(!fixtures.is_empty());
    let mut moved = 0;
    for fixture in &fixtures {
        let src = fs::read_to_string(fixture).expect("fixture");
        let (ok, out, err) = sal(&examples, &["fmt", "--stdout", fixture.to_str().expect("path")]);
        assert!(ok, "{}: {err}", fixture.display());
        let (before, after) = (sal_core::parse_module(&src).expect("source"), sal_core::parse_module(&out).expect("formatted"));
        assert!(before.eq_ignoring_spans(&after), "{}: fmt changed the program", fixture.display());
        moved += usize::from(before != after);
    }
    assert!(moved > 0, "some fixture must move under `sal fmt` for span erasure to matter");
}

#[test]
fn fmt_places_comments_identically_for_every_line_break() {
    let dir = scratch("fmtbreaks");
    let with = |brk: &str| format!("-- head{brk}{brk}function f() returns Int{brk}  -- body{brk}  return 1 -- one{brk}end{brk}");
    fs::write(dir.0.join("lf.sal"), with("\n")).expect("lf");
    let (ok, want, err) = sal(&dir.0, &["fmt", "--stdout", "lf.sal"]);
    assert!(ok && want.contains("-- head\n\n"), "{err}\n{want}");
    for brk in ODD_BREAKS {
        fs::write(dir.0.join("odd.sal"), with(brk)).expect("odd");
        let (ok, out, err) = sal(&dir.0, &["fmt", "--stdout", "odd.sal"]);
        assert!(ok && out == want, "{brk:?}: {err}\n{out}");
    }
}

#[cfg(unix)]
#[test]
fn every_reader_refuses_links_special_and_oversized_files() {
    let dir = scratch("readers");
    let root = &dir.0;
    fs::write(root.join("real.sal"), "\u{FEFF}function f() returns Int\n  return 1\nend\n").expect("real");
    std::os::unix::fs::symlink(root.join("real.sal"), root.join("link.sal")).expect("link");
    let fifo_ok = Command::new("mkfifo").arg(root.join("pipe.sal")).status().is_ok_and(|s| s.success());
    let big = usize::try_from(sal_core::lexer::MAX_SOURCE_BYTES).expect("cap") + 1;
    fs::write(root.join("big.sal"), "\n".repeat(big)).expect("big");
    // The shared reader as `sal check`, `sal fmt` and the SACE import drive it.
    let read = |path: &Path| {
        let meta = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
        sal_core::lexer::read_regular_source(meta.is_file(), meta.len(), || {
            let file = fs::File::open(path)?;
            let is_file = file.metadata()?.is_file();
            Ok((file, is_file))
        })
    };
    assert!(read(&root.join("real.sal")).expect("regular").starts_with('\u{FEFF}'), "the raw text keeps its BOM");
    let mut cases = vec![("link.sal", "no symlinks"), ("big.sal", "larger than")];
    if fifo_ok {
        cases.push(("pipe.sal", "expected a regular .sal file"));
    }
    for (name, want) in cases {
        let direct = read(&root.join(name)).expect_err(name);
        assert!(direct.contains(want), "{name}: {direct}");
        for args in [&["check"][..], &["fmt", "--check"], &["fmt", "--stdout"]] {
            let (ok, _, err) = sal(root, &[args, &[name]].concat());
            assert!(!ok && err.contains(want), "{args:?} {name}: want `{want}` in {err}");
        }
    }
    assert!(read(root).is_err(), "a directory is not a source file");
    assert!(fs::symlink_metadata(root.join("link.sal")).expect("link").file_type().is_symlink());
}
