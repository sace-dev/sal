//! Integration tests for `sal fmt [--check] [--stdout] <path>...`: exit codes, in-place rewrite,
//! idempotence, `--` comment preservation, string literals containing `--` or control / invisible
//! characters, symlink refusal, syntax errors, CRLF input, deterministic directory walks and
//! idempotence over the `examples/*.sal` fixtures.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const UNFORMATTED: &str = "function add(a: Int, b: Int) returns Int\n    return a+b\nend\n\n\n\n\
function  twice(x: Int) returns Int   \n        return add(x,x)\nend";

fn write(path: &Path, src: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dir");
    }
    fs::write(path, src).expect("write .sal source");
}

fn sal(args: &[&str], paths: &[&Path]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sal")).args(args).args(paths).output().expect("run sal")
}

fn code(out: &Output) -> i32 {
    out.status.code().expect("sal exited with a code")
}

fn stdout(out: &Output) -> String {
    String::from_utf8(out.stdout.clone()).expect("utf-8 stdout")
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn fmt_stdout(path: &Path) -> String {
    let out = sal(&["fmt", "--stdout"], &[path]);
    assert_eq!(code(&out), 0, "fmt --stdout {}: {}", path.display(), stderr(&out));
    stdout(&out)
}

#[test]
fn check_rewrite_recheck_idempotent_and_still_checks() {
    let dir = common::TempDir::new("rewrite");
    let file = dir.0.join("prog.sal");
    write(&file, UNFORMATTED);

    let check = sal(&["fmt", "--check"], &[&file]);
    assert_eq!(code(&check), 1, "unformatted input must fail --check: {}", stderr(&check));
    assert!(stdout(&check).contains(&format!("would reformat {}", file.display())), "{}", stdout(&check));
    assert_eq!(fs::read_to_string(&file).expect("read"), UNFORMATTED, "--check must not write");

    let expected = fmt_stdout(&file);
    let rewrite = sal(&["fmt"], &[&file]);
    assert_eq!(code(&rewrite), 0, "{}", stderr(&rewrite));
    let formatted = fs::read_to_string(&file).expect("read formatted");
    assert_eq!(formatted, expected, "in-place output must equal --stdout output");
    assert_ne!(formatted, UNFORMATTED);
    assert!(formatted.ends_with('\n') && !formatted.ends_with("\n\n"), "{formatted:?}");
    assert!(formatted.lines().all(|l| l == l.trim_end()), "trailing whitespace: {formatted:?}");
    assert!(formatted.contains("\n  return a + b\n"), "two-space canonical body: {formatted:?}");

    let recheck = sal(&["fmt", "--check"], &[&file]);
    assert_eq!(code(&recheck), 0, "{}{}", stdout(&recheck), stderr(&recheck));
    assert_eq!(fmt_stdout(&file), formatted, "fmt(fmt(x)) == fmt(x)");
    let again = sal(&["fmt"], &[&file]);
    assert_eq!(code(&again), 0);
    assert_eq!(fs::read_to_string(&file).expect("read"), formatted, "second fmt is a no-op");

    let checked = sal(&["check"], &[&file]);
    assert!(checked.status.success(), "formatted output must still check: {}", stderr(&checked));
}

#[test]
fn stdout_mode_prints_without_touching_disk() {
    let dir = common::TempDir::new("stdout");
    let file = dir.0.join("prog.sal");
    write(&file, UNFORMATTED);
    let printed = fmt_stdout(&file);
    assert!(printed.starts_with("function add(a: Int, b: Int) returns Int effects none\ndo\n"), "{printed:?}");
    assert_eq!(fs::read_to_string(&file).expect("read"), UNFORMATTED);
}

/// P2-07: `--` comments (full-line, trailing, header, footer) survive formatting in place, at the
/// formatted code's indentation, and a second run is byte-identical.
#[test]
fn comments_are_preserved_in_place_and_idempotent() {
    let dir = common::TempDir::new("comment");
    let file = dir.0.join("c.sal");
    let src = "-- header\n\nfunction f() returns Int\n      -- leading\n    return 1 -- trailing\nend\n-- full line\n";
    write(&file, src);
    let want = "-- header\n\nfunction f() returns Int effects none\ndo\n  -- leading\n  return 1 -- trailing\nend\n-- full line\n";
    assert_eq!(fmt_stdout(&file), want);
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 1, "not canonical yet");
    let out = sal(&["fmt"], &[&file]);
    assert_eq!(code(&out), 0, "{}", stderr(&out));
    assert_eq!(fs::read_to_string(&file).expect("read"), want);
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 0, "fmt(fmt(x)) == fmt(x)");
    assert_eq!(fmt_stdout(&file), want);
    assert!(sal(&["check"], &[&file]).status.success(), "formatted output must still check");
}

#[test]
fn double_dash_inside_string_literal_is_not_a_comment() {
    let dir = common::TempDir::new("string");
    let file = dir.0.join("s.sal");
    let src = "test   \"x -- not a comment\"\n    assert(true)\nend\n";
    write(&file, src);
    let out = sal(&["fmt"], &[&file]);
    assert_eq!(code(&out), 0, "{}", stderr(&out));
    let formatted = fs::read_to_string(&file).expect("read");
    assert!(formatted.contains("\"x -- not a comment\""), "{formatted:?}");
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 0);
}

/// ESC and ZWSP (plus every escape the lexer knows) inside a string literal and a `test` name.
const CONTROL_CHARS: &str = "function banner() returns String\n    return \"\u{1b}[1m\u{200b}a\\tb\\n\\\"q\\\" \\\\ \u{7f}\"\nend\n\ntest   \"esc \u{1b} zw\u{200b}sp\"\n    assert(true)\nend\n";

#[test]
fn control_and_invisible_chars_in_strings_round_trip() {
    let dir = common::TempDir::new("control");
    let file = dir.0.join("esc.sal");
    write(&file, CONTROL_CHARS);
    let out = sal(&["fmt"], &[&file]);
    assert_eq!(code(&out), 0, "{}", stderr(&out));
    let formatted = fs::read_to_string(&file).expect("read");
    for kept in ["\"\u{1b}[1m\u{200b}a\\tb\\n\\\"q\\\" \\\\ \u{7f}\"", "test \"esc \u{1b} zw\u{200b}sp\" effects none"] {
        assert!(formatted.contains(kept), "`{kept:?}` not kept verbatim in {formatted:?}");
    }
    assert!(!formatted.contains("\\u{"), "Rust escapes leaked: {formatted:?}");
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 0, "idempotent");
    assert_eq!(fmt_stdout(&file), formatted);
    assert_eq!(code(&sal(&["fmt"], &[&file])), 0);
    assert_eq!(fs::read_to_string(&file).expect("read"), formatted, "second run is a no-op");
}

#[cfg(unix)]
#[test]
fn symlinked_inputs_are_refused_and_stay_links() {
    let dir = common::TempDir::new("symlink");
    let real = dir.0.join("real.sal");
    write(&real, UNFORMATTED);
    let (link, linked_dir) = (dir.0.join("link.sal"), dir.0.join("linked"));
    std::os::unix::fs::symlink(&real, &link).expect("file symlink");
    std::os::unix::fs::symlink(&dir.0, &linked_dir).expect("dir symlink");
    for (mode, input) in [(&["fmt"][..], &link), (&["fmt", "--check"][..], &link), (&["fmt"][..], &linked_dir)] {
        let out = sal(mode, &[input]);
        assert_eq!(code(&out), 2, "{mode:?} {}: {}", input.display(), stderr(&out));
        assert!(stderr(&out).contains("no symlinks"), "{}", stderr(&out));
    }
    assert!(fs::symlink_metadata(&link).expect("link").file_type().is_symlink(), "link replaced by a file");
    assert_eq!(fs::read_to_string(&real).expect("read"), UNFORMATTED, "link target rewritten");
}

#[test]
fn syntax_error_exits_two_and_leaves_file_untouched() {
    let dir = common::TempDir::new("syntax");
    let file = dir.0.join("bad.sal");
    let src = "function f( returns Int\n  return 1\nend\n";
    write(&file, src);
    for mode in [&["fmt"][..], &["fmt", "--check"], &["fmt", "--stdout"]] {
        let out = sal(mode, &[&file]);
        assert_eq!(code(&out), 2, "{mode:?}");
        assert!(stderr(&out).starts_with(&format!("{}:", file.display())), "{}", stderr(&out));
        assert_eq!(fs::read_to_string(&file).expect("read"), src);
    }
}

#[test]
fn crlf_input_is_normalized_to_lf() {
    let dir = common::TempDir::new("crlf");
    let file = dir.0.join("crlf.sal");
    let canonical = "function one() returns Int effects none\ndo\n  return 1\nend\n";
    write(&file, &canonical.replace('\n', "\r\n"));
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 1);
    assert_eq!(code(&sal(&["fmt"], &[&file])), 0);
    let formatted = fs::read_to_string(&file).expect("read");
    assert_eq!(formatted, canonical);
}

#[test]
fn directory_walk_is_recursive_sorted_and_sal_only() {
    let dir = common::TempDir::new("walk");
    write(&dir.0.join("b.sal"), "function b() returns Int\n    return 2\nend\n");
    write(&dir.0.join("a.sal"), "function a() returns Int\n    return 1\nend\n");
    write(&dir.0.join("sub/c.sal"), "function c() returns Int\n    return 3\nend\n");
    write(&dir.0.join("notes.txt"), "-- not SAL\n");

    let check = sal(&["fmt", "--check"], &[&dir.0]);
    assert_eq!(code(&check), 1);
    let order: Vec<String> = ["a.sal", "b.sal", "sub/c.sal"]
        .iter()
        .map(|f| format!("would reformat {}", dir.0.join(f).display()))
        .collect();
    assert_eq!(stdout(&check).lines().collect::<Vec<_>>(), order);

    let printed = fmt_stdout(&dir.0);
    let expected = concat!(
        "function a() returns Int effects none\ndo\n  return 1\nend\n",
        "function b() returns Int effects none\ndo\n  return 2\nend\n",
        "function c() returns Int effects none\ndo\n  return 3\nend\n",
    );
    assert_eq!(printed, expected, "files concatenated in sorted order");

    assert_eq!(code(&sal(&["fmt"], &[&dir.0])), 0);
    assert_eq!(code(&sal(&["fmt", "--check"], &[&dir.0])), 0);
    assert_eq!(fs::read_to_string(dir.0.join("notes.txt")).expect("read"), "-- not SAL\n");
}

#[test]
fn usage_errors_exit_two() {
    let dir = common::TempDir::new("usage");
    let file = dir.0.join("u.sal");
    write(&file, "function u() returns Int\n  return 1\nend\n");
    assert_eq!(code(&sal(&["fmt", "--check", "--stdout"], &[&file])), 2);
    assert_eq!(code(&sal(&["fmt"], &[])), 2);
    assert_eq!(code(&sal(&["fmt", "--bogus"], &[&file])), 2);
    assert_eq!(code(&sal(&["fmt"], &[&dir.0.join("missing.sal")])), 2);
}

/// Every `--` comment of `src` (outside string literals), trailing whitespace dropped.
fn comment_lines(src: &str) -> Vec<String> {
    let stripped = strip_comments(src);
    src.lines().zip(stripped.lines()).filter(|(full, code)| full.len() > code.len()).map(|(full, code)| full[code.len()..].trim_end().to_owned()).collect()
}

/// Drops `--` comments outside string literals (the code-only view of a fixture).
fn strip_comments(src: &str) -> String {
    let mut out = String::new();
    for line in src.lines() {
        let (mut in_string, mut escaped, mut cut) = (false, false, line.len());
        for (i, c) in line.char_indices() {
            match (in_string, c) {
                (true, _) if escaped => escaped = false,
                (true, '\\') => escaped = true,
                (_, '"') => in_string = !in_string,
                (false, '-') if line[i..].starts_with("--") => {
                    cut = i;
                    break;
                }
                _ => {}
            }
        }
        out.push_str(&line[..cut]);
        out.push('\n');
    }
    out
}

#[test]
fn every_example_fixture_formats_idempotently() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut fixtures: Vec<PathBuf> = fs::read_dir(&examples)
        .expect("examples dir")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "sal"))
        .collect();
    fixtures.sort();
    assert!(!fixtures.is_empty(), "no fixtures under {}", examples.display());
    let dir = common::TempDir::new("fixtures");
    for fixture in &fixtures {
        let src = fs::read_to_string(fixture).expect("read fixture");
        let name = fixture.file_name().expect("file name");
        let copy = dir.0.join(name);
        write(&copy, &strip_comments(&src));
        let once = fmt_stdout(&copy);
        write(&copy, &once);
        assert_eq!(fmt_stdout(&copy), once, "{} is not idempotent", fixture.display());
        assert_eq!(code(&sal(&["fmt", "--check"], &[&copy])), 0, "{}", fixture.display());
        let commented = dir.0.join(format!("commented_{}", name.to_string_lossy()));
        write(&commented, &src);
        let kept = fmt_stdout(&commented);
        assert_eq!(comment_lines(&kept), comment_lines(&src), "{}: comments lost or reordered", fixture.display());
        write(&commented, &kept);
        assert_eq!(fmt_stdout(&commented), kept, "{} with comments is not idempotent", fixture.display());
    }
}

/// `sal` killed after 30 s, so a regression that blocks (on a FIFO) fails instead of hanging.
fn sal_bounded(args: &[&str], paths: &[&Path]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(args)
        .args(paths)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn sal");
    let start = std::time::Instant::now();
    while child.try_wait().expect("poll sal").is_none() {
        if start.elapsed() > std::time::Duration::from_secs(30) {
            let _ = child.kill();
            panic!("sal {args:?} {paths:?} still running after 30 s");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    child.wait_with_output().expect("sal output")
}

/// P1-25: FIFOs (which blocked forever), devices (`/dev/zero` exhausted memory) and files over
/// the 16 MiB cap are refused before reading, named directly or found by a directory walk.
#[test]
fn special_and_oversized_files_are_refused_without_reading() {
    use std::os::unix::fs::FileTypeExt as _;
    let dir = common::TempDir::new("special");
    let fifo = dir.0.join("pipe.sal");
    assert!(Command::new("mkfifo").arg(&fifo).status().expect("run mkfifo").success(), "mkfifo");
    let big = dir.0.join("big.sal");
    write(&big, &"\n".repeat((16 << 20) + 1));
    write(&dir.0.join("ok.sal"), "function f() returns Int effects none\ndo\n  return 1\nend\n");
    let cases: [(&Path, &str); 4] =
        [(&fifo, "expected a regular .sal file"), (Path::new("/dev/zero"), "expected a regular .sal file"), (&big, "larger than"), (&dir.0, "pipe.sal: error: expected a regular")];
    for (path, want) in cases {
        let out = sal_bounded(&["fmt", "--check"], &[path]);
        assert_eq!(code(&out), 2, "{}: {}", path.display(), stderr(&out));
        assert!(stderr(&out).contains(want), "{}: want `{want}` in {}", path.display(), stderr(&out));
    }
    assert!(fs::symlink_metadata(&fifo).expect("fifo").file_type().is_fifo(), "the FIFO stays a FIFO");
}

/// P2-08: canonical inputs that used to be rewritten (a multi-line `if` in a `law` clause lost its
/// indentation, an expression `else if` became a nested `else` / `if` staircase) are fixed points.
#[test]
fn law_clause_and_expression_else_if_are_fixed_points() {
    let dir = common::TempDir::new("fixed");
    let law = "law pickPositive(b: Bool)\n  let v = if b\n    1\n  else\n    2\n  end\n  ensures v > 0\n  proof tested\nend\n";
    let pick = "function pick(b: Bool, c: Bool) returns Int effects none\ndo\n  return if b\n    1\n  else if c\n    2\n  else\n    3\n  end\nend\n";
    let nested = "function g(a: Int) returns Int effects none\ndo\n  let r = match a\n    case 0\n      if a > 1\n        1\n      else if a > 2\n        2\n      else\n        match a\n          case 1\n            3\n          else\n            4\n        end\n      end\n    else\n      5\n  end\n  return r\nend\n";
    for (name, src) in [("law.sal", law), ("pick.sal", pick), ("nested.sal", nested)] {
        let file = dir.0.join(name);
        write(&file, src);
        assert_eq!(fmt_stdout(&file), src, "{name} must already be canonical");
        assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 0, "{name}");
    }
}

/// P2-08: a 62-link expression `else if` chain stays flat (it used to nest one level per link and
/// overflow the parser's nesting limit on re-parse), and a parenthesised `(if ...)` / `(match ...)`
/// statement keeps its parentheses (bare, it re-parsed as a statement and failed the AST check).
#[test]
fn long_else_if_chains_and_parenthesised_branch_statements_round_trip() {
    let dir = common::TempDir::new("chain");
    let mut chain = String::from("function f(x: Int) returns Int\n  return if x == 0\n    0\n");
    for k in 1..=62 {
        let _ = std::fmt::Write::write_fmt(&mut chain, format_args!("  else if x == {k}\n    {k}\n"));
    }
    chain.push_str("  else\n    -1\n  end\nend\n");
    let paren = "function f(x: Int) effects [io]\n  (if x > 0\n    printInt(1)\n  else\n    printInt(2)\n  end)\n  (match x\n    case 0\n      printInt(3)\n    else\n      printInt(4)\n  end)\nend\n";
    for (name, src, want) in [("chain.sal", chain.as_str(), "  else if x == 62\n    62\n"), ("paren.sal", paren, "  (if x > 0\n    printInt(1)\n")] {
        let file = dir.0.join(name);
        write(&file, src);
        let formatted = fmt_stdout(&file);
        assert!(formatted.contains(want), "{name}: {formatted}");
        assert!(formatted.lines().all(|l| l.len() - l.trim_start().len() <= 6), "{name}: nesting grew:\n{formatted}");
        write(&file, &formatted);
        assert_eq!(fmt_stdout(&file), formatted, "{name}: fmt(fmt(x)) == fmt(x)");
    }
}

/// P2-A1: a leading UTF-8 BOM is dropped like `sal check` drops it, never a syntax error; the
/// canonical output has none.
#[test]
fn utf8_bom_is_stripped_like_sal_check() {
    let dir = common::TempDir::new("bom");
    let file = dir.0.join("bom.sal");
    let canonical = "function one() returns Int effects none\ndo\n  return 1\nend\n";
    write(&file, &format!("\u{FEFF}{canonical}"));
    assert_eq!(fmt_stdout(&file), canonical);
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 1);
    assert_eq!(code(&sal(&["fmt"], &[&file])), 0);
    assert_eq!(fs::read_to_string(&file).expect("read"), canonical);
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 0);
}

/// SAL 1.1.5/1.1.6: canonical `var`, omitted `returns Unit`, indented `effects`, wrapped params.
#[test]
fn canonical_var_and_wrapped_signatures_are_idempotent() {
    let dir = common::TempDir::new("s115_p1");
    let file = dir.0.join("modern.sal");
    let input = "\
function clamp(value: Int, lower: Int, upper: Int) returns Int effects none\n  requires lower <= upper\n  ensures result >= lower\ndo\n  var current: Int = value -- counter\n  if current < lower\n    current = lower\n  end\n  return current\nend\n\n\
function touch(edit value: Int) returns Unit effects none\ndo\n  value = value + 1\nend\n\n\
function longEffects(firstValue: String, secondValue: String) returns Result<String, Int> effects [alloc]\ndo\n  return Ok(firstValue)\nend\n\n\
function veryLongSignature(firstParameter: String, secondParameter: String, thirdParameter: String) returns Result<String, Int> effects [alloc, io]\ndo\n  return Ok(firstParameter)\nend\n";
    let expected = "\
function clamp(value: Int, lower: Int, upper: Int) returns Int\n  effects none\n  requires lower <= upper\n  ensures result >= lower\ndo\n  var current: Int = value -- counter\n  if current < lower\n    current = lower\n  end\n  return current\nend\n\n\
function touch(edit value: Int) effects none\ndo\n  value = value + 1\nend\n\n\
function longEffects(firstValue: String, secondValue: String) returns Result<String, Int>\n  effects [alloc]\ndo\n  return Ok(firstValue)\nend\n\n\
function veryLongSignature(\n  firstParameter: String,\n  secondParameter: String,\n  thirdParameter: String\n) returns Result<String, Int>\n  effects [alloc, io]\ndo\n  return Ok(firstParameter)\nend\n";
    write(&file, input);
    assert_eq!(fmt_stdout(&file), expected);
    assert_eq!(code(&sal(&["fmt"], &[&file])), 0);
    assert_eq!(fs::read_to_string(&file).expect("read"), expected);
    assert_eq!(code(&sal(&["fmt", "--check"], &[&file])), 0);
    assert!(sal(&["check"], &[&file]).status.success());

    // `let mut` is permanently rejected by `sal fmt` / parser.
    let legacy = dir.0.join("legacy.sal");
    write(&legacy, "function bad() returns Int\n  let mut x = 1\n  return x\nend\n");
    let out = sal(&["fmt"], &[&legacy]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("use `var` instead of `let mut` for mutable bindings"),
        "expected let-mut rejection diagnostic, got: {stderr}"
    );
}

mod common;
