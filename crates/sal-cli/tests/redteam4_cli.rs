//! Red-team #4 regressions on the CLI.
//!
//! - P1: `[v; N]` repeat literals of 256 and 4096 elements extract to Lean as
//!   `Array.replicate N v` (not `N` copies, which exceed Lean's recursion depth) and
//!   `sal emit lean --prove` discharges reads of them with standard axioms only.
//! - P2-2: a closure that *calls* an `edit`-capturing closure inherits its `edit` captures, so
//!   `apply(big, g)` (where `g` calls `f`, which edits `big`) is rejected by `sal check` just
//!   like `apply(big, f)`, at every nesting depth.
//! - P2-3: mutating storage a closure captures names the closure, not a "slice".

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const CLOSURES: &str = "record Big\n  a: Array<Int, 8>\n  n: Int\nend\n\
function apply(b: Big, f: Fn() returns Int) returns Int\n  let before = b.n\n  let r = f()\n  return before * 1000 + b.n * 10 + r\nend\n";

/// `drv` with closure `f` editing `big`, `g` calling `f`, `h` calling `g`, then `TAIL`.
fn nested(tail: &str) -> String {
    format!(
        "{CLOSURES}function drv(k: Int) returns Int\n  var big = Big(a: [0; 8], n: k)\n\
  let f = function() returns Int do\n    big.n = big.n + 5\n    return 1\n  end\n\
  let g = function() returns Int do\n    return f()\n  end\n\
  let h = function() returns Int do\n    return g() + 1\n  end\n  {tail}\nend\n"
    )
}

const CAPTURE_CONFLICT: &str = "function t() returns Int\n  var c: Array<Int, 4> = [1, 2, 3, 4]\n\
  let f = function() returns Int do\n    arraySet(edit c, 1, 5)\n    return 0\n  end\n\
  arraySet(edit c, f(), 5)\n  return arrayGet(c, 0)\nend\n";

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some()
        || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_rt4_{label}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn sal(args: &[&str], file: &Path) -> (Output, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(args).arg(file).output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

fn check(dir: &Path, name: &str, src: &str) -> (bool, String) {
    let file = dir.join(format!("{name}.sal"));
    std::fs::write(&file, src).expect("write sal");
    let (out, text) = sal(&["check"], &file);
    (out.status.success(), text)
}

#[test]
fn nested_closure_edit_capture_is_rejected_at_every_depth() {
    let dir = temp_dir("nested");
    for (name, tail) in [("direct", "return apply(big, f)"), ("one", "return apply(big, g)"), ("two", "return apply(big, h)")] {
        let (ok, text) = check(&dir, name, &nested(tail));
        assert!(!ok, "{name}: `apply(big, ..)` with a closure that (transitively) edits `big` must be rejected:\n{text}");
        assert!(text.contains("MVS aliasing violation") && text.contains("`big`"), "{name}: {text}");
    }
    let (ok, text) = check(&dir, "clean", &nested("return g() + h() + big.n"));
    assert!(ok, "calling the closures directly is fine:\n{text}");
}

#[test]
fn closure_capture_conflict_names_the_closure() {
    let dir = temp_dir("names");
    let (ok, text) = check(&dir, "conflict", CAPTURE_CONFLICT);
    assert!(!ok, "{text}");
    assert!(text.contains("cannot mutate `c` while closure `f` captures it"), "{text}");
    assert!(!text.contains("slice `f`"), "a closure is not a slice: {text}");
}

#[test]
fn lean_proves_reads_of_long_repeat_literals() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = temp_dir("lean");
    let mut sizes = Vec::new();
    for n in [256, 4096] {
        let src = format!(
            "function t{n}(i: Int) returns Int\n  requires i >= 0 and i < {n}\n  ensures result == 0\n  let a = [0; {n}]\n  return arrayGet(a, i)\nend\n\
function u{n}() returns Int\n  ensures result == 7\n  let b = [7; {n}]\n  return arrayGet(b, {n} - 1)\nend\n\
law rep{n}(i: Int)\n  requires i >= 0 and i < {n}\n  ensures arrayGet([3; {n}], i) == 3\nend\n"
        );
        let file = dir.join(format!("rep{n}.sal"));
        std::fs::write(&file, src).expect("write sal");
        let out_lean = dir.join(format!("Rep{n}.lean"));
        let (out, text) = sal(&["emit", "lean", "--prove", "-o", out_lean.to_str().unwrap_or_default()], &file);
        assert!(out.status.success(), "[_; {n}]: sal emit lean --prove failed:\n{text}");
        assert!(!text.contains("sorryAx"), "[_; {n}]: {text}");
        assert!(text.contains("proved 5 "), "[_; {n}]: expected 5 theorems:\n{text}");
        let lean = std::fs::read_to_string(&out_lean).expect("read lean");
        assert!(lean.contains(&format!("Array.replicate {n} (0 : Int64)")), "[_; {n}] must extract as `Array.replicate`");
        sizes.push((n, lean.len()));
    }
    // The fixed runtime prelude dominates the file; the per-array body must be O(1) in N.
    if let [(_, small), (_, large)] = sizes[..] {
        assert!(large.abs_diff(small) < 1024, "the extraction must not grow with N: {sizes:?}");
    }
}
