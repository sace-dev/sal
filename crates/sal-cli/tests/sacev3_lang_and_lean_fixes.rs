mod backend_parity;

use std::process::Command;

const CHOICES: &str = r#"
choice PathError
 ContainsNul
 Invalid(code: Int)
end
choice Utf8Error
 ContainsNul
 Invalid(code: Int)
end
function decode(e: PathError) returns Int
 match e
 case ContainsNul
  return 0
 case PathError::Invalid(c)
  return c
 end
end
function answer() returns Int
 let u = Utf8Error::ContainsNul
 match u
 case Utf8Error::ContainsNul
  return decode(PathError::Invalid(code: 42))
 case Invalid(c)
  return c
 end
end
test "answer"
 assertEq(answer(), 42)
end
"#;

fn exercise(label: &str, source: &str) {
    let dir = backend_parity::temp_dir(label);
    std::fs::write(dir.join("input.sal"), source).expect("source");
    for args in [&["check"][..], &["test"], &["run"], &["build", "--release", "-o", "out.o"],
        &["emit", "c"], &["emit", "rust"], &["emit", "lean"], &["prove", "--lean", "--solver", "rust"]] {
        if args.contains(&"--lean") && !backend_parity::lean_available() { continue; }
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
            .args(args).arg("input.sal").args((args[0] == "run").then_some("answer")).output().expect("CLI");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{args:?} {stdout} {}", String::from_utf8_lossy(&out.stderr));
        if args[0] == "run" { assert!(stdout.contains("42"), "{stdout}"); }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn qualified_choices() {
    exercise("choice-owners", CHOICES);
    for (old, new, reason) in [
        ("Utf8Error::ContainsNul", "ContainsNul", "ambiguous variant"),
        ("PathError::Invalid(code:", "Invalid(code:", "ambiguous variant"),
        ("case ContainsNul", "case Utf8Error::ContainsNul", "unknown variant"),
    ] {
        let module = sal_core::parse_module(&CHOICES.replacen(old, new, 1)).expect("parse");
        let err = format!("{:?}", sal_core::check_module(&module).expect_err("reject"));
        assert!(err.contains(reason), "{err}");
    }
}

#[test]
fn namespaced_choice() {
    let source = r"
namespace model
 public choice Flag
  Set
  Clear
 end
end
function answer() returns Int
 match model::Flag::Set
 case model::Flag::Set
  return 42
 case model::Clear
  return 0
 end
end
";
    backend_parity::checked(source);
}

const CURSOR: &str = r#"
must record CodecWriter
 pos: Int
end
must record Pair
 writer: CodecWriter
 len: Int
end
function bump(edit w: CodecWriter) returns Unit
 w.pos = w.pos + 1
end
function codecFinish(take w: CodecWriter) returns Int
 let CodecWriter(pos) = take w
 return pos
end
function peel(take pair: Pair) returns Int
 let Pair(writer: inner, len: _) = take pair
 return codecFinish(take inner)
end
function answer() returns Int
 var w = CodecWriter(pos: 41)
 bump(edit w)
 let pair = Pair(writer: take w, len: 1)
 return peel(take pair)
end
test "answer"
 assertEq(answer(), 42)
end
"#;

#[test]
fn linear_record_take() {
    exercise("cursor-take", CURSOR);
    let module = sal_core::parse_module(CURSOR).expect("parse");
    let printed = sal_core::pretty_print_module(&module);
    assert!(printed.contains("let CodecWriter(pos) = take w"), "{printed}");
    backend_parity::checked(&printed);
    for (old, new) in [
        ("return pos", "return w.pos"),
        ("let CodecWriter(pos) = take w", "let pos = w.pos"),
        ("return pos", "return pos + w.pos"),
        ("let CodecWriter(pos)", "let Pair(pos)"),
        ("let CodecWriter(pos)", "let CodecWriter(pos, pos: p)"),
        ("let CodecWriter(pos)", "let copied = w\n let CodecWriter(pos)"),
        ("let CodecWriter(pos)", "w.pos = 0\n let CodecWriter(pos)"),
        ("writer: inner", "writer: _"),
        ("writer: inner, ", ""),
        ("return peel(take pair)", "let dup = pair.writer\n return peel(take pair)"),
        ("return codecFinish(take inner)", "return 0"),
    ] {
        let bad = sal_core::parse_module(&CURSOR.replace(old, new)).expect("negative parse");
        assert!(sal_core::check_module(&bad).is_err(), "{new}");
    }
}

#[test]
fn unspecified_loop_guidance() {
    let module = backend_parity::checked("function count(n: Int) returns Int\n var i = 0\n while i < n\n i = i + 1\n end\n return i\nend\n");
    let message = sal_mir::fir::lower_module_to_fir(&module, None).expect_err("missing specs").to_string();
    for hint in ["FIR v2", "invariant", "decreases", "for i in 0..N"] {
        assert!(message.contains(hint), "{message}");
    }
}

const ORDER_MIDPOINT: &str = r#"
choice OrderCmp
 Less
 Equal
 Greater
end
record OrderKey
 major: UInt64
 minor: UInt64
end
function orderWordCompare(a: UInt64, b: UInt64) returns OrderCmp
 if a < b
  return Less
 else if a > b
  return Greater
 end
 return Equal
end
function orderKey(major: UInt64, minor: UInt64) returns OrderKey
 return OrderKey(major: major, minor: minor)
end
function orderEq(a: OrderKey, b: OrderKey) returns Bool
 return a.major == b.major and a.minor == b.minor
end
function orderCompare(a: OrderKey, b: OrderKey) returns OrderCmp
 if a.major != b.major
  return orderWordCompare(a.major, b.major)
 end
 return orderWordCompare(a.minor, b.minor)
end
function orderMidpoint(a: OrderKey, b: OrderKey) returns Option<OrderKey>
 if orderCompare(a, b) != Less
  return None
 end
 let gap = b.major - a.major
 let high = a.major + gap / 2
 let low = a.minor / 2 + b.minor / 2 + a.minor % 2 * (b.minor % 2)
 let half: UInt64 = 9223372036854775808
 var mid = orderKey(high, low)
 if gap % 2 == 1
  if low >= half
   mid = orderKey(high + 1, low - half)
  else
   mid = orderKey(high, low + half)
  end
 end
 if orderEq(a, mid)
  return None
 end
 return Some(mid)
end
"#;

#[test]
fn order_midpoint_lean_kernel_proof() {
    if !backend_parity::lean_available() { return; }
    let dir = backend_parity::temp_dir("order-midpoint");
    std::fs::write(dir.join("ok.sal"), ORDER_MIDPOINT).expect("ok");
    let ok = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
        .args(["emit", "lean", "--prove=kernel", "--entry", "orderMidpoint", "ok.sal"]).output().expect("lean ok");
    assert!(ok.status.success(), "{}{}", String::from_utf8_lossy(&ok.stdout), String::from_utf8_lossy(&ok.stderr));
    let bad_src = ORDER_MIDPOINT.replace("if orderCompare(a, b) != Less\n  return None\n end", "");
    std::fs::write(dir.join("bad.sal"), bad_src).expect("bad");
    let bad = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
        .args(["emit", "lean", "--prove=kernel", "--entry", "orderMidpoint", "bad.sal"]).output().expect("lean bad");
    assert!(!bad.status.success(), "unguarded midpoint must not prove");
    let _ = std::fs::remove_dir_all(dir);
}
