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
