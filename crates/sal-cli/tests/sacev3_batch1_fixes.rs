//! End-to-end regressions for the `sace-v3` Batch 1 field report fixes:
//! - SAL-8: reject `Own<T>` inside heap containers during `sal check`
//! - SAL-7: clear 64-bit container word-slot diagnostics (no self-contradicting
//!   `expects Record("Node"), got Record("Node")`, plus 128-bit integer guards)
//! - SAL-9: native `secret(v)` constructor with full taint enforcement
//! - SAL-6: clean C-ABI header & C11 enum names for qualified choice variants
//! - SAL-1: Lean 4 `exitRule` / `vc.rule` unification across early-return / multi-branch loops

mod backend_parity;

use std::process::Command;

#[test]
fn sal8_rejects_own_in_heap_containers_at_check_time() {
    let cases = [
        ("list_own", "record Node\n  v: Int\nend\nfunction f() returns Int effects [alloc]\n  let xs: List<Own<Node>> = listNew()\n  return listLength(xs)\nend\n"),
        ("pool_own", "record Node\n  v: Int\nend\nfunction f() returns Int effects [alloc]\n  let p: Pool<Own<Node>> = poolNew()\n  return poolLength(p)\nend\n"),
        ("map_own", "record Node\n  v: Int\nend\nfunction f() returns Int effects [alloc]\n  let m: Map<Int, Own<Node>> = mapNew()\n  return mapLength(m)\nend\n"),
        ("queue_own", "record Node\n  v: Int\nend\nfunction f() returns Int effects [alloc]\n  let q: Queue<Own<Node>> = queueNew()\n  return queueLength(q)\nend\n"),
        ("unit_own", "record Node\n  v: Int\nend\nunit Boxed: Own<Node>\nfunction f() returns Int effects [alloc]\n  let xs: List<Boxed> = listNew()\n  return listLength(xs)\nend\n"),
        ("secret_own", "record Node\n  v: Int\nend\nfunction f() returns Int effects [alloc]\n  let xs: List<Secret<Own<Node>>> = listNew()\n  return listLength(xs)\nend\n"),
    ];
    for (label, src) in cases {
        let parsed = sal_core::parse_module(src).unwrap_or_else(|e| panic!("{label}: parse: {e}"));
        let err = format!("{:?}", sal_core::check_module(&parsed).expect_err(label));
        assert!(err.contains("escape scope-based drops"), "{label}: {err}");
    }
    let ok_src = "record Node\n  v: Int\n  next: Option<Own<Node>>\nend\nfunction f() returns Option<Own<Node>> effects [alloc]\n  return Some(own(Node(v: 1, next: None)))\nend\n";
    let parsed = sal_core::parse_module(ok_src).expect("parse ok");
    sal_core::check_module(&parsed).expect("Option<Own<Node>> must stay valid");
}

#[test]
fn sal7_container_multiword_elements_report_clear_word_slot_diagnostic() {
    let cases = [
        ("pool_record", "record Node\n  a: UInt64\n  b: UInt64\nend\nfunction f() returns Int effects [alloc]\n  let p = poolNew<Node>()\n  let _ = poolAlloc(p, Node(a: 1, b: 2))\n  return poolLength(p)\nend\n", "single 64-bit word"),
        ("list_record", "record Node\n  a: UInt64\n  b: UInt64\nend\nfunction f() returns Int effects [alloc]\n  let xs = listNew<Node>()\n  let _ = listPush(xs, Node(a: 1, b: 2))\n  return listLength(xs)\nend\n", "single 64-bit word"),
        ("map_record", "record Node\n  a: UInt64\n  b: UInt64\nend\nfunction f() returns Int effects [alloc]\n  let m = mapNew<UInt64, Node>()\n  let _ = mapSet(m, 1, Node(a: 1, b: 2))\n  return mapLength(m)\nend\n", "single 64-bit word"),
        ("queue_record", "record Node\n  a: UInt64\n  b: UInt64\nend\nfunction f() returns Int effects [alloc]\n  let q = queueNew<Node>()\n  let _ = queuePush(q, Node(a: 1, b: 2))\n  return queueLength(q)\nend\n", "single 64-bit word"),
        ("list_u128", "function f(x: UInt128) returns Int effects [alloc]\n  let xs = listNew<UInt128>()\n  let _ = listPush(xs, x)\n  return listLength(xs)\nend\n", "128 bits"),
        ("map_key_u128", "function f(k: UInt128) returns Int effects [alloc]\n  let m = mapNew<UInt128, Int>()\n  let _ = mapSet(m, k, 1)\n  return mapLength(m)\nend\n", "128 bits"),
    ];
    for (label, src, needle) in cases {
        let module = backend_parity::checked(src);
        let err = sal_mir::mir::lower_module_to_mir(&module, None)
            .and_then(|m| sal_mir::mir::verify_mir(&m))
            .expect_err(label)
            .to_string();
        assert!(err.contains(needle), "{label}: expected `{needle}`, got: {err}");
        assert!(
            !err.contains("expects Record(\"Node\"), got Record(\"Node\")"),
            "{label}: self-contradicting diagnostic returned: {err}"
        );
    }
}

#[test]
fn sal9_secret_constructor_works_natively_and_enforces_taint() {
    let ok_src = r#"
record Cred
  token: Secret<String>
  key: Secret<UInt64>
end
function makeCred(t: String, k: UInt64) returns Cred
  return Cred(token: secret(t), key: secret<UInt64>(k))
end
function acceptToken(tok: Secret<String>, n: Int) returns Int
  let _ = tok
  return n + 1
end
function roundTrip() returns Int
  let c = makeCred("api-secret", 99)
  return acceptToken(c.token, 41)
end
test "secret constructor"
  assertEq(roundTrip(), 42)
end
"#;
    let dir = backend_parity::temp_dir("sal9-secret");
    std::fs::write(dir.join("input.sal"), ok_src).expect("write");
    for args in [
        &["check"][..],
        &["test"],
        &["run"],
        &["build", "--release", "-o", "out.o"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_sal"))
            .current_dir(&dir)
            .args(args)
            .arg("input.sal")
            .args((args[0] == "run").then_some("roundTrip"))
            .output()
            .expect("sal cli");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{args:?} failed:\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
        if args[0] == "run" {
            assert!(stdout.contains("42"), "{stdout}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);

    let bad_cases = [
        ("eq", "function f() returns Bool\n  return secret(1) == secret(1)\nend\n"),
        ("hash", "function f() returns UInt64\n  return hash(secret(1))\nend\n"),
        ("assert_eq", "test \"bad\"\n  assertEq(secret(1), secret(1))\nend\n"),
        ("log_sink", "function f() returns Unit effects [log]\n  let s = secret(\"pw\")\n  logInfo(s)\nend\n"),
        ("print_sink", "function f() returns Int effects [io]\n  return printInt(secret(1))\nend\n"),
        ("view_secret", "function f() returns Int\n  let a = [1, 2]\n  let _ = secret(asSlice(a))\n  return 0\nend\n"),
    ];
    for (label, src) in bad_cases {
        let parsed = sal_core::parse_module(src).unwrap_or_else(|e| panic!("{label}: parse: {e}"));
        assert!(sal_core::check_module(&parsed).is_err(), "{label} must be rejected by sal check");
    }

    let cdir = backend_parity::temp_dir("sal9-c-reject");
    std::fs::write(cdir.join("s.sal"), "function f() returns Int\n  let _ = secret(1)\n  return 0\nend\n").expect("write");
    let c_out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&cdir)
        .args(["emit", "c", "s.sal"])
        .output()
        .expect("emit c");
    let _ = std::fs::remove_dir_all(&cdir);
    assert!(!c_out.status.success(), "C emitter must reject secret(...)");
    let stderr = String::from_utf8_lossy(&c_out.stderr);
    assert!(stderr.contains("Secret"), "{stderr}");
}

#[test]
fn sal6_c_header_and_body_strip_qualified_choice_variant_prefix() {
    let src = r#"
choice EdgeKind
  Calls
  Unresolved
end
choice EdgeConfidence
  Exact
  Unresolved
end
choice PathError
  ContainsNul
  Invalid(code: Int32)
end
choice Utf8Error
  ContainsNul
  Invalid(code: Int32)
end
function classify(k: EdgeKind, c: EdgeConfidence, e: PathError) returns Int32
  let a: Int32 = match k
    case EdgeKind::Calls
      1
    case EdgeKind::Unresolved
      2
  end
  let b: Int32 = match c
    case EdgeConfidence::Exact
      10
    case EdgeConfidence::Unresolved
      20
  end
  let p: Int32 = match e
    case PathError::ContainsNul
      0
    case PathError::Invalid(code)
      code
  end
  return a + b + p
end
function makeErr(code: Int32) returns Utf8Error
  return Utf8Error::Invalid(code: code)
end
"#;
    let dir = backend_parity::temp_dir("sal6-c-header");
    std::fs::write(dir.join("input.sal"), src).expect("write");

    let hdr_out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["emit", "c", "--header", "input.sal"])
        .output()
        .expect("emit c --header");
    assert!(hdr_out.status.success(), "{}", String::from_utf8_lossy(&hdr_out.stderr));
    let hdr = String::from_utf8_lossy(&hdr_out.stdout);
    for expected in [
        "EdgeKind_Unresolved",
        "EdgeConfidence_Unresolved",
        "PathError_TAG_ContainsNul",
        "PathError_TAG_Invalid",
        "Utf8Error_TAG_ContainsNul",
        "Utf8Error_TAG_Invalid",
    ] {
        assert!(hdr.contains(expected), "missing `{expected}` in header:\n{hdr}");
    }
    assert!(!hdr.contains("sal_ns_"), "qualified variant leaked sal_ns_ mangling:\n{hdr}");

    let c_out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["emit", "c", "input.sal"])
        .output()
        .expect("emit c");
    assert!(c_out.status.success(), "{}", String::from_utf8_lossy(&c_out.stderr));
    let c_src = String::from_utf8_lossy(&c_out.stdout);
    assert!(!c_src.contains("sal_ns_"), "qualified variant leaked sal_ns_ mangling in C body:\n{c_src}");
    std::fs::write(dir.join("out.c"), c_src.as_bytes()).expect("write out.c");
    if let Ok(cc) = Command::new("cc")
        .current_dir(&dir)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-c", "out.c", "-o", "out.o"])
        .output()
    {
        assert!(cc.status.success(), "cc failed:\n{}\n--- C ---\n{c_src}", String::from_utf8_lossy(&cc.stderr));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sal1_lean_exit_rule_unifies_across_early_return_and_branches() {
    if !backend_parity::lean_available() {
        return;
    }
    let src = r#"
choice ProbeMode
  Skip
  Scan
end
function clampBit(x: Int) returns Int
  requires x >= 0
  requires x < 64
  ensures result >= 0 and result < 64
  return x
end
function bloomBitExact(mode: ProbeMode, bit: Int, words: Slice<Int>) returns Bool
  if bit < 0 or bit >= 64
    return false
  end
  match mode
    case Skip
      return false
    case Scan
      let b = clampBit(bit)
      let limit = sliceLength(words)
      for i in 0..limit
        invariant i >= 0
        invariant i <= limit
        if sliceGet(words, i) == b
          return true
        end
      end
      return false
  end
end
function bloomSingleBit(bit: Int, words: Slice<Int>) returns Bool
  return bloomBitExact(ProbeMode::Scan, bit, words)
end
function guardedSum(flag: Bool, words: Slice<Int>) returns Int
  if not flag
    return 0
  end
  var acc: Int = 0
  let n = sliceLength(words)
  if n > 100
    return 0
  end
  for i in 0..n
    invariant i >= 0
    invariant i <= n
    invariant acc >= 0
    invariant acc <= i
    if sliceGet(words, i) > 0
      acc = acc + 1
    end
  end
  return acc
end
"#;
    let dir = backend_parity::temp_dir("sal1-exit-rule");
    std::fs::write(dir.join("ok.sal"), src).expect("write ok");
    for entry in ["bloomSingleBit", "guardedSum"] {
        let out = Command::new(env!("CARGO_BIN_EXE_sal"))
            .current_dir(&dir)
            .args(["emit", "lean", "--prove=kernel", "--entry", entry, "ok.sal"])
            .output()
            .expect("emit lean");
        assert!(
            out.status.success(),
            "entry `{entry}` failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Negative check: removing the out-of-bounds guard before the exiting loop must NOT prove.
    let bad_src = src.replace("if sliceGet(words, i) == b", "if sliceGet(words, i + 1) == b");
    std::fs::write(dir.join("bad.sal"), bad_src).expect("write bad");
    let bad = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["emit", "lean", "--prove=kernel", "--entry", "bloomSingleBit", "bad.sal"])
        .output()
        .expect("emit lean bad");
    assert!(!bad.status.success(), "out-of-bounds exiting loop must not prove");
    let _ = std::fs::remove_dir_all(&dir);
}
