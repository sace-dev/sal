//! SAL 1.1.7 Step 1 — `sal fmt` polish tests:
//! - Omit `effects none` on pure functions
//! - Preserve single intentional blank lines inside blocks (collapse 3->1, keep 0->0)
//! - Wrap long `Record(...)` constructors (> 90 chars or multi-line fields) with strict idempotence

mod common;

use std::fs;
use std::process::Command;

fn fmt_str(name: &str, src: &str) -> String {
    let dir = common::TempDir::new(name);
    let file = dir.0.join("sample.sal");
    fs::write(&file, src).expect("write");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(["fmt", "--stdout"]).arg(&file).output().expect("sal fmt");
    assert!(out.status.success(), "sal fmt failed: {}", String::from_utf8_lossy(&out.stderr));
    let once = String::from_utf8(out.stdout).expect("utf8");
    fs::write(&file, &once).expect("rewrite");
    let check = Command::new(env!("CARGO_BIN_EXE_sal")).args(["fmt", "--check"]).arg(&file).output().expect("recheck");
    assert!(check.status.success(), "fmt not idempotent:\n{once}\nstderr: {}", String::from_utf8_lossy(&check.stderr));
    let chk = Command::new(env!("CARGO_BIN_EXE_sal")).args(["check"]).arg(&file).output().expect("sal check");
    assert!(chk.status.success(), "formatted code failed check:\n{once}\nstderr: {}", String::from_utf8_lossy(&chk.stderr));
    once
}

#[test]
fn preserves_single_blank_lines_collapses_multiple_and_keeps_tight_blocks_idempotent() {
    let input = r#"function demo(flag: Bool) returns Int effects none
do
  let a = 1

  let b = 2



  let c = 3
  -- tight comment
  let d = 4

  -- spaced comment
  if flag
    let x = a + b

    return x + c + d
  end
  for i in 0..2
    let k = i
  end

  match flag
    case true
      return a
    case false
      return b
  end
end
"#;
    let want = r#"function demo(flag: Bool) returns Int
do
  let a = 1

  let b = 2

  let c = 3
  -- tight comment
  let d = 4

  -- spaced comment
  if flag
    let x = a + b

    return x + c + d
  end
  for i in 0..2
    let k = i
  end

  match flag
    case true
      return a
    case false
      return b
  end
end
"#;
    assert_eq!(fmt_str("blank_lines", input), want);
}

#[test]
fn wraps_long_record_constructors_and_keeps_short_ones_inline() {
    let input = r#"record Small
  x: Int
  y: Int
end

record DetailedConfig
  serviceName: String
  endpointPath: String
  retryAttempts: Int
  timeoutMillis: Int
end

function build() returns DetailedConfig effects none
do
  let shortOne = Small(x: 1, y: 2)
  let cfg = DetailedConfig(serviceName: "sal-compiler-gateway", endpointPath: "/v1/compile/stream", retryAttempts: shortOne.x, timeoutMillis: shortOne.y)
  return cfg
end
"#;
    let formatted = fmt_str("record_wrap", input);
    assert!(formatted.contains("  let shortOne = Small(x: 1, y: 2)\n"), "{formatted}");
    assert!(
        formatted.contains(
            "  let cfg = DetailedConfig(\n    serviceName: \"sal-compiler-gateway\",\n    endpointPath: \"/v1/compile/stream\",\n    retryAttempts: shortOne.x,\n    timeoutMillis: shortOne.y,\n  )\n  return cfg\n"
        ),
        "{formatted}"
    );
    assert!(!formatted.contains("effects none"), "{formatted}");

    // Multi-line nested record argument also wraps cleanly and stays idempotent.
    let nested = r#"record Inner
  alphaField: String
  betaField: String
end

record Outer
  label: String
  inner: Inner
end

function makeOuter() returns Outer
do
  return Outer(label: "primary", inner: Inner(alphaField: "very-long-first-component-value", betaField: "very-long-second-component-value"))
end
"#;
    let out = fmt_str("nested_record_wrap", nested);
    assert!(out.contains("  return Outer(\n    label: \"primary\",\n    inner: Inner(\n"), "{out}");
}
