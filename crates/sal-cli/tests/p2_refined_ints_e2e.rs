mod common;

use common::{TempDir, output_text, sal, sal_cached_file};

const REFINED_PROGRAM: &str = "\
public type UInt24 = UInt32 where self <= 16777215
public type Int24 = Int32 where self >= -8388608 and self <= 8388607
public type UInt48 = UInt64 where self <= 281474976710655
public type Port = UInt16 where self >= 1 and self <= 65535

public function nextPort(p: Port) returns Port
  requires p < 65535
do
  return p + 1
end

public function makePort(raw: UInt16) returns Port
  requires raw >= 1
do
  let p: Port = raw as Port
  return p
end

public function clampU24(x: UInt32) returns UInt24 do
  if x > 16777215
    return 16777215
  end
  return x
end

public function clampI24(x: Int32) returns Int24 do
  if x < -8388608
    return -8388608
  end
  if x > 8388607
    return 8388607
  end
  return x
end

public function clampU48(x: UInt64) returns UInt48 do
  if x > 281474976710655
    return 281474976710655
  end
  return x
end

public function runAll() returns Int do
  let p: Port = nextPort(80)
  let q: Port = makePort(443)
  let u24: UInt24 = clampU24(16777220)
  let i24: Int24 = clampI24(-9000000)
  let u48: UInt48 = clampU48(300000000000000)
  if p == 81 and q == 443 and u24 == 16777215 and i24 == -8388608 and u48 == 281474976710655
    return 0
  end
  return 1
end
";

#[test]
fn sal_check_and_fmt_accept_valid_refined_ints_and_reject_bad_literals() {
    let dir = TempDir::new("refined_check");
    let ok_path = dir.write("ok.sal", REFINED_PROGRAM);
    let out = sal(dir.path(), &["check", ok_path.to_str().expect("path")]);
    assert!(out.status.success(), "sal check failed:\n{}", output_text(&out));

    let fmt_write = sal(dir.path(), &["fmt", ok_path.to_str().expect("path")]);
    assert!(fmt_write.status.success(), "sal fmt failed:\n{}", output_text(&fmt_write));
    let fmt_out = sal(dir.path(), &["fmt", "--check", ok_path.to_str().expect("path")]);
    assert!(fmt_out.status.success(), "sal fmt --check failed after fmt:\n{}", output_text(&fmt_out));
    let recheck = sal(dir.path(), &["check", ok_path.to_str().expect("path")]);
    assert!(recheck.status.success(), "sal check after fmt failed:\n{}", output_text(&recheck));

    let bad_path = dir.write(
        "bad.sal",
        "\
public type Port = UInt16 where self >= 1 and self <= 65535
public function bad() returns Port do
  let p: Port = 0
  return p
end
",
    );
    let bad_out = sal(dir.path(), &["check", bad_path.to_str().expect("path")]);
    assert!(!bad_out.status.success(), "expected sal check to reject out-of-range Port literal");
    let text = output_text(&bad_out);
    assert!(text.contains("violates refinement predicate of `Port`"), "unexpected error:\n{text}");
}

#[test]
fn sal_run_jit_executes_refined_ints_and_traps_on_dynamic_violation() {
    let dir = TempDir::new("refined_run");
    let ok_path = dir.write("ok.sal", REFINED_PROGRAM);
    let out = sal(dir.path(), &["run", ok_path.to_str().expect("path"), "runAll"]);
    assert!(out.status.success(), "sal run failed:\n{}", output_text(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("runAll([]) = 0"), "unexpected sal run output:\n{stdout}");

    // Dynamic violation at `raw as Port` boundary must trap at runtime.
    let trap_cast = dir.write(
        "trap_cast.sal",
        "\
public type Port = UInt16 where self >= 1 and self <= 65535
function zero() returns UInt16 do
  return 0
end
public function main() returns Int do
  let p: Port = zero() as Port
  return p as Int
end
",
    );
    let trap_out = sal(dir.path(), &["run", trap_cast.to_str().expect("path"), "main"]);
    assert!(!trap_out.status.success(), "expected dynamic `0 as Port` to trap at runtime");

    // Dynamic violation at `let u: UInt24 = big()` boundary must trap at runtime.
    let trap_let = dir.write(
        "trap_let.sal",
        "\
public type UInt24 = UInt32 where self <= 16777215
function tooBig() returns UInt32 do
  return 16777216
end
public function main() returns Int do
  let v: UInt24 = tooBig()
  return v as Int
end
",
    );
    let trap_let_out = sal(dir.path(), &["run", trap_let.to_str().expect("path"), "main"]);
    assert!(!trap_let_out.status.success(), "expected dynamic `UInt24` overflow to trap at runtime");
}

#[test]
fn sal_build_wasm_and_emit_targets_compile_refined_ints() {
    let dir = TempDir::new("refined_wasm");
    let src_path = dir.write("refined.sal", REFINED_PROGRAM);
    let wasm_path = dir.path().join("refined.wasm");

    let out = sal(
        dir.path(),
        &[
            "build",
            "--target",
            "wasm",
            src_path.to_str().expect("path"),
            "-o",
            wasm_path.to_str().expect("wasm"),
        ],
    );
    assert!(out.status.success(), "sal build --target wasm failed:\n{}", output_text(&out));
    let bytes = std::fs::read(&wasm_path).expect("read wasm");
    assert!(bytes.starts_with(b"\0asm"), "invalid wasm header");

    for target in ["c", "rust", "swift", "kotlin", "js", "st", "lean"] {
        let emit_out = sal(dir.path(), &["emit", target, src_path.to_str().expect("path")]);
        assert!(
            emit_out.status.success(),
            "sal emit {target} failed:\n{}",
            output_text(&emit_out)
        );
    }
}

#[test]
fn sal_prove_verifies_valid_refined_functions_and_refutes_violating_ones() {
    let dir = TempDir::new("refined_prove");
    let ok_path = dir.write("ok.sal", REFINED_PROGRAM);
    let (ok_out, ok_text) = sal_cached_file(&["prove", "--no-cache"], &ok_path);
    assert!(ok_out.status.success(), "sal prove failed on valid refined program:\n{ok_text}");
    assert!(ok_text.contains("0 refuted"), "expected 0 refuted:\n{ok_text}");
    assert!(ok_text.contains("nextPort#s0") && ok_text.contains("AddOverflow"), "expected tier0 proof on nextPort:\n{ok_text}");
    assert!(ok_text.contains("clampU24#s0") && ok_text.contains("clampI24#s0") && ok_text.contains("clampU48#s0"), "expected synthetic refinement ensures obligations:\n{ok_text}");

    // Refined parameter domain propagates into `law`: `p: Port` implies `p >= 1` (never refuted),
    // while `p >= 2` is refuted at the valid Port `p = 1`.
    let law_ok_path = dir.write(
        "law_ok.sal",
        "\
public type Port = UInt16 where self >= 1 and self <= 65535
public law portNeverZero(p: Port)
  ensures p >= 1
end
",
    );
    let (law_ok, law_ok_text) = sal_cached_file(&["prove", "--no-cache"], &law_ok_path);
    assert!(law_ok.status.success(), "valid refined law must not be refuted:\n{law_ok_text}");
    assert!(law_ok_text.contains("0 refuted"), "expected 0 refuted:\n{law_ok_text}");

    let law_bad_path = dir.write(
        "law_bad.sal",
        "\
public type Port = UInt16 where self >= 1 and self <= 65535
public law portAtLeastTwo(p: Port)
  ensures p >= 2
end
",
    );
    let (law_bad, law_bad_text) = sal_cached_file(&["prove", "--no-cache"], &law_bad_path);
    assert!(!law_bad.status.success(), "broken refined law must be refuted:\n{law_bad_text}");
    assert!(law_bad_text.contains("REFUTED"), "expected REFUTED verdict:\n{law_bad_text}");

    let bad_path = dir.write(
        "bad_prove.sal",
        "\
public type Port = UInt16 where self >= 1 and self <= 65535
public function uncheckedPort(raw: UInt16) returns Port do
  return raw
end
",
    );
    let (bad_out, bad_text) = sal_cached_file(&["prove", "--no-cache"], &bad_path);
    assert!(
        !bad_out.status.success() || bad_text.contains("0 proved"),
        "expected sal prove to refuse proving uncheckedPort without `raw >= 1`:\n{bad_text}"
    );
    assert!(
        bad_text.contains("ensures clause 0"),
        "expected synthetic refinement ensures obligation on uncheckedPort:\n{bad_text}"
    );
}
