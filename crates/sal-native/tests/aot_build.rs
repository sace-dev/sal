mod common;

use common::{TempDir, check_sal};
use sal_native::aot::{link_c_harness, link_static_lib};
use sal_native::compile_module_object;
use std::fs;
use std::process::Command;

fn assert_valid_object_header(bytes: &[u8]) {
    assert!(bytes.len() >= 16, "object file unexpectedly short: {} bytes", bytes.len());
    if cfg!(target_os = "macos") {
        assert_eq!(
            &bytes[..4],
            &[0xcf, 0xfa, 0xed, 0xfe],
            "expected 64-bit Mach-O little-endian magic (0xcffaedfe), got {:02x?}",
            &bytes[..4]
        );
    } else if cfg!(target_os = "linux") {
        assert_eq!(
            &bytes[..4],
            b"\x7fELF",
            "expected ELF magic (\\x7fELF), got {:02x?}",
            &bytes[..4]
        );
    }
}

#[test]
fn emits_valid_native_objects_for_bank_and_plc() {
    let bank_mod = check_sal(include_str!("../../../examples/bank.sal"));
    let bank_obj = compile_module_object(&bank_mod).expect("compile bank.sal to .o");
    assert_valid_object_header(&bank_obj.object_bytes);
    assert!(!bank_obj.target_triple.is_empty());
    assert!(bank_obj.exports.contains(&"applyTransfer".to_string()));
    assert!(bank_obj.exports.contains(&"transferDemo".to_string()));
    assert!(bank_obj.exports.contains(&"fibonacci".to_string()));

    let plc_mod = check_sal(include_str!("../../../examples/plc_interlock.sal"));
    let plc_obj = compile_module_object(&plc_mod).expect("compile plc_interlock.sal to .o");
    assert_valid_object_header(&plc_obj.object_bytes);
    assert!(plc_obj.exports.contains(&"pressScan".to_string()));
    assert!(plc_obj.exports.contains(&"pressMotorAllowed".to_string()));
}

#[test]
fn links_and_runs_standalone_native_bank_executable() {
    let bank_mod = check_sal(include_str!("../../../examples/bank.sal"));
    let bank_obj = compile_module_object(&bank_mod).expect("compile bank.sal to .o");
    assert_valid_object_header(&bank_obj.object_bytes);

    let tmp = TempDir::new("aot_bank_exe");
    let obj_path = tmp.path().join("bank.o");
    let archive_path = tmp.path().join("libbank.a");
    let exe_path = tmp.path().join("bank_runner");

    fs::write(&obj_path, &bank_obj.object_bytes).expect("write bank.o");

    link_static_lib(&obj_path, &archive_path).expect("ar rcs libbank.a");
    let archive_bytes = fs::read(&archive_path).expect("read libbank.a");
    assert!(
        archive_bytes.starts_with(b"!<arch>\n"),
        "expected valid Unix ar archive header"
    );

    let c_main = r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t transferDemo(int64_t, int64_t);
extern int64_t fibonacci(int64_t);
int main(void) {
    int64_t t = transferDemo(1000, 250);
    int64_t f = fibonacci(40);
    printf("%lld %lld", (long long)t, (long long)f);
    return 0;
}
"#;
    link_c_harness(&obj_path, c_main, &exe_path).expect("link standalone native executable");

    let output = Command::new(&exe_path)
        .output()
        .expect("execute standalone native binary");
    assert!(
        output.status.success(),
        "standalone binary exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf-8 stdout");
    assert_eq!(stdout, "250 102334155");
    eprintln!(
        "bank.o: {} bytes | target: {} | standalone stdout: {:?}",
        bank_obj.object_bytes.len(),
        bank_obj.target_triple,
        stdout
    );
}

#[test]
fn links_and_runs_standalone_native_alloc_executable() {
    let src = r#"
function allocAotSmoke() returns Int
  effects [alloc]
do
  let s = stringConcat("sal-", "aot")
  let sub = stringSlice(s, 0, 3)
  let firstByte = stringByteAt(sub, 0)
  let b: Bytes = bytesNew()
  let _ = bytesPush(b, 10)
  let _ = bytesPush(b, 20)
  let _ = bytesSet(b, 1, 25)
  let bSum = (bytesGet(b, 0) as Int) + (bytesGet(b, 1) as Int)
  let xs = listNew()
  let _ = listPush(xs, 100)
  let _ = listPush(xs, 200)
  let ys = listClone(xs)
  let _ = listSet(ys, 0, 50)
  let listSum = listGet(xs, 0) + listGet(ys, 0)
  let _ = listDrop(xs)
  let _ = listDrop(ys)
  let m = mapNew()
  let _ = mapSet(m, 7, 33)
  var mVal = 0
  if mapHas(m, 7)
    mVal = mapGet(m, 7)
  end
  let _ = mapDrop(m)
  let p = poolNewBounded(2)
  let id = poolAlloc(p, 9)
  let pVal = poolGet(p, id)
  let _ = poolFree(p, id)
  return firstByte + bSum + listSum + mVal + pVal + stringLength(s)
end
"#;
    let module = check_sal(src);
    let artifact = compile_module_object(&module).expect("compile [alloc] module to .o");
    assert_valid_object_header(&artifact.object_bytes);
    assert!(
        artifact.needs_sal_runtime(),
        "[alloc] object must detect sal_rt_* dependency"
    );

    let tmp = TempDir::new("aot_alloc_exe");
    let obj_path = tmp.path().join("alloc_demo.o");
    let exe_explicit = tmp.path().join("alloc_runner_explicit");
    let exe_auto = tmp.path().join("alloc_runner_auto");
    fs::write(&obj_path, &artifact.object_bytes).expect("write alloc_demo.o");

    let rt_info = sal_native::aot::ensure_runtime_staticlib_for_object(&obj_path)
        .expect("emit libsal_rt.a beside .o")
        .expect("expected RuntimeLinkInfo for [alloc] object");
    assert_eq!(rt_info.archive_path, tmp.path().join("libsal_rt.a"));
    let archive_bytes = fs::read(&rt_info.archive_path).expect("read libsal_rt.a");
    assert!(archive_bytes.starts_with(b"!<arch>\n"));

    let c_main = r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t allocAotSmoke(void);
int main(void) {
    printf("%lld", (long long)allocAotSmoke());
    return 0;
}
"#;
    let expected = (i64::from(b's') + 35 + 150 + 33 + 9 + 7).to_string();

    sal_native::aot::link_c_harness_with_libs(
        &obj_path,
        &[rt_info.archive_path.as_path()],
        &rt_info.native_flags,
        c_main,
        &exe_explicit,
    )
    .expect("link [alloc] .o with emitted libsal_rt.a");
    let out1 = Command::new(&exe_explicit).output().expect("run explicit exe");
    assert!(
        out1.status.success(),
        "explicit exe failed ({}): {}",
        out1.status,
        String::from_utf8_lossy(&out1.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out1.stdout), expected);

    link_c_harness(&obj_path, c_main, &exe_auto).expect("auto-link [alloc] exe");
    let out2 = Command::new(&exe_auto).output().expect("run auto exe");
    assert!(
        out2.status.success(),
        "auto exe failed ({}): {}",
        out2.status,
        String::from_utf8_lossy(&out2.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out2.stdout), expected);
}
