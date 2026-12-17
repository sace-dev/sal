mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

fn run_sal(args: &[&str], paths: &[&Path]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(args)
        .args(paths)
        .output()
        .expect("run sal")
}

fn read_uleb32(bytes: &[u8], pos: &mut usize) -> u32 {
    let mut val = 0u32;
    let mut shift = 0u32;
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return val;
        }
        shift += 7;
    }
}

fn wasm_section5_initial_pages(bytes: &[u8]) -> u32 {
    assert!(bytes.starts_with(b"\0asm\x01\0\0\0"), "invalid WASM header");
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_uleb32(bytes, &mut pos) as usize;
        if id == 5 {
            let mut s = pos;
            let count = read_uleb32(bytes, &mut s);
            assert_eq!(count, 1);
            assert_eq!(bytes[s], 0x00);
            s += 1;
            return read_uleb32(bytes, &mut s);
        }
        pos += len;
    }
    panic!("WASM Section 5 (Memory) not found");
}

#[test]
fn cli_wasm_memory_pages_and_release_size_flags() {
    let tmp = common::TempDir::new("wasm_flags");
    let src = tmp.0.join("app.sal");
    fs::write(
        &src,
        "function add(a: Int, b: Int) returns Int\n\
           return a + b\n\
         end\n",
    )
    .expect("write app.sal");

    let out_size = tmp.0.join("app_size.wasm");
    let ok_size = run_sal(
        &["build", "--target", "wasm", "--wasm-memory-pages", "4", "--size"],
        &[&src, Path::new("-o"), &out_size],
    );
    assert!(
        ok_size.status.success(),
        "wasm --wasm-memory-pages 4 --size failed: {}",
        String::from_utf8_lossy(&ok_size.stderr)
    );
    let bytes_size = fs::read(&out_size).expect("read app_size.wasm");
    assert_eq!(wasm_section5_initial_pages(&bytes_size), 4);

    let out_rel = tmp.0.join("app_rel.wasm");
    let ok_rel = run_sal(
        &["build", "--wasm-memory-pages=16", "--release", "--target=wasm"],
        &[&src, Path::new("-o"), &out_rel],
    );
    assert!(
        ok_rel.status.success(),
        "wasm --wasm-memory-pages=16 --release failed: {}",
        String::from_utf8_lossy(&ok_rel.stderr)
    );
    let bytes_rel = fs::read(&out_rel).expect("read app_rel.wasm");
    assert_eq!(wasm_section5_initial_pages(&bytes_rel), 16);

    for bad in ["0", "1025", "abc"] {
        let out_bad = tmp.0.join(format!("bad_{bad}.wasm"));
        let res = run_sal(
            &["build", "--target", "wasm", "--wasm-memory-pages", bad],
            &[&src, Path::new("-o"), &out_bad],
        );
        assert!(
            !res.status.success(),
            "--wasm-memory-pages {bad} must fail cleanly"
        );
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(
            stderr.contains("--wasm-memory-pages"),
            "expected clear diagnostic for `{bad}`, got: {stderr}"
        );
    }

    let out_native = tmp.0.join("native.o");
    let native_bad = run_sal(
        &["build", "--target", "native", "--wasm-memory-pages", "4"],
        &[&src, Path::new("-o"), &out_native],
    );
    assert!(
        !native_bad.status.success(),
        "--wasm-memory-pages must be rejected for --target native"
    );
    let native_err = String::from_utf8_lossy(&native_bad.stderr);
    assert!(
        native_err.contains("--target wasm"),
        "expected target error, got: {native_err}"
    );
}

/// Post-Wave-1A `--elide` / `--proofs` handling: WASM consumes verified facts like the native
/// backends, `--elide=certified|smt` without `--proofs` is a harmless note, and an unknown mode
/// still fails with the inline flag echoed back.
#[test]
fn cli_wasm_accepts_proofs_and_elide_modes_and_formats_unknown_flags() {
    let tmp = common::TempDir::new("wasm_elide_flags");
    let src = tmp.0.join("app.sal");
    fs::write(
        &src,
        "function add(a: Int32, b: Int32) returns Int32\n\
           requires a >= 0 and a <= 100 and b >= 0 and b <= 100\n\
         do\n\
           return a + b\n\
         end\n",
    )
    .expect("write app.sal");

    for args in [
        &["build", "--target", "wasm", "--elide=certified"][..],
        &["build", "--target", "wasm", "--release", "--elide=smt"][..],
        &["build", "--target", "native", "--elide=certified"][..],
    ] {
        let out = tmp.0.join("out.bin");
        let res = run_sal(args, &[&src, Path::new("-o"), &out]);
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(res.status.success(), "{args:?} must build: {stderr}");
        assert!(stderr.contains("`--elide` has no effect without `--proofs"), "expected --elide note for {args:?}, got: {stderr}");
    }

    let key = tmp.0.join("cache.key");
    let facts = tmp.0.join("app.facts");
    let prove = Command::new(env!("CARGO_BIN_EXE_sal"))
        .env("SAL_CACHE_KEY_FILE", &key)
        .args(["prove", "--solver", "rust", "--no-cache", "--emit-facts"])
        .arg(&facts)
        .arg(&src)
        .output()
        .expect("run sal prove");
    assert!(prove.status.success(), "sal prove --emit-facts failed: {}", String::from_utf8_lossy(&prove.stderr));
    for elide in [None, Some("--elide=certified"), Some("--elide=smt")] {
        let out = tmp.0.join("proved.wasm");
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
        cmd.env("SAL_CACHE_KEY_FILE", &key).args(["build", "--target", "wasm", "--proofs"]).arg(&facts).args(elide);
        let res = cmd.arg(&src).arg("-o").arg(&out).output().expect("run sal build");
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(res.status.success(), "wasm --proofs {elide:?} must build: {stderr}");
        assert!(!stderr.contains("no effect without"), "--proofs given, no --elide note expected: {stderr}");
        let bytes = fs::read(&out).expect("read proved.wasm");
        assert!(bytes.starts_with(b"\0asm\x01\0\0\0"), "wasm --proofs {elide:?} wrote an invalid module");
    }

    let out_bad = tmp.0.join("bad_opt.wasm");
    let bad_opt = run_sal(
        &["build", "--target", "wasm", "--elide=bogus"],
        &[&src, Path::new("-o"), &out_bad],
    );
    assert!(!bad_opt.status.success(), "--elide=bogus must fail cleanly");
    let bad_err = String::from_utf8_lossy(&bad_opt.stderr);
    assert!(bad_err.contains("--elide=bogus"), "expected formatted inline flag in error, got: {bad_err}");

    let out_rel = tmp.0.join("rel_note.wasm");
    let rel_ok = run_sal(
        &["build", "--target", "wasm", "--release"],
        &[&src, Path::new("-o"), &out_rel],
    );
    assert!(rel_ok.status.success(), "wasm --release should succeed: {}", String::from_utf8_lossy(&rel_ok.stderr));
    let rel_stderr = String::from_utf8_lossy(&rel_ok.stderr);
    assert!(rel_stderr.contains("note:"), "expected stderr note for wasm --release, got: {rel_stderr}");
}
