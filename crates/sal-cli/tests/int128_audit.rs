mod backend_parity;

use backend_parity::temp_dir;

#[test]
fn scalar_edit_header_and_wide_matches() {
    use std::{fs, process::Command};
    if sal_codegen::llvm::find_clang().is_none() { return; }
    let dir = temp_dir("edit128");
    fs::write(dir.join("audit.sal"), r"
choice Tag
  First
  Last
end
record Mixed
  flag: Bool
  value: UInt128
end
function bump(edit xs: Slice<UInt128>, d: UInt128) returns Unit
  sliceSet(edit xs, 0, sliceGet(xs, 0) + d)
end
function makeMixed(x: UInt128) returns Mixed
  return Mixed(flag: true, value: x)
end
function makeOptU128(x: UInt128) returns Option<UInt128>
  return Some(x)
end
function signedTag(t: Tag) returns Int128
  return match t
  case First
    10
  case Last
    20
  end
end
function unsignedTag(t: Tag) returns UInt128
  return match t
  case First
    9223372036854775807
  case Last
    9223372036854775808
  end
end
function signedBool(b: Bool) returns Int128
  return match b
  case false
    Int128::MIN
  case true
    Int128::MAX
  end
end
function unsignedBool(b: Bool) returns UInt128
  return match b
  case false
    10
  case true
    UInt128::MAX
  end
end
").expect("source");
    let sal = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("sal");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        out.stdout
    };
    fs::write(dir.join("audit.h"), sal(&["emit", "c", "--header", "audit.sal"])).expect("header");
    fs::write(dir.join("audit.c"), r#"
#include "audit.h"
typedef unsigned __int128 Word;
int main(void) {
    Word hi = (Word)1 << 127, x = hi;
    sal_slice_unsigned___int128 xs = {&x,1,0};
    bump(&xs, 42);
    Mixed m = {0};
    makeMixed(x, &m);
    __sal_opt_UInt128 opt = {0};
    makeOptU128(x, &opt);
    if (x != hi+42 || !m.flag || m.value != x) return 1;
    if (sizeof(opt.tag)!=1 || !opt.tag || opt.data.__sal_opt_UInt128__Some.value != x) return 2;
    Tag a = 0, b = 1;
    if (signedTag(&a)!=10 || signedTag(&b)!=20) return 3;
    if (unsignedTag(&a)!=INT64_MAX || unsignedTag(&b)!=(Word)INT64_MAX+1) return 4;
    if ((Word)signedBool(false)!=hi || (Word)signedBool(true)!=hi-1) return 5;
    return unsignedBool(false)!=10 || unsignedBool(true)!=~(Word)0;
}
"#).expect("caller");
    for opt in ["--release", "--size"] {
        sal(&["build", opt, "audit.sal", "-o", "audit.o"]);
        let link = Command::new("cc").current_dir(&dir)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsanitize=undefined,alignment",
                   "-fno-sanitize-recover=all", "audit.c", "audit.o", "-o", "caller"]).output().expect("cc");
        assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
        let status = Command::new(dir.join("caller")).status().expect("caller");
        assert!(status.success(), "{opt}: {status}");
    }
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn upper_half_refutations() {
    use std::{fs, process::Command};
    let dir = temp_dir("upper_half");
    for (name, predicate, witness) in [
        ("u128AlwaysBelowHalf", "x < 0x80000000000000000000000000000000", 1_u128 << 127),
        ("u128Add1NeverOverflows", "x + 1 > x", u128::MAX),
    ] {
        let src = dir.join("law.sal");
        fs::write(&src, format!("law {name}(x: UInt128)\n ensures {predicate}\nend\n")).expect("law");
        for args in [
            &["test", "--no-prop-cache", "--prop-cases", "2000"][..],
            &["prove", "--solver", "rust", "--json", "--no-cache"][..],
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(args).arg(&src).output().expect("sal");
            let report = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(!out.status.success() && report.contains(&witness.to_string()), "{report}");
            if args[0] == "prove" {
                assert!(report.contains("\"status\":\"refuted\"") && report.contains("\"replay_verified\":true"), "{report}");
            }
        }
    }
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn wide_literal_ranges() {
    use std::{fs, process::Command};
    let dir = temp_dir("ranges128");
    for (ty, expr, max) in [
        ("UInt128", "-1", u128::MAX),
        ("UInt128", "match x\n case -1\n 0\n else\n 1\n end", u128::MAX),
        ("Int128", "match x\n case 340282366920938463463374607431768211455\n 0\n else\n 1\n end", i128::MAX.cast_unsigned()),
    ] {
        let src = dir.join("range.sal");
        fs::write(&src, format!("function bad(x: {ty}) returns {ty}\n return {expr}\nend\n")).expect("source");
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).arg("check").arg(&src).output().expect("check");
        let report = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(!out.status.success() && report.contains(&format!("..={max}")), "{report}");
    }
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn leading_width_kernel() {
    if !backend_parity::lean_available() { return; }
    let dir = temp_dir("leading128");
    let src = dir.join("clz.sal");
    std::fs::write(&src, "law clzBound(x: UInt128)\n ensures leadingZeros(x) <= 128\nend\n").expect("law");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "--json"])
        .arg(&src).output().expect("prove");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && stdout.contains("\"trust\":\"kernel\""), "{stdout} {}", String::from_utf8_lossy(&out.stderr));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn temporary_slice_store_selects_native_header() {
    use std::{fs, process::Command};
    let dir = temp_dir("temporary_view");
    let src = dir.join("view.sal");
    for (store, native) in [("sliceSet(asEditSlice(edit a), 0, x)", true), ("arraySet(edit a, 0, x)", false)] {
        fs::write(&src, format!("function put(x: UInt128) returns Option<UInt128>\n var a: Array<UInt128, 1> = [0]\n {store}\n return Some(a[0])\nend\n")).expect("source");
        let emit = |flags: &[&str]| Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "c"]).args(flags).arg(&src).output().expect("emit");
        let header = emit(&["--header"]);
        assert!(header.status.success(), "{}", String::from_utf8_lossy(&header.stderr));
        let text = String::from_utf8_lossy(&header.stdout);
        assert_eq!(text.contains("__sal_opt_UInt128 *restrict"), native, "{text}");
        assert!(emit(&[]).status.success());
    }
    let _ = fs::remove_dir_all(dir);
}

/// V2 App 4 P0: `sal emit c --header --abi=native` declares the `sal build` object ABI for a
/// module that needs no native views itself, and `sal emit c --abi=native` exports that same
/// ABI, so one caller links against either; without `--abi` both stay on the standalone C ABI.
#[test]
fn abi_native_header_links_release_object_and_emitted_c() {
    use std::{fs, process::Command};
    if sal_codegen::llvm::find_clang().is_none() { return; }
    let dir = temp_dir("abi_native");
    fs::write(dir.join("abi.sal"), "record Pt\n  x: Int32\n  y: Int64\nend\nchoice Mode\n  Fast\n  Slow\nend\n\
function mk(x: Int32) returns Pt\n  return Pt(x: x, y: 7)\nend\n\
function sumv(xs: Slice<Int>) returns Int\n  var t = 0\n  for i in 0..sliceLength(xs)\n    t = t + sliceGet(xs, i)\n  end\n  return t\nend\n\
function isPos(b: Bool, x: Int) returns Bool\n  return b and x > 0\nend\n\
function weight(m: Mode, p: Pt) returns Int\n  return match m\n    case Fast\n      p.y\n    case Slow\n      (p.x as Int64) * 2\n  end\nend\n").expect("source");
    let sal = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("sal");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        out.stdout
    };
    let auto = String::from_utf8_lossy(&sal(&["emit", "c", "--header", "abi.sal"])).to_string();
    assert!(auto.contains("Pt mk(int32_t x);") && auto.contains("/* C ABI of `sal emit c`"), "{auto}");
    fs::write(dir.join("abi.h"), sal(&["emit", "c", "--header", "--abi=native", "abi.sal"])).expect("header");
    fs::write(dir.join("abi.c"), sal(&["emit", "c", "--abi=native", "abi.sal"])).expect("emitted C");
    fs::write(dir.join("caller.c"), "#include \"abi.h\"\nint main(void) {\n    int64_t xs[3] = {1, 2, 3};\n    sal_slice_int64_t v = {xs, 3, 0};\n\
    Pt p = {0, 0};\n    Mode m = Mode_Slow;\n    mk(5, &p);\n    if (p.x != 5 || p.y != 7) return 1;\n    if (sumv(&v) != 6) return 2;\n\
    if (isPos(1, 4) != 1 || isPos(0, 4) != 0) return 3;\n    return weight(&m, &p) != 10;\n}\n").expect("caller");
    sal(&["build", "--release", "abi.sal", "-o", "abi.o"]);
    for unit in ["abi.o", "abi.c"] {
        let link = Command::new("cc").current_dir(&dir)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "caller.c", unit, "-o", "caller"]).output().expect("cc");
        assert!(link.status.success(), "{unit}: {}", String::from_utf8_lossy(&link.stderr));
        let status = Command::new(dir.join("caller")).status().expect("caller");
        assert!(status.success(), "{unit}: {status}");
    }
    let _ = fs::remove_dir_all(dir);
}
