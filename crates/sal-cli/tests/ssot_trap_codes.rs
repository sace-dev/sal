//! SSOT Wave 2A: [`TrapCode`] is the one authority for SAL's trap codes. Its codes are the MIR
//! `TRAP_*` constants, a `TRAP_OVERFLOW` `TrapIf` is an `Overflow` obligation site (it used to
//! fall through to `Runtime`), `RT_MANIFEST` tags every trapping runtime symbol with its exact
//! code (replacing the JIT / LLVM trapping-extern tables), the runtime's sticky error flag keeps
//! that exact code, so `listGet(xs, 5)` reports `index out of bounds` (not `overflow`) in the JIT
//! and in a `-g` binary, and a NaN `Decimal` conversion reports a cast fault. The native object
//! backends reserve exactly `sal_core::symbols`' C symbols (`sal_fault` included).

#![cfg(unix)]

use sal_codegen::aot::link_c_harness;
use sal_codegen::llvm::find_clang;
use sal_codegen::runtime::{sal_rt_dec_from_f64, sal_rt_list_get, sal_rt_list_new, sal_rt_take_arith_error, take_trap};
use sal_mir::fir::FaultKind;
use sal_mir::mir::{
    MirDecFrame, MirExpr, MirExprKind, MirFunction, MirStmt, MirType, SiteKind, TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST,
    TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW, obligation_sites,
};
use sal_mir::rt_manifest::{RT_MANIFEST, rt_symbol};
use sal_mir::trap::TrapCode;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const OOB_SAL: &str = "\
function pickOob(i: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  let v = listGet(xs, i)
  listDrop(xs)
  return v
end
function nanToDec(n: Int) returns Int
  let f: Float = (0 as Float) / (0 as Float)
  return (f as Decimal) as Int + n
end
";

const DRIVER_C: &str = r#"
#include <stdint.h>
#include <string.h>
int64_t pickOob(int64_t);
int64_t nanToDec(int64_t);
int main(int argc, char **argv) {
  const char *w = argc > 1 ? argv[1] : "";
  if (!strcmp(w, "oob")) return (int)pickOob(5);
  if (!strcmp(w, "nan")) return (int)nanToDec(0);
  return pickOob(0) == 1 ? 0 : 1;
}
"#;

fn sal() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_sal"))
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_ssot_traps_{label}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn run(dir: &Path, program: &Path, args: &[&str]) -> Output {
    Command::new(program).current_dir(dir).args(args).output().unwrap_or_else(|e| panic!("{}: {e}", program.display()))
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

#[test]
fn trap_code_is_the_single_authority_for_codes_names_and_site_kinds() {
    let codes = [TRAP_OVERFLOW, TRAP_DIV_ZERO, TRAP_CAST, TRAP_CONTRACT, TRAP_BOUNDS, TRAP_ASSERT];
    assert_eq!(TrapCode::ALL.map(TrapCode::code), codes);
    for trap in TrapCode::ALL {
        assert_eq!(TrapCode::from_u8(trap.code()), Some(trap));
        assert_eq!(FaultKind::of_site(trap.site_kind()).trap_code(), trap.code(), "{trap:?}: site kind and fault agree");
    }
    assert_eq!([0, 7, u8::MAX].map(TrapCode::from_u8), [None, None, None]);
    assert_eq!(TrapCode::Bounds.short_name(), "index out of bounds");
    assert_eq!(TrapCode::Cast.short_name(), "cast out of range");
    assert!(TrapCode::Contract.is_logic_fault() && TrapCode::Assert.is_logic_fault() && !TrapCode::Bounds.is_logic_fault());
    let trap_if = |code| MirFunction {
        name: "t".to_string(),
        params: Vec::new(),
        ret: MirType::Unit,
        pure: true,
        body: vec![MirStmt::TrapIf { cond: MirExpr::new(MirType::Bool, MirExprKind::Bool(false)), code }],
        dec_frame: MirDecFrame::Skip,
        keep_decimals: Vec::new(),
        origin: sal_mir::mir::MirFnOrigin::User,
        linkage: sal_mir::mir::MirLinkage::Export,
    };
    let kind = |code| obligation_sites(&trap_if(code)).iter().map(|s| s.kind).collect::<Vec<_>>();
    assert_eq!(kind(TRAP_OVERFLOW), [SiteKind::Overflow], "a TRAP_OVERFLOW TrapIf is an overflow site, not `Runtime`");
    assert_eq!(kind(TRAP_BOUNDS), [SiteKind::ArrayBounds]);
    assert_eq!(kind(TRAP_ASSERT), [SiteKind::Assert]);
}

#[test]
fn rt_manifest_tags_every_trapping_symbol_with_its_exact_code() {
    let trap = |name: &str| rt_symbol(name).and_then(|s| s.trap);
    for name in ["sal_rt_list_get", "sal_rt_bytes_get", "sal_rt_str_byte_at", "sal_rt_str_slice", "sal_rt_map_key_at", "sal_rt_map_val_at", "sal_rt_set_get_at"] {
        assert_eq!(trap(name), Some(TrapCode::Bounds), "{name}");
    }
    for name in ["sal_rt_map_get", "sal_rt_pool_get", "sal_rt_queue_pop", "sal_rt_queue_peek"] {
        assert_eq!(trap(name), Some(TrapCode::Overflow), "{name}: still a checked extern");
    }
    for name in ["sal_rt_dec_to_int", "sal_rt_dec_to_u64", "sal_rt_dec_from_scaled", "sal_rt_dec_from_f64"] {
        assert_eq!(trap(name), Some(TrapCode::Cast), "{name}");
    }
    let decimals = RT_MANIFEST.iter().filter(|s| s.name.starts_with("sal_rt_dec_"));
    assert!(decimals.clone().count() > 20 && decimals.into_iter().all(|s| s.trap.is_some()), "every Decimal extern is checked");
    assert_eq!(trap("sal_rt_list_push"), None);
}

#[test]
fn runtime_records_the_exact_trap_code() {
    let list = sal_rt_list_new();
    assert_eq!(sal_rt_list_get(list, 5), 0);
    assert_eq!(sal_rt_take_arith_error(), i64::from(TRAP_BOUNDS), "an out-of-bounds read records Bounds");
    assert_eq!(sal_rt_list_get(0, 0), 0);
    assert_eq!(take_trap(), Some(TRAP_OVERFLOW), "a null handle stays a generic runtime fault");
    assert_eq!(sal_rt_dec_from_f64(f64::NAN), 0);
    let code = take_trap();
    assert_eq!(code, Some(TRAP_CAST));
    assert_eq!(code.and_then(TrapCode::from_u8).map(TrapCode::short_name), Some("cast out of range"));
    assert_eq!(sal_rt_list_get(list, -1), 0);
    assert_eq!(sal_rt_dec_from_f64(f64::NAN), 0);
    assert_eq!(take_trap(), Some(TRAP_BOUNDS), "the first pending runtime error wins");
    assert_eq!(take_trap(), None);
}

#[test]
fn jit_reports_index_out_of_bounds_and_cast_out_of_range() {
    let dir = temp_dir("jit");
    std::fs::write(dir.join("oob.sal"), OOB_SAL).expect("write source");
    let ok = run(&dir, sal(), &["run", "oob.sal", "pickOob", "0"]);
    assert!(ok.status.success(), "{}", text(&ok));
    let oob = text(&run(&dir, sal(), &["run", "oob.sal", "pickOob", "5"]));
    assert!(oob.contains("index out of bounds") && !oob.contains("overflow"), "listGet(xs, 5):\n{oob}");
    let nan = text(&run(&dir, sal(), &["run", "oob.sal", "nanToDec", "0"]));
    assert!(nan.contains("cast out of range") && !nan.contains("overflow"), "NaN as Decimal:\n{nan}");
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

#[test]
fn g_binary_locates_runtime_bounds_and_cast_traps() {
    if find_clang().is_none() {
        eprintln!("skipping -g runtime trap codes: no clang");
        return;
    }
    let dir = temp_dir("g");
    std::fs::write(dir.join("oob.sal"), OOB_SAL).expect("write source");
    let built = run(&dir, sal(), &["build", "--release", "-g", "oob.sal", "-o", "oob.o"]);
    assert!(built.status.success(), "sal build -g:\n{}", text(&built));
    let exe = dir.join("oob.bin");
    link_c_harness(&dir.join("oob.o"), DRIVER_C, &exe).unwrap_or_else(|e| panic!("link: {e}"));
    assert!(run(&dir, &exe, &[]).status.success(), "pickOob(0) must return 1");
    let oob = String::from_utf8_lossy(&run(&dir, &exe, &["oob"]).stderr).into_owned();
    assert_eq!(oob, "pickOob@oob.sal:4:3: index out of bounds\n");
    let nan = String::from_utf8_lossy(&run(&dir, &exe, &["nan"]).stderr).into_owned();
    assert!(nan.starts_with("nanToDec@oob.sal:") && nan.contains("cast") && !nan.contains("overflow"), "{nan}");
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

#[test]
fn native_exports_reserve_exactly_the_shared_c_symbols() {
    if find_clang().is_none() {
        eprintln!("skipping native reserved-symbol parity: no clang");
        return;
    }
    let dir = temp_dir("sym");
    for (name, reserved) in [("salFaultOk", false), ("sal_fault", true), ("sal_fault_code", true), ("memset", true)] {
        let file = format!("{name}.sal");
        std::fs::write(dir.join(&file), format!("function {name}(x: Int) returns Int\n  return x\nend\n")).expect("write source");
        let out = run(&dir, sal(), &["build", "--release", file.as_str(), "-o", "sym.o"]);
        assert_eq!(!out.status.success(), reserved, "{name}:\n{}", text(&out));
        if reserved {
            assert!(text(&out).contains(name), "{name}: the error names the symbol:\n{}", text(&out));
        }
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}
