//! Pins the Cranelift AOT trap codes of checked division: `b == 0` traps `int_divz`
//! (`TRAP_DIV_ZERO`), while signed `MIN / -1` and `MIN % -1` trap `int_ovf` (`TRAP_OVERFLOW`),
//! exactly like `sal_core::numeric::IntWidth::checked_div` / `checked_rem` and Lean
//! `SAL.Numeric.checkedDiv` / `checkedRem`. The JIT shares this lowering; its traps only set
//! the sticky error flag, so the AOT CLIF is where the code is observable.

use super::builtins::BuiltinCache;
use super::driver::{ClifTargetMode, declare_mir, mir_signature};
use super::lower::{LowerEnv, lower_function};
use cranelift_codegen::settings;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::Module as _;
use cranelift_object::{ObjectBuilder, ObjectModule};
use sal_mir::mir::lower_module_to_mir;
use std::collections::BTreeMap;

// @sace-calls declare_mir
// @sace-calls mir_signature
// @sace-calls lower_function
/// Lowers every function of `src` in AOT mode and returns its CLIF text by MIR name.
fn trapcode_aot_clif(src: &str) -> Result<BTreeMap<String, String>, String> {
    let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
    sal_core::check_module(&module).map_err(|e| e.to_string())?;
    let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
    let isa_builder = cranelift_native::builder().map_err(str::to_string)?;
    let isa = isa_builder.finish(settings::Flags::new(settings::builder())).map_err(|e| e.to_string())?;
    let (frontend_config, ptr_ty) = (isa.frontend_config(), isa.pointer_type());
    let builder = ObjectBuilder::new(isa, "sal_trap_codes", cranelift_module::default_libcall_names())
        .map_err(|e| e.to_string())?;
    let mut obj = ObjectModule::new(builder);
    let declared = declare_mir(&mut obj, &mir, ptr_ty, |_| true).map_err(|e| e.to_string())?;
    let callables = crate::plan::linkage::CallableIndex::new(&mir);
    let env = LowerEnv { mir: &mir, callables: &callables, func_ids: &declared.func_ids, ptr_ty, frontend_config, mode: ClifTargetMode::Aot, recursive: &std::collections::BTreeSet::new(), proved: &sal_mir::elide::ProvedNodes::new(), sites: None };
    let mut cache = BuiltinCache::new(ClifTargetMode::Aot.data_linkage());
    let mut fn_ctx = FunctionBuilderContext::new();
    let mut out = BTreeMap::new();
    for f in &mir.functions {
        let mut ctx = obj.make_context();
        ctx.func.signature = mir_signature(obj.make_signature(), &f.params, &f.ret, false, ptr_ty);
        lower_function(&mut ctx.func, &mut fn_ctx, &mut obj, &env, &mut cache, f).map_err(|e| e.to_string())?;
        out.insert(f.name.clone(), ctx.func.display().to_string());
    }
    Ok(out)
}

const TRAPCODE_DIV_SAL: &str = "\
function divI64(a: Int, b: Int) returns Int\n  return a / b\nend\n\
function remI64(a: Int, b: Int) returns Int\n  return a % b\nend\n\
function divI8(a: Int8, b: Int8) returns Int8\n  return a / b\nend\n\
function remI32(a: Int32, b: Int32) returns Int32\n  return a % b\nend\n\
function divU32(a: UInt32, b: UInt32) returns UInt32\n  return a / b\nend\n";

// @sace-calls trapcode_aot_clif
#[test]
fn signed_min_div_neg_one_traps_overflow_and_zero_traps_div_zero() -> Result<(), String> {
    let clif = trapcode_aot_clif(TRAPCODE_DIV_SAL)?;
    for name in ["divI64", "remI64", "divI8", "remI32"] {
        let f = clif.get(name).ok_or_else(|| format!("no CLIF for `{name}`"))?;
        assert!(f.contains("trap int_divz"), "{name}: `b == 0` must trap TRAP_DIV_ZERO:\n{f}");
        assert!(f.contains("trap int_ovf"), "{name}: `MIN / -1` must trap TRAP_OVERFLOW:\n{f}");
    }
    let unsigned = clif.get("divU32").ok_or("no CLIF for `divU32`")?;
    assert!(unsigned.contains("trap int_divz"), "divU32 must still guard `b == 0`:\n{unsigned}");
    assert!(!unsigned.contains("trap int_ovf"), "unsigned division cannot overflow:\n{unsigned}");
    Ok(())
}
