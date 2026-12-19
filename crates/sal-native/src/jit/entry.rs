//! Native `test` runner used by `sal test`: every `test` item is lowered by
//! [`sal_mir::mir::lower_test_fns_to_mir`] as a zero-parameter `Unit` function (after namespace
//! resolution and monomorphization, tree-shaken to the tests and their callees) and executed
//! through the Cranelift JIT.

use super::driver::mir_error;
use super::{JitBuildState, JitError};
use sal_mir::mir::{MIR_TEST_FN_PREFIX, lower_test_fns_to_mir};
use sal_core::ast::Module;
use std::time::Instant;

/// `(qualified test name, Ok(()) | Err(failure message))` for every `test` item, in order.
pub type TestOutcomes = Vec<(String, Result<(), String>)>;

// @sace-calls call_i64
/// Compile every `test` item as a zero-parameter `Unit` function and run each one through the
/// Cranelift JIT in declaration order, returning `(qualified test name, outcome)` pairs.
/// A failing `assert` / `assertEq` or any runtime trap yields `Err(message)` for that test only.
// @sace-calls lower_test_fns_to_mir
// @sace-calls mir_error
pub fn run_module_tests_native(sal_mod: &Module) -> Result<TestOutcomes, JitError> {
    let start = Instant::now();
    let sal_mod = sal_core::resolve_module_for_target_cow(sal_mod, sal_core::TargetId::Native);
    let (mir, names) = lower_test_fns_to_mir(&sal_mod).map_err(mir_error)?;
    let compiled = JitBuildState::prepare(mir)?.finish(start)?;
    Ok(names
        .into_iter()
        .enumerate()
        .map(|(idx, name)| {
            crate::runtime::reset_runtime_state();
            let outcome = compiled
                .call_i64(&format!("{MIR_TEST_FN_PREFIX}{idx}"), &[])
                .map(|_| ())
                .map_err(|e| format!("test `{name}` failed: {e}"));
            (name, outcome)
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::super::builtins::BuiltinCache;
    use super::super::driver::{ClifTargetMode, declare_mir, mir_signature};
    use super::super::lower::{LowerEnv, lower_function};
    use super::super::*;
    use sal_mir::mir::lower_module_to_mir;
    use cranelift_codegen::binemit::Reloc;
    use cranelift_module::Module as ClifModule;
    use cranelift_frontend::FunctionBuilderContext;
    use sal_core::{check_module, parse_module};

    // @sace-calls compile_module_native
    #[test]
    fn jit_literals_use_long_range_relocations() -> Result<(), String> {
        let src = "function entry() returns Int\n  effects none\ndo\n  let d: Decimal = 0.125\n  let s = \"hello-reloc\"\n  return stringLength(s) + decimalMantissa(d)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;

        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let mut state = JitBuildState::prepare(mir).map_err(|e| e.to_string())?;
        assert!(!state.jit_module.isa().flags().use_colocated_libcalls(), "colocated libcalls must be disabled");
        if cfg!(target_arch = "x86_64") {
            assert!(state.jit_module.isa().flags().is_pic(), "x86_64 JIT must enable PIC");
        }
        let declared = declare_mir(&mut state.jit_module, &state.mir, state.ptr_ty, |_| true).map_err(|e| e.to_string())?;
        let callables = crate::plan::linkage::CallableIndex::new(&state.mir);
        let env = LowerEnv {
            mir: &state.mir, callables: &callables, func_ids: &declared.func_ids, ptr_ty: state.ptr_ty,
            frontend_config: state.frontend_config, mode: ClifTargetMode::Jit,
            recursive: &std::collections::BTreeSet::new(), proved: &sal_mir::elide::ProvedNodes::new(), sites: None,
        };
        let mut cache = BuiltinCache::new(ClifTargetMode::Jit.data_linkage());
        let mut ctx = state.jit_module.make_context();
        let mut fn_ctx = FunctionBuilderContext::new();
        for f in &state.mir.functions {
            ctx.func.signature = mir_signature(state.jit_module.make_signature(), &f.params, &f.ret, false, state.ptr_ty);
            lower_function(&mut ctx.func, &mut fn_ctx, &mut state.jit_module, &env, &mut cache, f).map_err(|e| e.to_string())?;
            let compiled = ctx.compile(state.jit_module.isa(), &mut cranelift_codegen::control::ControlPlane::default()).map_err(|e| format!("{e:?}"))?;
            for reloc in compiled.buffer.relocs() {
                assert!(
                    !matches!(reloc.kind, Reloc::X86PCRel4 | Reloc::Aarch64AdrPrelPgHi21),
                    "short-range reloc {:?} panics with TryFromIntError when >2 GiB apart",
                    reloc.kind
                );
            }
            state.jit_module.clear_context(&mut ctx);
        }
        let compiled = compile_module_native(&module).map_err(|e| e.to_string())?;
        assert_eq!(compiled.call_i64("entry", &[]).map_err(|e| e.to_string())?, 136);
        Ok(())
    }
}
