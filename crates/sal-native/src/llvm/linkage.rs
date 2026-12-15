//! Export policy and recursion stack guard of LLVM-emitted functions.
//!
//! * Compiler-synthesized `__sal_*` / `$` helpers are always `internal`, and no function may
//!   export a reserved C symbol (`memset`, `malloc`, `abort`, `main`, `sal_rt_*`, ...); an
//!   `internal` one is renamed `.sal.fn.<symbol>` by [`super::callable_symbol`] (see
//!   `crate::aot::symbols`).
//! * Functions that can reach themselves through calls get [`FnEmitter::ll_stack_guard`]: the
//!   frame address is compared with a thread-local floor ([`SAL_NATIVE_STACK_BUDGET`] bytes below the
//!   frame of the thread's first guarded call in this object) and falls into the shared
//!   `TRAP_OVERFLOW` trap below it, so deep recursion aborts cleanly instead of overflowing
//!   into a `SIGSEGV`. A floor, unlike a depth counter, keeps self tail calls loop-shaped, and
//!   it needs no runtime library. Non-recursive kernels carry no guard at all.

use super::LlvmError;
use super::func::FnEmitter;
use crate::plan::linkage::{SAL_NATIVE_STACK_BUDGET, reserved_export_error};
use sal_mir::mir::{MirModule, TRAP_OVERFLOW};

/// Thread-local floor word (`0` until the first guarded call on the thread).
const LL_STACK_FLOOR: &str = "@.sal.stack_floor";

// @sace-calls reserved_export_error
/// Refuse to export a reserved C symbol from the module (`is_internal` names the functions
/// that are not exported).
pub(super) fn ll_reject_reserved_exports(mir: &MirModule, is_internal: &dyn Fn(&str) -> bool) -> Result<(), LlvmError> {
    for f in mir.functions.iter().filter(|f| !is_internal(&f.name)) {
        if let Some(message) = reserved_export_error(&f.name) {
            return Err(LlvmError::Emit { function: f.name.clone(), message });
        }
    }
    Ok(())
}

impl FnEmitter<'_> {
    // @sace-calls declare
    // @sace-calls assign
    // @sace-calls label
    // @sace-calls start_block
    // @sace-calls trap_if
    /// Entry check of a recursive function: trap (`TRAP_OVERFLOW`) when its frame is below the
    /// thread's floor, first setting an unset floor to `frame - SAL_NATIVE_STACK_BUDGET`.
    pub(super) fn ll_stack_guard(&mut self) {
        self.st.decls.entry(LL_STACK_FLOOR.to_string()).or_insert_with(|| format!("{LL_STACK_FLOOR} = internal thread_local global i64 0, align 8"));
        self.st.declare("llvm.frameaddress.p0", "ptr", "i32");
        self.st.declare("llvm.threadlocal.address.p0", "ptr", "ptr");
        let frame = self.assign("call ptr @\"llvm.frameaddress.p0\"(i32 0)");
        let sp = self.assign(&format!("ptrtoint ptr {frame} to i64"));
        let slot = self.assign(&format!("call ptr @\"llvm.threadlocal.address.p0\"(ptr {LL_STACK_FLOOR})"));
        let floor = self.assign(&format!("load i64, ptr {slot}, align 8"));
        let unset = self.assign(&format!("icmp eq i64 {floor}, 0"));
        let (from, init, check) = (self.cur.clone(), self.label("stack_floor_init"), self.label("stack_floor_check"));
        self.emit(&format!("br i1 {unset}, label %{init}, label %{check}, !prof !0"));
        self.start_block(&init);
        let fresh = self.assign(&format!("sub i64 {sp}, {SAL_NATIVE_STACK_BUDGET}"));
        self.emit(&format!("store i64 {fresh}, ptr {slot}, align 8"));
        self.emit(&format!("br label %{check}"));
        self.start_block(&check);
        let limit = self.assign(&format!("phi i64 [ {floor}, %{from} ], [ {fresh}, %{init} ]"));
        let below = self.assign(&format!("icmp ult i64 {sp}, {limit}"));
        self.trap_if(&below, TRAP_OVERFLOW);
    }
}

#[cfg(test)]
mod tests {
    use crate::llvm::{LlvmOptLevel, emit_mir_llvm_ir, emit_mir_llvm_ir_for_entries};
    use sal_mir::mir::{MirModule, lower_module_to_mir};

    fn ll_test_mir(src: &str) -> Result<MirModule, String> {
        let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        lower_module_to_mir(&module, None).map_err(|e| e.to_string())
    }

    // @sace-calls ll_test_mir
    #[test]
    fn only_recursive_functions_get_the_stack_guard() -> Result<(), String> {
        let src = "function depth(n: Int) returns Int\n  if n <= 0\n    return 0\n  end\n  return depth(n - 1) + 1\nend\n\
                   function leaf(n: Int) returns Int\n  return n + 1\nend\n";
        let ir = emit_mir_llvm_ir(&ll_test_mir(src)?, LlvmOptLevel::O3).map_err(|e| e.to_string())?;
        // `depth` is exported and called internally: its guard sits in the `.sal.body.depth` twin.
        let body = ir.split("define ").find(|d| d.lines().next().is_some_and(|l| l.contains("@\".sal.body.depth\"("))).unwrap_or_default();
        let leaf = ir.split("define ").find(|d| d.contains("@\"leaf\"(")).and_then(|d| d.split("\n}\n").next()).unwrap_or_default();
        assert!(body.contains("llvm.frameaddress.p0") && body.contains("@.sal.stack_floor"), "{body}");
        assert!(!leaf.contains("stack_floor"), "leaf kernels stay guard-free: {leaf}");
        assert_eq!(ir.matches("call ptr @\"llvm.frameaddress.p0\"(i32 0)").count(), 1, "{ir}");
        assert_eq!(ir.matches("@.sal.stack_floor = internal thread_local global i64 0").count(), 1, "{ir}");
        Ok(())
    }

    // @sace-calls ll_test_mir
    #[test]
    fn reserved_symbols_are_refused_as_exports_and_renamed_when_internal() -> Result<(), String> {
        let src = "function memset(a: Int) returns Int\n  return a + 1\nend\nfunction entry(a: Int) returns Int\n  return memset(a)\nend\n";
        let m = ll_test_mir(src)?;
        let refused = emit_mir_llvm_ir(&m, LlvmOptLevel::O3).err().map(|e| e.to_string()).unwrap_or_default();
        assert!(refused.contains("reserved C symbol `memset`"), "memset must not be exported: {refused:?}");
        let ir = emit_mir_llvm_ir_for_entries(&m, LlvmOptLevel::O3, Some(&["entry"])).map_err(|e| e.to_string())?;
        assert!(ir.contains("define internal") && ir.contains("@\".sal.fn.memset\"("), "{ir}");
        assert!(!ir.contains("@\"memset\"("), "{ir}");
        Ok(())
    }
}
