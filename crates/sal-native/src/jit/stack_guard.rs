//! Recursion stack guard of the Cranelift JIT and AOT backends (the LLVM twin is
//! `llvm/linkage.rs`).
//!
//! Only functions that can reach themselves through calls (see
//! [`crate::llvm::inline::mir_recursive_fns`]) are guarded, so leaf kernels stay
//! zero-overhead. On entry a guarded function compares its stack pointer with a per-thread
//! floor, [`SAL_STACK_BUDGET`] (native objects: [`SAL_NATIVE_STACK_BUDGET`]) bytes below the
//! stack pointer of the thread's first guarded call, and traps with `TRAP_OVERFLOW` below it: `sal test` reports the failing test and
//! keeps running, and an AOT binary stops on a clean trap instead of a `SIGSEGV`. A floor
//! (unlike a depth counter) leaves tail calls free to run in constant stack.
//!
//! * JIT: [`__sal_rt_stack_guard`] keeps the floor in a Rust thread-local (the Cranelift JIT
//!   has no TLS data).
//! * AOT: an object-local thread-local word [`AOT_STACK_FLOOR`] and `get_stack_pointer`, so
//!   a recursive pure function still links without `libsal_rt.a`.

use super::JitError;
use super::driver::ClifTargetMode;
use super::lower::FnLowerer;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, types};
use cranelift_module::{DataDescription, FuncOrDataId, Linkage, Module as ClifModule};
use sal_mir::mir::TRAP_OVERFLOW;
use std::cell::Cell;

/// Stack bytes SAL recursion may use below the first guarded frame of a thread: half of the
/// smallest common thread stack (Rust's 2 MiB spawned threads), so the floor always lies
/// inside the stack whatever ran before the first guarded call.
pub(crate) const SAL_STACK_BUDGET: i64 = 1 << 20;

/// [`SAL_STACK_BUDGET`] of AOT/LLVM objects, which run on a host's (8 MiB) main thread: half
/// of it, so 10k-deep `Own` list recursion still fits.
pub(crate) const SAL_NATIVE_STACK_BUDGET: i64 = 4 << 20;

/// Thread-local floor word of a Cranelift AOT object (`0` until the first guarded call).
const AOT_STACK_FLOOR: &str = ".sal.stack_floor";

thread_local! {
    static STACK_FLOOR: Cell<usize> = const { Cell::new(0) };
}

/// `1` if the calling thread's stack pointer is below its SAL recursion floor (set on the
/// thread's first call, [`SAL_STACK_BUDGET`] bytes below it), else `0`. Called by JIT code
/// on entry to every recursive function; also linked into `libsal_rt.a`.
#[unsafe(no_mangle)]
pub extern "C" fn __sal_rt_stack_guard() -> i64 {
    let marker = 0_u8;
    let sp = std::ptr::from_ref(std::hint::black_box(&marker)).addr();
    let budget = usize::try_from(SAL_STACK_BUDGET).unwrap_or(usize::MAX);
    STACK_FLOOR
        .try_with(|floor| {
            if floor.get() == 0 {
                floor.set(sp.saturating_sub(budget).max(1));
            }
            i64::from(sp < floor.get())
        })
        .unwrap_or(0)
}

/// Zero-initialize the thread-local floor word of an AOT object whose functions use it.
pub(crate) fn define_aot_stack_floor<M: ClifModule>(module: &mut M) -> Result<(), JitError> {
    let Some(FuncOrDataId::Data(id)) = module.get_name(AOT_STACK_FLOOR) else { return Ok(()) };
    let mut desc = DataDescription::new();
    desc.define_zeroinit(8);
    module.define_data(id, &desc).map_err(|e| JitError::Module(format!("define `{AOT_STACK_FLOOR}`: {e}")))
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls trap_if
    // @sace-calls lower_err
    // @sace-calls clif_aot_below_floor
    /// Trap (`TRAP_OVERFLOW`) when this recursive function's frame is below the thread's floor.
    pub fn clif_stack_guard(&mut self) -> Result<(), JitError> {
        let low = match self.env.mode {
            ClifTargetMode::Jit => {
                let id = self.cache.import(self.module, "__sal_rt_stack_guard", &[], types::I64).map_err(|m| self.lower_err(m))?;
                let fref = self.module.declare_func_in_func(id, self.b.func);
                let call = self.b.ins().call(fref, &[]);
                let Some(&flag) = self.b.inst_results(call).first() else {
                    return Err(self.lower_err("`__sal_rt_stack_guard` returned no value".to_string()));
                };
                flag
            }
            ClifTargetMode::Aot => self.clif_aot_below_floor()?,
        };
        self.trap_if(low, TRAP_OVERFLOW);
        Ok(())
    }

    /// AOT: `sp < floor`, first setting an unset (`0`) floor to `sp - SAL_NATIVE_STACK_BUDGET`.
    fn clif_aot_below_floor(&mut self) -> Result<cranelift_codegen::ir::Value, JitError> {
        let ptr_ty = self.env.ptr_ty;
        let data = self.module.declare_data(AOT_STACK_FLOOR, Linkage::Local, true, true).map_err(|e| self.lower_err(format!("declare `{AOT_STACK_FLOOR}`: {e}")))?;
        let gv = self.module.declare_data_in_func(data, self.b.func);
        let slot = self.b.ins().tls_value(ptr_ty, gv);
        let sp = self.b.ins().get_stack_pointer(ptr_ty);
        let floor_var = self.b.declare_var(ptr_ty);
        let floor = self.b.ins().load(ptr_ty, MemFlagsData::trusted(), slot, 0);
        self.b.def_var(floor_var, floor);
        let unset = self.b.ins().icmp_imm_s(IntCC::Equal, floor, 0);
        let (init, check) = (self.b.create_block(), self.b.create_block());
        self.b.ins().brif(unset, init, &[], check, &[]);
        self.b.switch_to_block(init);
        let fresh = self.b.ins().iadd_imm_s(sp, -SAL_NATIVE_STACK_BUDGET);
        self.b.ins().store(MemFlagsData::trusted(), fresh, slot, 0);
        self.b.def_var(floor_var, fresh);
        self.b.ins().jump(check, &[]);
        self.b.switch_to_block(check);
        let floor = self.b.use_var(floor_var);
        Ok(self.b.ins().icmp(IntCC::UnsignedLessThan, sp, floor))
    }
}
