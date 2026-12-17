//! Per-function `SAL-MIR` → WebAssembly 1.0 lowering state: wasm locals for scalar MIR locals,
//! linear-memory stack-frame slots for aggregates, `edit` / aggregate parameters behind `i32`
//! addresses, the shadow-stack prologue / restore, and the frame-scoped `Decimal128` mark.

use super::encode::{CodeBuf, RawFuncBody, SP_GLOBAL_IDX, ValType};
use super::layout::{RetShape, is_mem};
use super::checked::TrapExit;
use super::lower_ctrl::PlaceRef;
use super::numeric::{WasmScalar, emit_narrow_mask, emit_zero_val, scalar_of, wasm_val_type};
use super::{ModCtx, WasmError, entry};
use sal_mir::mir::{MirDecFrame, MirFunction, MirModule, MirPlace, MirType};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};

/// Linear-memory location: a stack-frame offset, an address held in a wasm local plus offset,
/// or an immutable static `rodata` address (always `>= 65_536`).
#[derive(Debug, Clone)]
pub(super) enum MemLoc {
    Frame(u32),
    PtrLocal { idx: u32, offset: u32 },
    Static(u32),
}

impl MemLoc {
        pub fn add_offset(&self, delta: u32) -> Self {
        match *self {
            Self::Frame(off) => Self::Frame(off + delta),
            Self::PtrLocal { idx, offset } => Self::PtrLocal { idx, offset: offset + delta },
            Self::Static(addr) => Self::Static(addr + delta),
        }
    }
}

/// Storage of one `SAL-MIR` local.
#[derive(Debug, Clone)]
pub(super) enum Binding {
    Scalar { idx: u32, scalar: WasmScalar },
    /// `edit` scalar parameter: the wasm local holds the address of the caller's slot.
    EditScalar { addr_local: u32, scalar: WasmScalar },
    Mem { ty: MirType, loc: MemLoc },
}

pub(super) struct WasmEmitter<'a> {
    pub(super) ctx: &'a ModCtx<'a>,
    pub(super) mir: &'a MirModule,
    pub(super) f: &'a MirFunction,
    pub(super) ret: RetShape,
    pub(super) code: CodeBuf,
    pub(super) next_local: u32,
    pub(super) extra_locals: Vec<ValType>,
    pub(super) locals: BTreeMap<String, Binding>,
    pub(super) mutated_locals: BTreeSet<String>,
    pub(super) sret_local: Option<u32>,
    pub(super) frame_ptr: u32,
    pub(super) saved_sp: u32,
    pub(super) used_restore: bool,
    pub(super) frame_used: u32,
    pub(super) dec_mark: Option<u32>,
    pub(super) used_imports: BTreeSet<String>,
    pub(super) scratch_i32: Option<(u32, u32)>,
    pub(super) scratch_i64: Option<(u32, u32, u32)>,
    /// Enclosing loops as `(break block depth, continue block depth)` in `code.depth()` terms.
    pub(super) loop_stack: Vec<(u32, u32)>,
}

/// `(offset, width)` chunks covering `0..byte_len`: 8-byte words, then one 4 / 2 / 1-byte tail each.
fn wasm_span_widths(byte_len: u32) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    let mut off = 0;
    for width in [8, 4, 2, 1] {
        while byte_len - off >= width {
            out.push((off, width));
            off += width;
        }
    }
    out
}

impl WasmEmitter<'_> {
    pub fn fail<T>(&self, msg: impl Into<String>) -> Result<T, WasmError> {
        Err(WasmError::Lower { function: self.f.name.clone(), message: msg.into() })
    }

    pub fn fresh_local(&mut self, ty: ValType) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        self.extra_locals.push(ty);
        idx
    }

    // @sace-calls rt_named_helper
    /// Calls runtime `sym`: the heap helper named after it when a heap family implements it (an
    /// `extern`-declared `sal_rt_bytes_drop`, say), else the host import.
    pub fn call_rt(&mut self, sym: &str) {
        if let Some(helper) = super::heap::rt_named_helper(sym) {
            self.code.call_internal(helper);
            return;
        }
        self.used_imports.insert(sym.to_string());
        self.code.call_import(sym);
    }

    pub fn scratch_i32_pair(&mut self) -> (u32, u32) {
        if let Some(pair) = self.scratch_i32 {
            return pair;
        }
        let pair = (self.fresh_local(ValType::I32), self.fresh_local(ValType::I32));
        self.scratch_i32 = Some(pair);
        pair
    }

    pub fn scratch_i64_triple(&mut self) -> (u32, u32, u32) {
        if let Some(triple) = self.scratch_i64 {
            return triple;
        }
        let triple = (self.fresh_local(ValType::I64), self.fresh_local(ValType::I64), self.fresh_local(ValType::I64));
        self.scratch_i64 = Some(triple);
        triple
    }

    /// Reserves `bytes` of this function's stack frame at an 8-aligned offset (bounded by the
    /// 64 KiB shadow stack).
    pub fn reserve_frame(&mut self, bytes: u32) -> Result<u32, WasmError> {
        let limit = self.ctx.mem_bytes;
        let offset = self.frame_used.checked_next_multiple_of(8);
        let next = offset.and_then(|o| o.checked_add(bytes)).filter(|n| *n <= limit);
        let (Some(offset), Some(next)) = (offset, next) else {
            let kib = limit / 1024;
            return self.fail(format!("stack frame exceeds {kib} KiB WebAssembly stack capacity"));
        };
        self.frame_used = next;
        Ok(offset)
    }

    /// A fresh frame slot sized for one value of `ty`.
    pub fn temp_slot(&mut self, ty: &MirType) -> Result<MemLoc, WasmError> {
        let size = self.mir.size_of(ty);
        Ok(MemLoc::Frame(self.reserve_frame(size)?))
    }

    /// `$leave(saved_sp)`: rewind `$sp` (and release `$top` when this is the outermost frame).
    /// In a module that holds any `Secret`, `$wipe_leave` first zeroes the whole returning frame,
    /// so unnamed secret temporaries (call-result staging, `arraySet` / assignment / return
    /// copies) never outlive it (V2 App 3 B1).
    pub fn restore_stack(&mut self) {
        self.used_restore = true;
        let secrets = !self.mir.scrubs.fns.is_empty() || !self.mir.scrubs.fields.is_empty();
        self.code.local_get(self.saved_sp);
        self.code.call_defined(self.ctx.helper_base + if secrets { entry::WIPE_LEAVE } else { entry::LEAVE });
    }

    /// The cleanup every trap in this function runs before `unreachable` (`$trap_wipe` zeroes
    /// the live frames and rewinds `$sp` itself).
    pub fn trap_exit(&mut self) -> TrapExit {
        if self.dec_mark.is_some() {
            self.used_imports.insert("sal_rt_dec_release_from".to_string());
        }
        TrapExit { dec_mark: self.dec_mark, wipe_fn: self.ctx.helper_base + entry::TRAP_WIPE }
    }

        /// Pushes the base address of `loc` and returns the static offset to add to it.
    pub fn push_loc_base(&mut self, loc: &MemLoc, slot_off: u32) -> u32 {
        match *loc {
            MemLoc::PtrLocal { idx, offset } => {
                self.code.local_get(idx);
                offset + slot_off
            }
            MemLoc::Frame(base_off) => {
                self.code.local_get(self.frame_ptr);
                base_off + slot_off
            }
            MemLoc::Static(addr) => {
                self.code.i32_const(0);
                addr + slot_off
            }
        }
    }

        /// Pushes the full `i32` address of `loc`.
    pub fn push_mem_addr(&mut self, loc: &MemLoc) {
        if let MemLoc::Static(addr) = *loc {
            self.code.i32_const(addr.cast_signed());
            return;
        }
        let off = self.push_loc_base(loc, 0);
        if 0 < off {
            self.code.i32_const(off.cast_signed());
            self.code.op(0x6A);
        }
    }

    // @sace-calls wasm_span_widths
    // @sace-calls wasm_load_mem
    // @sace-calls wasm_store_mem
        /// Copies exactly `byte_len` bytes (counted 8-byte loop past 64 bytes, then 8/4/2/1-byte spans).
    pub fn copy_bytes(&mut self, src: &MemLoc, dst: &MemLoc, byte_len: u32) {
        let tail_start = if byte_len > 64 {
            let bulk = byte_len & !7;
            let s = self.fresh_local(ValType::I32);
            let d = self.fresh_local(ValType::I32);
            let end = self.fresh_local(ValType::I32);
            self.push_mem_addr(src);
            self.code.local_set(s);
            self.push_mem_addr(dst);
            self.code.local_set(d);
            self.code.local_get(d);
            self.code.i32_const(bulk.cast_signed());
            self.code.op(0x6A);
            self.code.local_set(end);
            self.code.block_void();
            self.code.loop_void();
            self.code.local_get(d);
            self.code.local_get(end);
            self.code.op(0x4F); // i32.ge_u
            self.code.br_if(1);
            self.code.local_get(d);
            self.code.local_get(s);
            self.code.load_val(ValType::I64, 0);
            self.code.store_val(ValType::I64, 0);
            self.code.local_get(s);
            self.code.i32_const(8);
            self.code.op(0x6A);
            self.code.local_set(s);
            self.code.local_get(d);
            self.code.i32_const(8);
            self.code.op(0x6A);
            self.code.local_set(d);
            self.code.br(0);
            self.code.end();
            self.code.end();
            bulk
        } else {
            0
        };
        for (off, width) in wasm_span_widths(byte_len - tail_start) {
            let at = tail_start + off;
            let dst_off = self.push_loc_base(dst, at);
            let src_off = self.push_loc_base(src, at);
            self.code.wasm_load_mem(ValType::I64, width, src_off);
            self.code.wasm_store_mem(ValType::I64, width, dst_off);
        }
    }

    // @sace-calls wasm_span_widths
    // @sace-calls wasm_store_mem
    /// Zeroes exactly `byte_len` bytes (8-byte words, then 4 / 2 / 1-byte tails).
    pub fn zero_bytes(&mut self, dst: &MemLoc, byte_len: u32) {
        for (off, width) in wasm_span_widths(byte_len) {
            let dst_off = self.push_loc_base(dst, off);
            self.code.i64_const(0);
            self.code.wasm_store_mem(ValType::I64, width, dst_off);
        }
    }

    // @sace-calls drop_scrub
    // @sace-calls calls_runtime
    // @sace-calls heap_runtime_scrubs
    // @sace-calls place_ref
    // @sace-calls emit_zero_val
    // @sace-calls zero_bytes
    /// Secret `Drop` (SAL 1.1.4 §1.6): zero every secret byte range of a linear-memory value, or
    /// clear a scalar's wasm local (engine-held, like register residue). Secret handle buffers
    /// are marked through their heap helper first; `Own` boxes fail closed instead of going
    /// unscrubbed.
    pub fn wasm_scrub(&mut self, place: &MirPlace) -> Result<(), WasmError> {
        let Some(plan) = sal_mir::mir::secret_scrub::drop_scrub(self.mir, &self.f.name, place) else {
            return Ok(());
        };
        if plan.calls_runtime() {
            self.heap_runtime_scrubs(place, &plan.ops)?;
        }
        match self.place_ref(place)? {
            PlaceRef::Local { idx, scalar } => {
                emit_zero_val(&mut self.code, wasm_val_type(scalar));
                self.code.local_set(idx);
            }
            PlaceRef::Mem { loc, .. } => {
                for op in &plan.ops {
                    if let sal_mir::mir::secret_scrub::ScrubOp::VolatileZero { offset, bytes, .. } = op {
                        self.zero_bytes(&loc.add_offset(*offset), *bytes);
                    }
                }
            }
        }
        Ok(())
    }

    // @sace-calls temp_slot
    // @sace-calls copy_bytes
    /// Binds every parameter: scalars stay in their wasm local (narrow integers and booleans
    /// re-canonicalised), `edit` scalars and aggregates are addresses, and owned (`take`)
    /// aggregates get a frame copy.
    fn bind_params(&mut self) -> Result<(), WasmError> {
        let f = self.f;
        for (idx, p) in (0u32..).zip(&f.params) {
            let binding = if is_mem(&p.ty) {
                let incoming = MemLoc::PtrLocal { idx, offset: 0 };
                let loc = if p.mode == ParamMode::Take {
                    let slot = self.temp_slot(&p.ty)?;
                    self.copy_bytes(&incoming, &slot, self.mir.size_of(&p.ty));
                    slot
                } else {
                    incoming
                };
                Binding::Mem { ty: p.ty.clone(), loc }
            } else {
                let Some(scalar) = scalar_of(&p.ty) else {
                    return self.fail(format!("unsupported WASM parameter `{}`", p.name));
                };
                if p.mode == ParamMode::Edit {
                    Binding::EditScalar { addr_local: idx, scalar }
                } else {
                    match scalar {
                        WasmScalar::Int(w) if w.bit_width() < 32 => {
                            self.code.local_get(idx);
                            emit_narrow_mask(&mut self.code, w);
                            self.code.local_set(idx);
                        }
                        WasmScalar::Bool => {
                            self.code.local_get(idx);
                            self.code.i64_const(0);
                            self.code.op(0x52); // i64.ne
                            self.code.op(0xAD); // i64.extend_i32_u
                            self.code.local_set(idx);
                        }
                        _ => {}
                    }
                    Binding::Scalar { idx, scalar }
                }
            };
            self.locals.insert(p.name.clone(), binding);
        }
        Ok(())
    }

    /// Prepends the shadow-stack / `Decimal128` mark prologue and packs the declared locals.
    fn finish(mut self) -> Result<(RawFuncBody, BTreeSet<String>), WasmError> {
        let mut prologue = CodeBuf::new();
        if 0 < self.frame_used {
            let frame_size = (self.frame_used + 15) & !15;
            if self.ctx.mem_bytes < frame_size {
                let kib = self.ctx.mem_bytes / 1024;
                return self.fail(format!("stack frame exceeds {kib} KiB WebAssembly stack capacity"));
            }
            prologue.global_get(SP_GLOBAL_IDX);
            prologue.local_set(self.saved_sp);
            // Shadow stack exhausted: wipe the live frames and trap before `$sp` would wrap
            // below address 0.
            prologue.local_get(self.saved_sp);
            prologue.i32_const(frame_size.cast_signed());
            prologue.op(0x49);
            prologue.if_void();
            prologue.call_defined(self.ctx.helper_base + entry::TRAP_WIPE);
            prologue.unreachable();
            prologue.end();
            prologue.local_get(self.saved_sp);
            prologue.i32_const(frame_size.cast_signed());
            prologue.op(0x6B);
            prologue.local_set(self.frame_ptr);
            prologue.local_get(self.frame_ptr);
            prologue.global_set(SP_GLOBAL_IDX);
            prologue.local_get(self.saved_sp);
            prologue.call_defined(self.ctx.helper_base + entry::ENTER);
        } else if self.used_restore {
            prologue.global_get(SP_GLOBAL_IDX);
            prologue.local_set(self.saved_sp);
        }
        if let Some(mark) = self.dec_mark {
            self.used_imports.insert("sal_rt_dec_mark".to_string());
            prologue.call_import("sal_rt_dec_mark");
            prologue.local_set(mark);
        }
        self.code.prepend(prologue);
        let mut locals: Vec<(u32, ValType)> = Vec::new();
        for ty in self.extra_locals {
            match locals.last_mut() {
                Some(last) if last.1 == ty => last.0 += 1,
                _ => locals.push((1, ty)),
            }
        }
        Ok((RawFuncBody { locals, code: self.code }, self.used_imports))
    }
}

// @sace-calls bind_params
// @sace-calls emit_block
// @sace-calls emit_fallthrough
// @sace-calls finish
// @sace-calls mutated_locals
/// Lower one `SAL-MIR` function into an unresolved WebAssembly 1.0 [`RawFuncBody`].
pub fn lower_wasm_function<'a>(
    ctx: &'a ModCtx<'a>,
    f: &'a MirFunction,
    ret: RetShape,
) -> Result<(RawFuncBody, BTreeSet<String>), WasmError> {
    let param_count = u32::try_from(f.params.len()).unwrap_or(u32::MAX);
    let has_sret = ret == RetShape::Sret;
    let mut emitter = WasmEmitter {
        ctx,
        mir: ctx.mir,
        f,
        ret,
        code: CodeBuf::new(),
        next_local: param_count + u32::from(has_sret),
        extra_locals: Vec::new(),
        locals: BTreeMap::new(),
        mutated_locals: super::rodata::mutated_locals(&f.body),
        sret_local: has_sret.then_some(param_count),
        frame_ptr: 0,
        saved_sp: 0,
        used_restore: false,
        frame_used: 0,
        dec_mark: None,
        used_imports: BTreeSet::new(),
        scratch_i32: None,
        scratch_i64: None,
        loop_stack: Vec::new(),
    };
    emitter.saved_sp = emitter.fresh_local(ValType::I32);
    emitter.frame_ptr = emitter.fresh_local(ValType::I32);
    if f.dec_frame != MirDecFrame::Skip {
        emitter.dec_mark = Some(emitter.fresh_local(ValType::I64));
    }
    emitter.bind_params()?;
    emitter.emit_block(&f.body)?;
    emitter.emit_fallthrough()?;
    emitter.finish()
}
