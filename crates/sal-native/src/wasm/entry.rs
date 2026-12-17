//! Export-boundary code for WebAssembly 1.0: the shadow-stack frame helpers every module defines
//! right after its SAL functions, and the checked export wrappers driven by the shared
//! [`crate::plan::entry::EntryGuardPlan`] (the `llvm/slice_entry.rs` contract).
//!
//! Frame ownership: global `$top` holds the incoming `$sp` of the outermost live SAL frame (0
//! when idle). `$enter` records it, `$leave` clears it when that frame returns, and both a SAL
//! trap (`$trap_wipe`) and a loader-caught exception (`__sal_sp_set`) zero `[$sp, $top)` (every
//! live SAL frame, `Secret<T>` bytes included) before the host can read `memory`, then rewind
//! `$sp`. Host buffers above `$top` are never touched. A host import that re-enters SAL and
//! swallows the inner trap finds the outer frames zeroed (fail-secure, not fail-open). In a heap
//! module that holds a `Secret`, `$trap_wipe` first zeroes every secret-marked heap buffer
//! (`__sal_heap_scrub_secrets`), which no frame wipe reaches.

use super::encode::{CodeBuf, FuncType, RawFuncBody, SP_GLOBAL_IDX, TOP_GLOBAL_IDX, ValType, intern_func_type};
use super::layout::RetShape;
use crate::plan::entry::{EntryAddr, EntrySpan, EntryTarget, entry_guard_plan, entry_needs_checks};
use sal_mir::mir::{MirFunction, MirModule};

/// Frame helper offsets from `ModCtx::helper_base` (in definition order).
pub(crate) const SP_GET: u32 = 0;

pub(crate) const SP_SET: u32 = 1;
pub(crate) const LEAVE: u32 = 2;
pub(crate) const ENTER: u32 = 3;
pub(crate) const TRAP_WIPE: u32 = 4;

/// `$wipe_leave(saved)`: zero the returning frame `[$sp, saved)` 8 bytes at a time (frames are
/// whole 16-byte multiples), then `$leave(saved)`. Functions of modules that hold a `Secret`
/// return through it, so no unnamed stack temporary outlives its frame (V2 App 3 B1).
pub(crate) const WIPE_LEAVE: u32 = 5;

/// Zero `[$sp, $top)` byte by byte while `$top != 0`, optionally rewind `$sp = $top`, and clear
/// `$top = 0`. Shared by `__sal_sp_set` and the `$fail` exit of checked export wrappers.
fn emit_wipe_live_frames(c: &mut CodeBuf, cursor: u32, rewind_to_top: bool) {
    c.global_get(TOP_GLOBAL_IDX);
    c.if_void();
    c.global_get(SP_GLOBAL_IDX);
    c.local_set(cursor);
    c.block_void();
    c.loop_void();
    c.local_get(cursor);
    c.global_get(TOP_GLOBAL_IDX);
    c.op(0x4F); // i32.ge_u
    c.br_if(1);
    c.local_get(cursor);
    c.i32_const(0);
    c.wasm_store_mem(ValType::I32, 1, 0);
    c.local_get(cursor);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(cursor);
    c.br(0);
    c.end();
    c.end();
    if rewind_to_top {
        c.global_get(TOP_GLOBAL_IDX);
        c.global_set(SP_GLOBAL_IDX);
    }
    c.i32_const(0);
    c.global_set(TOP_GLOBAL_IDX);
    c.end();
}

// @sace-calls emit_wipe_live_frames
// @sace-calls wipe_leave_body
/// `(type index, body)` of `__sal_sp_get`, `__sal_sp_set`, `$leave`, `$enter`, `$trap_wipe`,
/// `$wipe_leave`; `scrub_heap` makes `$trap_wipe` call the heap's secret scrub first.
pub(crate) fn frame_helpers(types: &mut Vec<FuncType>, base: u32, scrub_heap: bool) -> Vec<(u32, RawFuncBody)> {
    let t_get = intern_func_type(types, FuncType { params: Vec::new(), results: vec![ValType::I32] });
    let t_arg = intern_func_type(types, FuncType { params: vec![ValType::I32], results: Vec::new() });
    let t_void = intern_func_type(types, FuncType { params: Vec::new(), results: Vec::new() });
    let mut get = CodeBuf::new();
    get.global_get(SP_GLOBAL_IDX);
    let mut set = CodeBuf::new();
    emit_wipe_live_frames(&mut set, 1, false);
    set.local_get(0);
    set.global_set(SP_GLOBAL_IDX);
    let mut leave = CodeBuf::new();
    leave.global_get(TOP_GLOBAL_IDX);
    leave.local_get(0);
    leave.op(0x46);
    leave.if_void();
    leave.i32_const(0);
    leave.global_set(TOP_GLOBAL_IDX);
    leave.end();
    leave.local_get(0);
    leave.global_set(SP_GLOBAL_IDX);
    let mut enter = CodeBuf::new();
    enter.global_get(TOP_GLOBAL_IDX);
    enter.op(0x45);
    enter.if_void();
    enter.local_get(0);
    enter.global_set(TOP_GLOBAL_IDX);
    enter.end();
    let mut wipe = CodeBuf::new();
    if scrub_heap {
        wipe.call_internal(super::heap::heap_release::HEAP_SCRUB_SECRETS);
    }
    wipe.global_get(TOP_GLOBAL_IDX);
    wipe.if_void();
    wipe.global_get(TOP_GLOBAL_IDX);
    wipe.call_defined(base + SP_SET);
    wipe.end();
    let raw = |code: CodeBuf, locals: Vec<(u32, ValType)>| RawFuncBody { locals, code };
    vec![
        (t_get, raw(get, Vec::new())),
        (t_arg, raw(set, vec![(1, ValType::I32)])),
        (t_arg, raw(leave, Vec::new())),
        (t_arg, raw(enter, Vec::new())),
        (t_void, raw(wipe, Vec::new())),
        (t_arg, raw(wipe_leave_body(base), vec![(1, ValType::I32)])),
    ]
}

/// Body of [`WIPE_LEAVE`] (param 0 = the frame's saved `$sp`, local 1 = cursor).
fn wipe_leave_body(base: u32) -> CodeBuf {
    let mut c = CodeBuf::new();
    c.global_get(SP_GLOBAL_IDX);
    c.local_set(1);
    c.block_void();
    c.loop_void();
    c.local_get(1);
    c.local_get(0);
    c.op(0x4F); // i32.ge_u
    c.br_if(1);
    c.local_get(1);
    c.i64_const(0);
    c.wasm_store_mem(ValType::I64, 8, 0);
    c.local_get(1);
    c.i32_const(8);
    c.op(0x6A);
    c.local_set(1);
    c.br(0);
    c.end();
    c.end();
    c.local_get(0);
    c.call_defined(base + LEAVE);
    c
}

// @sace-calls entry_needs_checks
/// LLVM's `checked` rule: a writable by-address argument among two or more spans, or any slice;
/// when static `rodata` is present, any export with a writable span (`edit` parameter or `sret`)
/// also needs a wrapper so `EntryGuard` enforces `addr + size <= stack_bytes`.
pub(crate) fn needs_entry_checks(f: &MirFunction, ret: &RetShape, has_rodata: bool) -> bool {
    let sret = *ret == RetShape::Sret;
    if entry_needs_checks(f, EntryTarget::Wasm { sret }) {
        return true;
    }
    has_rodata && (sret || f.params.iter().any(|p| p.mode == sal_core::ast::ParamMode::Edit))
}

/// One host-supplied byte range: `i64` locals `[start, end)` and an optional `i32` non-empty
/// flag local (`None` = fixed object, never empty).
struct WasmSpan {
    start: u32,
    end: u32,
    nonempty: Option<u32>,
}

struct EntryGuard {
    code: CodeBuf,
    next_local: u32,
    locals: Vec<(u32, ValType)>,
    /// `code.depth()` inside the `$fail` block every rejected check branches to.
    fail_depth: u32,
    /// Linear-memory bytes available below `rodata` (`stack_bytes`).
    mem_bytes: i64,
}

impl EntryGuard {
    fn fresh(&mut self, ty: ValType) -> u32 {
        let idx = self.next_local;
        self.next_local += 1;
        match self.locals.last_mut() {
            Some(last) if last.1 == ty => last.0 += 1,
            _ => self.locals.push((1, ty)),
        }
        idx
    }

    /// Branch to the `$fail` exit (wipe, then `unreachable`) when the `i32` on top of the stack
    /// is non-zero.
    fn trap_if(&mut self) {
        self.code.br_if(self.code.depth().saturating_sub(self.fail_depth));
    }

    // @sace-calls fresh
    // @sace-calls trap_if
    /// A fixed object of `size` bytes at address parameter `param` must fit linear memory.
    /// Address 0 is ordinary linear memory here (no segfault), so unlike native code it is valid.
    fn fixed(&mut self, param: u32, size: u32) -> WasmSpan {
        let (start, end) = (self.fresh(ValType::I64), self.fresh(ValType::I64));
        self.code.local_get(param);
        self.code.op(0xAD); // i64.extend_i32_u
        self.code.local_set(start);
        self.code.local_get(start);
        self.code.i64_const(self.mem_bytes - i64::from(size));
        self.code.op(0x56); // i64.gt_u
        self.trap_if();
        self.code.local_get(start);
        self.code.i64_const(i64::from(size));
        self.code.op(0x7C);
        self.code.local_set(end);
        WasmSpan { start, end, nonempty: None }
    }

    // @sace-calls fresh
    // @sace-calls trap_if
    /// The `{ base, len, list }` view at `param`: no `List` handle, `len` in `0..=MEM / stride`,
    /// no NULL base with a non-zero length, and `base + len * stride` inside linear memory.
    fn slice(&mut self, param: u32, stride: u32) -> WasmSpan {
        let (base, len, bytes, end) = (self.fresh(ValType::I64), self.fresh(ValType::I64), self.fresh(ValType::I64), self.fresh(ValType::I64));
        let nonempty = self.fresh(ValType::I32);
        self.code.local_get(param);
        self.code.load_val(ValType::I64, 16);
        self.code.i64_const(0);
        self.code.op(0x52); // i64.ne
        self.trap_if();
        for (local, word) in [(base, 0), (len, 8)] {
            self.code.local_get(param);
            self.code.load_val(ValType::I64, word);
            self.code.local_set(local);
        }
        self.code.local_get(len);
        self.code.i64_const(self.mem_bytes / i64::from(stride.max(1)));
        self.code.op(0x56);
        self.trap_if();
        self.code.local_get(len);
        self.code.i64_const(0);
        self.code.op(0x52);
        self.code.local_set(nonempty);
        self.code.local_get(nonempty);
        self.code.local_get(base);
        self.code.op(0x50); // i64.eqz
        self.code.op(0x71); // i32.and
        self.trap_if();
        self.code.local_get(len);
        self.code.i64_const(i64::from(stride));
        self.code.op(0x7E);
        self.code.local_set(bytes);
        self.code.local_get(base);
        self.code.i64_const(self.mem_bytes);
        self.code.local_get(bytes);
        self.code.op(0x7D);
        self.code.op(0x56);
        self.trap_if();
        self.code.local_get(base);
        self.code.local_get(bytes);
        self.code.op(0x7C);
        self.code.local_set(end);
        WasmSpan { start: base, end, nonempty: Some(nonempty) }
    }

    // @sace-calls trap_if
    /// Traps when two non-empty spans intersect.
    fn reject_overlap(&mut self, a: &WasmSpan, b: &WasmSpan) {
        for (lo, hi) in [(a.start, b.end), (b.start, a.end)] {
            self.code.local_get(lo);
            self.code.local_get(hi);
            self.code.op(0x54); // i64.lt_u
        }
        self.code.op(0x71);
        for flag in [a.nonempty, b.nonempty].into_iter().flatten() {
            self.code.local_get(flag);
            self.code.op(0x71);
        }
        self.trap_if();
    }
}

// @sace-calls entry_guard_plan
// @sace-calls fixed
// @sace-calls slice
// @sace-calls reject_overlap
// @sace-calls fresh
// @sace-calls emit_wipe_live_frames
/// The exported twin of `f` (defined index `body`): validate every host view, reject any
/// overlap involving a writable span, then tail into the MVS body with the same arguments.
pub(crate) fn entry_wrapper(mir: &MirModule, f: &MirFunction, body: u32, ret: &RetShape, mem_bytes: u32) -> RawFuncBody {
    let sret = *ret == RetShape::Sret;
    let arg_count = u32::try_from(f.params.len()).unwrap_or(u32::MAX) + u32::from(sret);
    let plan = entry_guard_plan(mir, f, EntryTarget::Wasm { sret });
    let mut g = EntryGuard { code: CodeBuf::new(), next_local: arg_count, locals: Vec::new(), fail_depth: 0, mem_bytes: i64::from(mem_bytes) };
    g.code.block_void();
    g.code.block_void();
    g.fail_depth = g.code.depth();
    let mut spans = Vec::with_capacity(plan.spans.len());
    for spec in &plan.spans {
        let span = match *spec {
            EntrySpan::Fixed { at: EntryAddr::Param(i), size, .. } => g.fixed(u32::try_from(i).unwrap_or(u32::MAX), size),
            EntrySpan::Fixed { at: EntryAddr::Sret, size, .. } => g.fixed(arg_count - 1, size),
            EntrySpan::Slice { param, stride, .. } => g.slice(u32::try_from(param).unwrap_or(u32::MAX), stride),
        };
        spans.push(span);
    }
    for &(i, j) in &plan.overlaps {
        if let (Some(a), Some(b)) = (spans.get(i), spans.get(j)) {
            g.reject_overlap(a, b);
        }
    }
    g.code.br(1);
    g.code.end();
    let cursor = g.fresh(ValType::I32);
    emit_wipe_live_frames(&mut g.code, cursor, true);
    g.code.unreachable();
    g.code.end();
    for idx in 0..arg_count {
        g.code.local_get(idx);
    }
    g.code.call_defined(body);
    RawFuncBody { locals: g.locals, code: g.code }
}
