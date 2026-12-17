//! Per-function LLVM IR emission: entry allocas, structured control flow, `Match` dispatch,
//! returns through `sret` (or, for small plain aggregates of `internal` helpers, through a
//! zeroed 8- / 16-byte entry slot loaded lane by lane into an SSA return value), shared trap blocks, and
//! frame-scoped `Decimal128` release. Scalars are loaded / stored in their in-memory width
//! (a `Bool` is one byte, zero-extended to its `i64` value).

use super::range::{IntRange, RangeCx, RangeEnv};
use super::range_loop::zero_store_is_dead;
use super::small_ret::LlSmallRet;
use super::{LlvmError, ModState, by_pointer, callable_symbol, global, ll_mem_ty, llvm_ty, param_list, ret_sig_llvm, scalar_bytes};
use sal_core::ast::ParamMode;
use sal_mir::mir::{MirDecFrame, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[path = "select.rs"]
mod select;

#[path = "runtime_call.rs"]
mod runtime_call;

/// Emission state for one function body.
pub(super) struct FnEmitter<'a> {
    pub mir: &'a MirModule,
    pub st: &'a mut ModState,
    pub(super) f: &'a MirFunction,
    internal_only: bool,
    allocas: String,
    code: String,
    next_tmp: u32,
    next_label: u32,
    pub cur: String,
    pub(super) reassigned: std::collections::BTreeSet<String>,
    pub(super) slices: BTreeMap<String, super::view::SliceWords>,
    pub locals: BTreeMap<String, (String, MirType)>,
    /// Where an aggregate result is built: the `%sret` parameter, or the local return slot.
    sret: Option<String>,
    /// SSA return shape when this `internal` function returns a small plain aggregate by value.
    small_ret: Option<LlSmallRet>,
    dec_mark: Option<String>,
    trap_blocks: BTreeMap<u8, String>,
    pub(super) selecting: bool,
    pub terminated: bool,
    /// Innermost-last `(break target, continue target)` labels of enclosing loops.
    pub loop_stack: Vec<(String, String)>,
    /// Callee return ranges and escaping locals of this function.
    pub(super) rcx: RangeCx<'a>,
    pub(super) ranges: RangeEnv,
    /// `(index, view, length word)` of enclosing `for index in 0..len(view)` loops (`0 <= index < len`).
    pub(super) view_bounds: Vec<(String, String, u32)>,
}

/// Linkage / inlining attributes of one emitted function.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy)]
pub(super) struct LlFnAttrs {
    /// `define internal` (never exported).
    pub internal: bool,
    pub inline: &'static str,
    pub checked: bool,
    pub recursive: bool,
    /// Proved total: attribute group `#1` (see `super::proof_seam`), else `#0`.
    pub total: bool,
}

// @sace-calls cache_slice_params
// @sace-calls slice_entry
// @sace-calls finish_definition
// @sace-calls new
// @sace-calls callable_symbol
// @sace-calls body_slices_arrays
// @sace-calls ll_byte_slot
// @sace-calls ll_zero_bytes
// @sace-calls with_module
// @sace-calls ll_stack_guard
/// Emit `define [internal] ... { ... }` for one `SAL-MIR` function (`fn_ranges`: sound
/// return ranges of integer functions, used to elide provably impossible traps).
pub(super) fn emit_function(
    mir: &MirModule, st: &mut ModState, f: &MirFunction,
    attrs: LlFnAttrs, fn_ranges: &RangeEnv,
) -> Result<String, LlvmError> {
    let small_ret = st.small_ret.get(&f.name).cloned();
    let mut rcx = RangeCx::new(fn_ranges, &f.body).with_module(mir);
    rcx.byte_casts = st.proved.iter().filter_map(|((node, kind), trust)| {
        (!node.stmt && *kind == sal_mir::fir::SiteKind::CastOverflow && *trust == sal_mir::facts::FactTrust::CertifiedByte).then_some(node.addr)
    }).collect();
    let body = st.slice_bodies.get(&f.name).cloned();
    let wrapped = body.is_some();
    let mut e = FnEmitter {
        mir, st, f, internal_only: attrs.internal && !wrapped, allocas: String::new(), code: String::new(),
        next_tmp: 0, next_label: 0, cur: "entry".to_string(),
        reassigned: super::range::assigned_locals(&f.body), locals: BTreeMap::new(), slices: BTreeMap::new(),
        sret: f.ret.is_aggregate().then(|| "%sret".to_string()),
        small_ret, dec_mark: None, trap_blocks: BTreeMap::new(),
        selecting: false, terminated: false, loop_stack: Vec::new(),
        rcx, ranges: RangeEnv::new(), view_bounds: Vec::new(),
    };
    let mut out = body.as_deref().map_or_else(String::new, |name| e.slice_entry(f, name, attrs.checked));
    let symbol = body.unwrap_or_else(|| callable_symbol(&f.name, false));
    if let Some(bytes) = e.small_ret.as_ref().map(|r| r.slot) {
        // Padding and dead variant payload bytes are deterministic zeros (constant lanes after SROA).
        let slot = e.ll_byte_slot(bytes);
        e.ll_zero_bytes(&slot, bytes, if bytes >= 16 { 16 } else { 8 });
        e.sret = Some(slot);
    }
    for (idx, p) in f.params.iter().enumerate() {
        let incoming = format!("%p{idx}");
        if by_pointer(p) {
            if p.mode == ParamMode::Take {
                let slot = e.alloca(&p.ty);
                e.memcpy(&slot, &incoming, &p.ty);
                e.locals.insert(p.name.clone(), (slot, p.ty.clone()));
            } else {
                e.locals.insert(p.name.clone(), (incoming, p.ty.clone()));
            }
        } else {
            let slot = e.alloca(&p.ty);
            // Canonicalize arbitrary C Bool words before byte truncation or exhaustive switches.
            let incoming = if p.ty == MirType::Bool && !attrs.internal {
                let nz = e.assign(&format!("icmp ne i64 {incoming}, 0"));
                e.assign(&format!("zext i1 {nz} to i64"))
            } else {
                incoming
            };
            e.store(&p.ty, &incoming, &slot);
            e.locals.insert(p.name.clone(), (slot, p.ty.clone()));
        }
    }
    e.cache_slice_params(f);
    if attrs.recursive { e.ll_stack_guard(); }
    if f.dec_frame != MirDecFrame::Skip {
        e.dec_mark = Some(e.rt("sal_rt_dec_mark", &[]));
    }
    e.stmts(&f.body)?;
    if !e.terminated { e.emit_return(None)?; }
    // Merge scalar fields before packing the SSA result to avoid aggregate selects.
    if let (Some(shape), Some(slot)) = (e.small_ret.clone(), e.sret.clone()) {
        e.start_block("small_return");
        e.ll_ret_small(&shape, &slot);
    }
    let linkage = if attrs.internal || wrapped { "internal " } else { "" };
    let inline = attrs.inline;
    let _ = writeln!(
        out,
        "define {linkage}{} {}({}) {inline}#{} {{\nentry:",
        e.small_ret.as_ref().map_or_else(|| ret_sig_llvm(&f.ret, false), |r| r.ty.clone()),
        global(&symbol),
        param_list(mir, &f.params, if e.small_ret.is_some() { &MirType::Unit } else { &f.ret }, true, sal_mir::mir::body_slices_arrays(&f.body)),
        u8::from(attrs.total)
    );
    e.finish_definition(&mut out);
    Ok(out)
}

impl FnEmitter<'_> {
    pub fn err<T>(&self, msg: impl Into<String>) -> Result<T, LlvmError> {
        Err(LlvmError::Emit { function: self.f.name.clone(), message: msg.into() })
    }

    /// Append one instruction line.
    pub fn emit(&mut self, line: &str) {
        let _ = writeln!(self.code, "  {line}");
    }

    /// Append `%tN = <rhs>` and return `%tN`.
    pub fn assign(&mut self, rhs: &str) -> String {
        self.next_tmp += 1;
        let name = format!("%t{}", self.next_tmp);
        let _ = writeln!(self.code, "  {name} = {rhs}");
        name
    }
    pub fn label(&mut self, hint: &str) -> String {
        self.next_label += 1;
        format!("{hint}{}", self.next_label)
    }

    pub fn start_block(&mut self, label: &str) {
        let _ = writeln!(self.code, "{label}:");
        self.cur = label.to_string();
        self.terminated = false;
    }

    // @sace-calls eval
    /// Conservative integer range of `e` at the current emission point.
    pub fn expr_range(&self, e: &MirExpr) -> Option<IntRange> {
        self.rcx.eval(e, &self.ranges)
    }

    // @sace-calls ll_mem_ty
    /// Entry-block stack slot for a local of type `ty`.
    pub fn alloca(&mut self, ty: &MirType) -> String {
        self.next_tmp += 1;
        let name = format!("%t{}", self.next_tmp);
        let slot = if ty.is_aggregate() { format!("[{} x i8]", self.mir.size_of(ty)) } else { ll_mem_ty(ty).to_string() };
        let _ = writeln!(self.allocas, "  {name} = alloca {slot}, align {}", self.mir.align_of(ty).max(8));
        name
    }

    /// Entry-block 8- or 16-aligned stack slot of `bytes` raw bytes (a zero-padded staging buffer).
    pub fn ll_byte_slot(&mut self, bytes: u32) -> String {
        self.next_tmp += 1;
        let name = format!("%t{}", self.next_tmp);
        let _ = writeln!(self.allocas, "  {name} = alloca [{bytes} x i8], align {}", if bytes >= 16 { 16 } else { 8 });
        name
    }

    // @sace-calls ll_mem_ty
    /// Store scalar `value` of type `ty` in its in-memory width (a `Bool` is truncated to `i8`).
    pub fn store(&mut self, ty: &MirType, value: &str, addr: &str) {
        let (val, mem) = (llvm_ty(ty), ll_mem_ty(ty));
        let v = if val == mem { value.to_string() } else { self.assign(&format!("trunc {val} {value} to {mem}")) };
        self.emit(&format!("store {mem} {v}, ptr {addr}, align {}", scalar_bytes(ty)));
    }

    // @sace-calls ll_mem_ty
    /// Load a scalar of type `ty` from its in-memory width. A `Bool` byte is canonicalized
    /// (`!= 0`): C may store any byte for `true` in a record, array or `edit` slot.
    pub fn load(&mut self, ty: &MirType, addr: &str) -> String {
        let (val, mem) = (llvm_ty(ty), ll_mem_ty(ty));
        let v = self.assign(&format!("load {mem}, ptr {addr}, align {}", scalar_bytes(ty)));
        if val == mem {
            return v;
        }
        if *ty == MirType::Bool {
            let nz = self.assign(&format!("icmp ne {mem} {v}, 0"));
            return self.assign(&format!("zext i1 {nz} to {val}"));
        }
        self.assign(&format!("zext {mem} {v} to {val}"))
    }

    // @sace-calls ll_dbg_trap
    /// Branch to the shared `@.sal.trap(code)` block (with `-g`, a located one) when the `i1` value `cond` is true.
    pub fn trap_if(&mut self, cond: &str, code: u8) {
        let next = self.label("trap_label");
        let trap = if self.st.dbg.is_some() { self.ll_dbg_trap(next, code) } else { self.trap_blocks.entry(code).or_insert(next).clone() };
        let ok = self.label("ok");
        self.emit(&format!("br i1 {cond}, label %{trap}, label %{ok}, !prof !0"));
        self.start_block(&ok);
    }

    // @sace-calls rt
    /// [`Self::rt`] for call sites that still spell operand types: the `RT_MANIFEST` signature
    /// of the `sal_rt_*` `symbol` decides the declaration and the call (`_ret` and types unused).
    pub fn rt_call(&mut self, _ret: &str, symbol: &str, args: &[(&str, String)]) -> String {
        self.rt(symbol, &args.iter().map(|(_, v)| v.clone()).collect::<Vec<_>>())
    }

    // @sace-calls stmt
    // @sace-calls dead_zero_store
    // @sace-calls forget_root
    // @sace-calls ll_dbg_scoped
    pub fn stmts(&mut self, stmts: &[MirStmt]) -> Result<(), LlvmError> {
        let mut folded = std::collections::BTreeSet::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            if self.terminated {
                break;
            }
            if folded.remove(&idx) { continue; }
            let rest = stmts.get(idx + 1..).unwrap_or_default();
            // @sace-calls fold_row
            if let Some(end) = self.fold_row(stmt, rest)? {
                folded.insert(idx + 1 + end);
                continue;
            }
            if let MirStmt::Let { name, ty, value } = stmt
                && self.dead_zero_store(name, ty, value, rest)
            {
                let slot = self.alloca(ty);
                super::range::forget_root(&mut self.ranges, name);
                self.locals.insert(name.clone(), (slot, ty.clone()));
                continue;
            }
            self.ll_dbg_scoped(stmt, rest, Self::stmt)?;
        }
        Ok(())
    }

    // @sace-calls zero_store_is_dead
    // @sace-calls ll_secret_local
    /// `true` for a `let $br = Zero` branch temporary (no `Decimal` / `Own`, never a secret) whose
    /// every path through `rest` overwrites it before any read: its zeroing store is skipped.
    fn dead_zero_store(&self, name: &str, ty: &MirType, value: &MirExpr, rest: &[MirStmt]) -> bool {
        name.starts_with("$br")
            && matches!(value.kind, MirExprKind::Zero)
            && !self.mir.contains_decimal(ty)
            && !self.mir.needs_drop(ty) && !self.ll_secret_local(name)
            && zero_store_is_dead(self.mir, name, rest)
    }

    // @sace-calls bind
    // @sace-calls assign
    // @sace-calls emit_loop_exit
    // @sace-calls emit_match
    // @sace-calls store_value
    // @sace-calls select_if
    // @sace-calls emit_if
    // @sace-calls emit_while
    // @sace-calls emit_for_range
    // @sace-calls emit_array_set
    // @sace-calls emit_drop
    // @sace-calls refine_on_edge
    // @sace-calls ll_certified_stmt
    fn stmt(&mut self, stmt: &MirStmt, rest: &[MirStmt]) -> Result<(), LlvmError> {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                // @sace-calls let_slot
                let slot = self.let_slot(name, ty, value)?;
                self.cache_constructed(value, &slot, Some(name));
                self.rcx.bind(&mut self.ranges, name, ty, Some(value));
                self.locals.insert(name.clone(), (slot, ty.clone()));
            }
            MirStmt::Assign { place, value } => {
                let (addr, ty) = self.place_addr(place)?;
                if ty.is_aggregate() {
                    let tmp = self.alloca(&ty);
                    self.agg_into(value, &tmp)?;
                    // @sace-calls ll_assign_copy
                    self.ll_assign_copy(place, &addr, &tmp, &ty);
                } else {
                    let v = self.scalar(value)?;
                    self.store(&ty, &v, &addr);
                }
                self.rcx.assign(&mut self.ranges, place, value);
            }
            MirStmt::If { cond, then_body, else_body } => {
                if !self.select_if(cond, then_body, else_body, rest)? {
                    self.emit_if(cond, then_body, else_body)?;
                }
            }
            MirStmt::While { cond, body } => self.emit_while(cond, body)?,
            MirStmt::ForRange { var, ty, start, end, body } => self.emit_for_range(var, ty, start, end, body)?,
            MirStmt::Break => self.emit_loop_exit(true)?,
            MirStmt::Continue => self.emit_loop_exit(false)?,
            MirStmt::ArraySet { place, index, value } => {
                let kind = if matches!(place.ty, MirType::Slice(_)) { sal_mir::mir::SiteKind::SliceBounds } else { sal_mir::mir::SiteKind::ArrayBounds };
                let proved = self.ll_certified_stmt(stmt, kind);
                self.emit_array_set(place, index, value, proved)?;
            }
            MirStmt::Match { scrutinee, arms } => self.emit_match(scrutinee, arms)?,
            MirStmt::TrapIf { code: sal_mir::mir::TRAP_CONTRACT, .. } if self.ll_certified_stmt(stmt, sal_mir::mir::SiteKind::Contract) => {}
            MirStmt::TrapIf { cond, code } => {
                let c = self.cond_i1(cond)?;
                self.trap_if(&c, *code);
                self.rcx.refine_on_edge(cond, false, &mut self.ranges);
            }
            MirStmt::Return(value) => self.emit_return(value.as_ref())?,
            MirStmt::Expr(e) if e.ty.is_aggregate() => {
                let tmp = self.alloca(&e.ty);
                self.agg_into(e, &tmp)?;
            }
            MirStmt::Expr(e) => { self.scalar(e)?; }
            MirStmt::Drop(place) => self.emit_drop(place)?,
        }
        Ok(())
    }

    /// Emit `body` in block `label`, falling through to `next`; returns `true` if it terminated.
    pub fn branch(&mut self, label: &str, body: &[MirStmt], next: &str) -> Result<bool, LlvmError> {
        self.start_block(label);
        self.stmts(body)?;
        let term = self.terminated;
        if !term {
            self.emit(&format!("br label %{next}"));
        }
        Ok(term)
    }

    pub fn store_value(&mut self, ty: &MirType, value: &MirExpr, addr: &str) -> Result<(), LlvmError> {
        if ty.is_aggregate() {
            return self.agg_into(value, addr);
        }
        let v = self.scalar(value)?;
        self.store(ty, &v, addr);
        Ok(())
    }

    /// Copy one value of type `ty` from address `src` to address `dst`.
    pub fn copy_value(&mut self, ty: &MirType, src: &str, dst: &str) {
        if ty.is_aggregate() {
            self.memcpy(dst, src, ty);
        } else {
            let v = self.load(ty, src);
            self.store(ty, &v, dst);
        }
    }

    // @sace-calls finish_return
    // @sace-calls ll_return_scrub
    pub fn emit_return(&mut self, value: Option<&MirExpr>) -> Result<(), LlvmError> {
        let f = self.f;
        let ret_val = if f.ret.is_aggregate() {
            if let (Some(v), Some(sret)) = (value, self.sret.clone()) {
                self.agg_into(v, &sret)?;
                self.ll_return_scrub(v, &sret);
            }
            "0".to_string()
        } else {
            match value {
                Some(v) => self.scalar(v)?,
                None => super::expr::zero_const(&f.ret).to_string(),
            }
        };
        self.finish_return(value.is_some(), &ret_val);
        Ok(())
    }

        // @sace-calls walk_decimal_slots
    // @sace-calls ll_load_tag
    // @sace-calls counted_loop
    /// Mark every `Decimal128` handle stored at `addr` (of type `ty`) as surviving this frame.
    pub fn keep_decimals(&mut self, addr: &str, ty: &MirType) {
        use crate::plan::WalkStep;
        fn emit(e: &mut FnEmitter<'_>, addr: &str, steps: &[WalkStep]) {
            for step in steps {
                match step {
                    WalkStep::Slot { offset } => {
                        let at = e.gep(addr, *offset);
                        let h = e.load(&MirType::Decimal, &at);
                        e.rt("sal_rt_dec_keep", &[h]);
                    }
                    WalkStep::Choice { offset, tag_ty, arms } => {
                        let tag_at = e.gep(addr, *offset);
                        let tag = e.ll_load_tag(tag_ty, &tag_at);
                        for (vtag, body) in arms {
                            let c = e.assign(&format!("icmp eq i64 {tag}, {vtag}"));
                            let (keep_l, next) = (e.label("keep"), e.label("kept"));
                            e.emit(&format!("br i1 {c}, label %{keep_l}, label %{next}"));
                            e.start_block(&keep_l);
                            emit(e, addr, body);
                            e.emit(&format!("br label %{next}"));
                            e.start_block(&next);
                        }
                    }
                    WalkStep::Array { offset, len, stride, elem } => {
                        let base = e.gep(addr, *offset);
                        e.counted_loop(&len.to_string(), |e, i| {
                            let at = e.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {base}, i64 {i}"));
                            emit(e, &at, elem);
                        });
                    }
                }
            }
        }
        let steps = crate::plan::walk_decimal_slots(self.mir, ty);
        emit(self, addr, &steps);
    }
}

#[path = "slice_entry.rs"]
mod slice_entry;
