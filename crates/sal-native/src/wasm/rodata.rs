//! Static read-only data (`rodata`) pool for immutable constant scalar array literals in
//! WebAssembly 1.0 linear memory.
//!
//! Layout invariant: the downward-growing 64 KiB shadow stack and all host scratch buffers occupy
//! `[0, RODATA_BASE)` (`[0, 65_536)`). When non-empty, `rodata` is emitted as a single active
//! Section 11 data segment starting at [`RODATA_BASE`] (`65_536`, page 1+), and Section 5 declares
//! enough 64 KiB pages to cover `[0, RODATA_BASE + rodata.len())`. Stack frames, `$wipe_leave`,
//! `$trap_wipe`, and checked export guards never enter `[RODATA_BASE, ..)`.
//!
//! Modules containing any `Secret<T>` (`!mir.scrubs.fns.is_empty() || !mir.scrubs.fields.is_empty()`)
//! emit no `rodata`, preserving the strict zero-residue invariant across linear memory.

use super::arrays::wasm_uniform_slot;
use super::encode::STACK_INIT_BYTES;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType, ViewOp};
use std::collections::{BTreeMap, BTreeSet};

/// Base linear-memory address of static `rodata` (page 1+), strictly above the 64 KiB shadow stack.
pub(crate) const RODATA_BASE: u32 = STACK_INIT_BYTES.unsigned_abs();

/// Upper bound on static `rodata` end address so every `i32.const` address stays non-negative.
const MAX_RODATA_END: u32 = i32::MAX.unsigned_abs();

/// Deduplicated module-wide static `rodata` pool placed at `[RODATA_BASE, ..)`.
#[derive(Debug, Default)]
pub(crate) struct RodataPool {
    /// Base linear-memory address where Section 11 begins (equal to the shadow stack top).
    pub(crate) base: u32,
    /// Raw bytes for Section 11 (empty means omit Section 11 and keep a 1-page memory).
    pub(crate) bytes: Vec<u8>,
    /// `(align, packed_bytes) -> relative byte offset from `base``.
    interned: BTreeMap<(u32, Vec<u8>), u32>,
    /// UTF-8 string literal bytes -> relative offset of its 8-byte handle cache word (the bytes
    /// follow it). Kept apart from `interned`: the cache word is written at run time.
    strings: BTreeMap<Vec<u8>, u32>,
}

impl RodataPool {
    /// Intern `payload` at a naturally `align`-aligned offset, deduplicating identical blobs.
    fn intern(&mut self, align: u32, payload: Vec<u8>) -> Option<u32> {
        let key = (align, payload);
        if let Some(&addr) = self.interned.get(&key) {
            return Some(addr);
        }
        let cur = u32::try_from(self.bytes.len()).ok()?;
        let offset = cur.checked_next_multiple_of(align)?;
        let len = u32::try_from(key.1.len()).ok()?;
        let end = RODATA_BASE.checked_add(offset)?.checked_add(len)?;
        if MAX_RODATA_END < end {
            return None;
        }
        self.bytes.resize(offset as usize, 0);
        self.bytes.extend_from_slice(&key.1);
        self.interned.insert(key, offset);
        Some(offset)
    }

    // @sace-calls pack_const_scalar_array
    /// Look up the static `rodata` address of constant scalar array literal `elems` of type `ty`.
    pub(crate) fn lookup(&self, elems: &[MirExpr], ty: &MirType) -> Option<u32> {
        if self.interned.is_empty() {
            return None;
        }
        let key = pack_const_scalar_array(elems, ty)?;
        self.interned.get(&key).copied().and_then(|off| self.base.checked_add(off))
    }

    /// Appends string literal `text` behind a zeroed 8-byte handle cache word (8-aligned), once
    /// per distinct content; `None` when it would overflow the address space.
    fn intern_str(&mut self, text: &[u8]) -> Option<()> {
        if self.strings.contains_key(text) {
            return Some(());
        }
        let offset = u32::try_from(self.bytes.len()).ok()?.checked_next_multiple_of(8)?;
        let len = u32::try_from(text.len()).ok()?.checked_add(8)?;
        if MAX_RODATA_END < RODATA_BASE.checked_add(offset)?.checked_add(len)? {
            return None;
        }
        self.bytes.resize(offset as usize + 8, 0);
        self.bytes.extend_from_slice(text);
        self.strings.insert(text.to_vec(), offset);
        Some(())
    }

    /// Absolute address of the handle cache word of string literal `text` (its bytes follow).
    pub(crate) fn str_lit(&self, text: &[u8]) -> Option<u32> {
        self.strings.get(text).and_then(|off| self.base.checked_add(*off))
    }
}

/// Natural byte width (and alignment) of a scalar element type eligible for static `rodata`.
const fn scalar_elem_width(ty: &MirType) -> Option<u32> {
    match ty {
        MirType::Bool => Some(1),
        MirType::Int(w) if w.bit_width() <= 64 => Some(w.bit_width() / 8),
        MirType::Float32 => Some(4),
        MirType::Float64 => Some(8),
        _ => None,
    }
}

/// Append the little-endian bytes of one constant scalar element, or return `None` if non-constant.
#[allow(clippy::cast_possible_truncation)]
fn push_const_scalar(elem_ty: &MirType, expr: &MirExpr, out: &mut Vec<u8>) -> Option<()> {
    match (elem_ty, &expr.kind) {
        (MirType::Bool, MirExprKind::Bool(b)) => out.push(u8::from(*b)),
        (MirType::Bool, MirExprKind::Zero) => out.push(0),
        (MirType::Int(IntWidth::Int8), MirExprKind::Int(n)) => out.extend_from_slice(&i8::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::UInt8), MirExprKind::Int(n)) => out.extend_from_slice(&u8::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::Int16), MirExprKind::Int(n)) => out.extend_from_slice(&i16::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::UInt16), MirExprKind::Int(n)) => out.extend_from_slice(&u16::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::Int32), MirExprKind::Int(n)) => out.extend_from_slice(&i32::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::UInt32), MirExprKind::Int(n)) => out.extend_from_slice(&u32::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::Int64), MirExprKind::Int(n)) => out.extend_from_slice(&i64::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(IntWidth::UInt64), MirExprKind::Int(n)) => out.extend_from_slice(&u64::try_from(*n).ok()?.to_le_bytes()),
        (MirType::Int(w), MirExprKind::Zero) if w.bit_width() <= 64 => out.resize(out.len() + (w.bit_width() / 8) as usize, 0),
        (MirType::Float32, MirExprKind::Float(v)) => out.extend_from_slice(&(*v as f32).to_le_bytes()),
        (MirType::Float32, MirExprKind::Zero) => out.extend_from_slice(&[0; 4]),
        (MirType::Float64, MirExprKind::Float(v)) => out.extend_from_slice(&v.to_le_bytes()),
        (MirType::Float64, MirExprKind::Zero) => out.extend_from_slice(&[0; 8]),
        _ => return None,
    }
    Some(())
}

// @sace-calls wasm_uniform_slot
// @sace-calls scalar_elem_width
// @sace-calls push_const_scalar
/// Pack a non-empty, non-uniform constant scalar array literal into `(align, little_endian_bytes)`.
fn pack_const_scalar_array(elems: &[MirExpr], ty: &MirType) -> Option<(u32, Vec<u8>)> {
    let MirType::Array(elem_ty, len) = ty else {
        return None;
    };
    if elems.is_empty() || elems.len() != *len || wasm_uniform_slot(elems).is_some() {
        return None;
    }
    let width = scalar_elem_width(elem_ty)?;
    let mut buf = Vec::with_capacity(elems.len().saturating_mul(width as usize));
    for elem in elems {
        push_const_scalar(elem_ty, elem, &mut buf)?;
    }
    Some((width, buf))
}

// @sace-calls collect_stmts
/// Deterministically collect and deduplicate all eligible constant scalar array literals across
/// `ordered` functions before parallel function lowering.
pub(crate) fn collect_rodata(mir: &MirModule, ordered: &[&MirFunction]) -> RodataPool {
    if !mir.scrubs.fns.is_empty() || !mir.scrubs.fields.is_empty() {
        return RodataPool::default();
    }
    let mut pool = RodataPool { base: RODATA_BASE, ..RodataPool::default() };
    for f in ordered {
        collect_stmts(&f.body, &mut pool);
    }
    pool
}

// @sace-calls collect_expr
// @sace-calls collect_stmts
fn collect_stmts(stmts: &[MirStmt], pool: &mut RodataPool) {
    for stmt in stmts {
        match stmt {
            MirStmt::Let { value, .. } | MirStmt::Assign { value, .. } | MirStmt::Expr(value) => collect_expr(value, pool),
            MirStmt::ArraySet { index, value, .. } => {
                collect_expr(index, pool);
                collect_expr(value, pool);
            }
            MirStmt::If { cond, then_body, else_body } => {
                collect_expr(cond, pool);
                collect_stmts(then_body, pool);
                collect_stmts(else_body, pool);
            }
            MirStmt::While { cond, body } => {
                collect_expr(cond, pool);
                collect_stmts(body, pool);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                collect_expr(start, pool);
                collect_expr(end, pool);
                collect_stmts(body, pool);
            }
            MirStmt::Match { scrutinee, arms } => {
                collect_expr(scrutinee, pool);
                for arm in arms {
                    collect_stmts(&arm.body, pool);
                }
            }
            MirStmt::TrapIf { cond, .. } => collect_expr(cond, pool),
            MirStmt::Return(Some(v)) => collect_expr(v, pool),
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
        }
    }
}

// @sace-calls pack_const_scalar_array
// @sace-calls intern
// @sace-calls intern_str
// @sace-calls collect_expr
fn collect_expr(expr: &MirExpr, pool: &mut RodataPool) {
    match &expr.kind {
        MirExprKind::Str(text) => {
            let _ = pool.intern_str(text.as_bytes());
        }
        MirExprKind::ArrayLit(elems) => {
            if let Some((align, bytes)) = pack_const_scalar_array(elems, &expr.ty) {
                let _ = pool.intern(align, bytes);
            } else {
                for elem in elems {
                    collect_expr(elem, pool);
                }
            }
        }
        MirExprKind::Field { base, .. }
        | MirExprKind::Unary { operand: base, .. }
        | MirExprKind::Cast(base)
        | MirExprKind::BitCount(_, base)
        | MirExprKind::OwnNew(base)
        | MirExprKind::Unbox { boxed: base, .. }
        | MirExprKind::DeepClone(base) => collect_expr(base, pool),
        MirExprKind::Binary { lhs, rhs, .. }
        | MirExprKind::Wrapping { lhs, rhs, .. }
        | MirExprKind::ArrayGet { array: lhs, index: rhs }
        | MirExprKind::Rotate { value: lhs, count: rhs, .. } => {
            collect_expr(lhs, pool);
            collect_expr(rhs, pool);
        }
        MirExprKind::Call { args, .. } => {
            for arg in args {
                if let MirArg::Value(v) = arg {
                    collect_expr(v, pool);
                }
            }
        }
        MirExprKind::Runtime { args, .. } | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } => {
            for a in args {
                collect_expr(a, pool);
            }
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            for (_, v) in fields {
                collect_expr(v, pool);
            }
        }
        MirExprKind::Int(_)
        | MirExprKind::Float(_)
        | MirExprKind::Bool(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Zero
        | MirExprKind::Local(_) => {}
    }
}

// @sace-calls scan_stmts_mutated
/// Collect every local name in `body` that is ever mutated, passed as an `edit` place, dropped,
/// or passed to `asSlice`/`asEditSlice` (conservative: MIR unifies both into `ViewOp::AsSlice`).
/// Locals outside this set initialized from a `rodata` array literal can bind directly to
/// `MemLoc::Static(addr)` with zero stack allocation and zero copies.
pub(crate) fn mutated_locals(body: &[MirStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    scan_stmts_mutated(body, &mut out);
    out
}

// @sace-calls mark_root_local
fn mark_root_local(expr: &MirExpr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        MirExprKind::Local(name) => {
            out.insert(name.clone());
        }
        MirExprKind::Field { base, .. } | MirExprKind::ArrayGet { array: base, .. } => mark_root_local(base, out),
        _ => {}
    }
}

// @sace-calls scan_expr_mutated
// @sace-calls scan_stmts_mutated
fn scan_stmts_mutated(stmts: &[MirStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            MirStmt::Assign { place, value } => {
                out.insert(place.local.clone());
                scan_expr_mutated(value, out);
            }
            MirStmt::ArraySet { place, index, value } => {
                out.insert(place.local.clone());
                scan_expr_mutated(index, out);
                scan_expr_mutated(value, out);
            }
            MirStmt::Drop(place) => {
                out.insert(place.local.clone());
            }
            MirStmt::Let { value, .. } | MirStmt::Expr(value) => scan_expr_mutated(value, out),
            MirStmt::If { cond, then_body, else_body } => {
                scan_expr_mutated(cond, out);
                scan_stmts_mutated(then_body, out);
                scan_stmts_mutated(else_body, out);
            }
            MirStmt::While { cond, body } => {
                scan_expr_mutated(cond, out);
                scan_stmts_mutated(body, out);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                scan_expr_mutated(start, out);
                scan_expr_mutated(end, out);
                scan_stmts_mutated(body, out);
            }
            MirStmt::Match { scrutinee, arms } => {
                scan_expr_mutated(scrutinee, out);
                for arm in arms {
                    scan_stmts_mutated(&arm.body, out);
                }
            }
            MirStmt::TrapIf { cond, .. } => scan_expr_mutated(cond, out),
            MirStmt::Return(Some(v)) => scan_expr_mutated(v, out),
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue => {}
        }
    }
}

// @sace-calls mark_root_local
// @sace-calls scan_expr_mutated
fn scan_expr_mutated(expr: &MirExpr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        MirExprKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    MirArg::Place(p) => {
                        out.insert(p.local.clone());
                    }
                    MirArg::Value(v) => scan_expr_mutated(v, out),
                }
            }
        }
        MirExprKind::View { op: ViewOp::AsSlice, args } => {
            for a in args {
                mark_root_local(a, out);
                scan_expr_mutated(a, out);
            }
        }
        MirExprKind::View { args, .. } | MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::FloatMath { args, .. } => {
            for a in args {
                scan_expr_mutated(a, out);
            }
        }
        MirExprKind::Field { base, .. }
        | MirExprKind::Unary { operand: base, .. }
        | MirExprKind::Cast(base)
        | MirExprKind::BitCount(_, base)
        | MirExprKind::OwnNew(base)
        | MirExprKind::Unbox { boxed: base, .. }
        | MirExprKind::DeepClone(base) => scan_expr_mutated(base, out),
        MirExprKind::Binary { lhs, rhs, .. }
        | MirExprKind::Wrapping { lhs, rhs, .. }
        | MirExprKind::ArrayGet { array: lhs, index: rhs }
        | MirExprKind::Rotate { value: lhs, count: rhs, .. } => {
            scan_expr_mutated(lhs, out);
            scan_expr_mutated(rhs, out);
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            for (_, v) in fields {
                scan_expr_mutated(v, out);
            }
        }
        MirExprKind::Int(_)
        | MirExprKind::Float(_)
        | MirExprKind::Bool(_)
        | MirExprKind::Str(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Zero
        | MirExprKind::Local(_) => {}
    }
}
