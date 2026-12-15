//! Fixed-size arrays in LLVM IR: inline element slots (stride `size_of(elem)`), bounds-checked
//! element addresses, array literals, `arraySet`, zero-initialized aggregates, and frame-scoped
//! `Decimal128` survival for decimal arrays.
//!
//! Indices are `Int64`, `Int32` (sign-extended) or `UInt32` (zero-extended) and widened to
//! `i64`; one unsigned `icmp uge i64 idx, len` then traps (`TRAP_BOUNDS`) on both negative
//! and `>= len` indices before the `getelementptr inbounds`.

use super::func::FnEmitter;
use super::range_visit::{Touch, range_visit_stmts};
use super::{LlvmError, ModState, escape_bytes};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirPlace, MirStmt, MirType, TRAP_BOUNDS, ViewOp};
use std::fmt::Write as _;

/// Largest constant array literal hoisted into a read-only module global.
const MAX_CONST_ARRAY_BYTES: usize = 65_536;

/// Array literals with at least this many identical literal / local slots (`[v; N]` lowers to
/// one) fill through a single `memset` (all-zero bits) or IR loop, not a store per slot.
const UNIFORM_FILL_MIN: usize = 4;

/// The one literal or local every slot of `elems` repeats, if it is long enough to fill.
fn ll_uniform_slot(elems: &[MirExpr]) -> Option<&MirExpr> {
    let (first, rest) = elems.split_first()?;
    let atom = matches!(
        first.kind,
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero | MirExprKind::Local(_)
    );
    (atom && elems.len() >= UNIFORM_FILL_MIN && rest.iter().all(|e| e == first)).then_some(first)
}

/// `e` is all-zero bits (`0`, `false`, `+0.0` or `Zero`).
fn ll_zero_bits(e: &MirExpr) -> bool {
    match e.kind {
        MirExprKind::Int(v) => v == 0,
        MirExprKind::Bool(b) => !b,
        MirExprKind::Float(f) => f.to_bits() == 0,
        MirExprKind::Zero => true,
        _ => false,
    }
}

impl FnEmitter<'_> {
    // @sace-calls expr_range
    /// Bounds-checked address of element `index` (the lowered `index_expr`) in the array at
    /// `base`. The check is skipped when the range analysis proves `0 <= index < len` (a
    /// mask `x & 31`, a remainder of a non-negative value, a shifted or `for`-bounded index) or
    /// the proofs certify it (`proved`).
    pub(super) fn elem_addr(&mut self, base: &str, arr_ty: &MirType, index: &str, index_expr: &MirExpr, proved: bool) -> Result<String, LlvmError> {
        let MirType::Array(elem, len) = arr_ty else {
            return self.err(format!("element access on non-array {arr_ty:?}"));
        };
        let idx = self.widen_i64(index, &index_expr.ty);
        let len_i = i128::try_from(*len).unwrap_or(i128::MAX);
        if !proved && !self.expr_range(index_expr).is_some_and(|r| r.lo >= 0 && r.hi < len_i) {
            let oob = self.assign(&format!("icmp uge i64 {idx}, {len}"));
            self.trap_if(&oob, TRAP_BOUNDS);
        }
        let stride = self.mir.size_of(elem);
        Ok(self.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {base}, i64 {idx}")))
    }

    // @sace-calls elem_addr
    /// Address of `array[index]` (array first, then index, then the bounds check).
    pub(super) fn array_get_addr(&mut self, array: &MirExpr, index: &MirExpr, proved: bool) -> Result<String, LlvmError> {
        let base = self.agg_ptr(array)?;
        let i = self.scalar(index)?;
        self.elem_addr(&base, &array.ty, &i, index, proved)
    }

    // @sace-calls elem_addr
    // @sace-calls elem_scrub
    // @sace-calls ll_elem_store
    /// `arraySet(edit place, index, value)`: index, then value, then bounds check and store.
    pub(super) fn emit_array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, proved: bool) -> Result<(), LlvmError> {
        let (MirType::Array(elem, _) | MirType::Slice(elem)) = &place.ty else {
            return self.err(format!("`arraySet` on non-array {:?}", place.ty));
        };
        let i = self.scalar(index)?;
        let scrub = sal_mir::mir::secret_scrub::elem_scrub(self.mir, self.f, place);
        let staged = if elem.is_aggregate() {
            let tmp = self.alloca(elem);
            if scrub.is_some() { self.zero_into(&tmp, elem); }
            self.agg_into(value, &tmp)?;
            tmp
        } else {
            self.scalar(value)?
        };
        let (base, ty) = self.place_addr(place)?;
        let at = if matches!(ty, MirType::Slice(_)) {
            let idx = self.widen_i64(&i, &index.ty);
            let bounded = matches!(&index.kind, MirExprKind::Local(k)
                if self.view_bounds.iter().any(|(var, view, word)| var == k && view == &place.local && *word == 1));
            self.check_view_index(&base, &idx, 1, proved || bounded);
            self.slice_elem_ptr(&base, &idx, elem)
        } else {
            self.elem_addr(&base, &ty, &i, index, proved)?
        };
        if elem.is_aggregate() {
            self.ll_elem_store(scrub.as_ref(), &at, &staged, elem);
        } else {
            self.store(elem, &staged, &at);
        }
        Ok(())
    }

    /// Materialize `[e0, e1, ...]` (of type `arr_ty`) element by element into `dst`.
    // @sace-calls ll_uniform_slot
    // @sace-calls ll_zero_bits
    // @sace-calls fill_array
    pub(super) fn array_lit_into(&mut self, elems: &[MirExpr], arr_ty: &MirType, dst: &str) -> Result<(), LlvmError> {
        let MirType::Array(elem, _) = arr_ty else {
            return self.err(format!("array literal typed as {arr_ty:?}"));
        };
        if let Some(slot) = ll_uniform_slot(elems) {
            if ll_zero_bits(slot) {
                self.zero_into(dst, arr_ty);
                return Ok(());
            }
            return self.fill_array(slot, elem, elems.len(), dst);
        }
        if let Some((sym, size, align)) = self.const_array_global(elems, arr_ty) {
            self.st.declare("llvm.memcpy.p0.p0.i64", "void", "ptr, ptr, i64, i1");
            self.emit(&format!(
                "call void @\"llvm.memcpy.p0.p0.i64\"(ptr align {align} {dst}, ptr align {align} {sym}, i64 {size}, i1 false)"
            ));
            return Ok(());
        }
        let stride = self.mir.size_of(elem);
        let mut offset = 0u32;
        for e in elems {
            let at = self.gep(dst, offset);
            self.store_value(elem, e, &at)?;
            offset = offset.saturating_add(stride);
        }
        Ok(())
    }

    /// Store the literal / local `value` into each of the `len` slots at `dst` (an IR loop the
    /// optimizer turns into a splat or vector stores).
    fn fill_array(&mut self, value: &MirExpr, elem: &MirType, len: usize, dst: &str) -> Result<(), LlvmError> {
        let idx_ty = MirType::Int(IntWidth::Int64);
        let slot = self.alloca(&idx_ty);
        self.store(&idx_ty, "0", &slot);
        let (head, body, exit) = (self.label("fillarr"), self.label("fillelem"), self.label("filledarr"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(&idx_ty, &slot);
        let more = self.assign(&format!("icmp ult i64 {i}, {len}"));
        self.emit(&format!("br i1 {more}, label %{body}, label %{exit}"));
        self.start_block(&body);
        let stride = self.mir.size_of(elem);
        let at = self.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {dst}, i64 {i}"));
        self.store_value(elem, value, &at)?;
        let next = self.assign(&format!("add nuw i64 {i}, 1"));
        self.store(&idx_ty, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
        Ok(())
    }

    // @sace-calls ll_zero_bytes
    /// Zero the aggregate value of type `ty` at `dst` (its exact size and alignment).
    pub(super) fn zero_into(&mut self, dst: &str, ty: &MirType) {
        let (size, align) = (self.mir.size_of(ty), self.mir.align_of(ty));
        self.ll_zero_bytes(dst, size, align);
    }

    /// Zero `size` bytes at the `align`-aligned address `dst`.
    pub(super) fn ll_zero_bytes(&mut self, dst: &str, size: u32, align: u32) {
        self.st.declare("llvm.memset.p0.i64", "void", "ptr, i8, i64, i1");
        self.emit(&format!("call void @\"llvm.memset.p0.i64\"(ptr align {align} {dst}, i8 0, i64 {size}, i1 false)"));
    }

    // @sace-calls keep_decimals
    /// Keep every `Decimal128` handle inside the `len`-element array at `addr` (an IR loop).
    pub(super) fn keep_array_decimals(&mut self, addr: &str, elem: &MirType, len: usize) {
        let idx_ty = MirType::Int(IntWidth::Int64);
        let slot = self.alloca(&idx_ty);
        self.store(&idx_ty, "0", &slot);
        let (head, body, exit) = (self.label("keeparr"), self.label("keepelem"), self.label("keptarr"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let i = self.load(&idx_ty, &slot);
        let more = self.assign(&format!("icmp ult i64 {i}, {len}"));
        self.emit(&format!("br i1 {more}, label %{body}, label %{exit}"));
        self.start_block(&body);
        let stride = self.mir.size_of(elem);
        let at = self.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {addr}, i64 {i}"));
        self.keep_decimals(&at, elem);
        let next = self.assign(&format!("add nuw i64 {i}, 1"));
        self.store(&idx_ty, &next, &slot);
        self.emit(&format!("br label %{head}"));
        self.start_block(&exit);
    }
}

/// Recognize the portable row transaction, not just its temporary's name.
/// The outer check stays at the Let, and the sole write into the row immediately
/// precedes its writeback. No intervening operation can change the source or
/// frozen index; no later use can distinguish the row from a private copy.
pub(super) fn ll_row_writeback(name: &str, array: &MirExpr, index: &MirExpr, rest: &[sal_mir::mir::MirStmt]) -> Option<usize> {
    use super::range_visit::{Touch, range_visit_stmts};
    use sal_mir::mir::MirStmt;
    let frozen = match &index.kind {
        MirExprKind::Local(n) => Some(n),
        MirExprKind::Int(_) => None,
        _ => return None,
    };
    let end = rest.iter().position(|stmt| matches!(stmt, MirStmt::ArraySet { value, .. }
        if matches!(&value.kind, MirExprKind::Local(n) if n == name)))?;
    let MirStmt::ArraySet { place, index: dst, .. } = rest.get(end)? else { return None };
    if dst != index || place.local == name {
        return None;
    }
    let mut src = array;
    for field in place.fields.iter().rev() {
        let MirExprKind::Field { base, field: f } = &src.kind else { return None };
        if f != field {
            return None;
        }
        src = base;
    }
    if !matches!(&src.kind, MirExprKind::Local(n) if n == &place.local) {
        return None;
    }
    let before = rest.get(..end)?;
    let Some(MirStmt::ArraySet { place: leaf, .. }) = before.last() else { return None };
    if leaf.local != name {
        return None;
    }
    let mut valid = true;
    let stable = |n: &String| n != &place.local && frozen != Some(n) && n != name;
    for stmt in before {
        if let MirStmt::Let { name: local, .. } = stmt && !stable(local) {
            return None;
        }
        // A further projection may read this row to initialize a nested row.
        let nested = matches!(stmt, MirStmt::Let { value, .. } if matches!(value.kind, MirExprKind::ArrayGet { .. }));
        range_visit_stmts(std::slice::from_ref(stmt), &mut |touch| match touch {
            Touch::Read(e) => {
                valid &= nested || !matches!(&e.kind, MirExprKind::Local(n) if n == name);
                valid &= !matches!(e.kind, MirExprKind::View { .. }) || !nested;
            }
            Touch::Write(p) | Touch::Escape(p) => valid &= std::ptr::eq(p, leaf) || stable(&p.local),
        });
    }
    range_visit_stmts(rest.get(end + 1..)?, &mut |touch| match touch {
        Touch::Read(e) => valid &= !matches!(&e.kind, MirExprKind::Local(n) if n == name),
        Touch::Write(p) | Touch::Escape(p) => valid &= p.local != name,
    });
    valid.then_some(end)
}

impl FnEmitter<'_> {
    // @sace-calls ll_row_writeback
    pub(super) fn fold_row(&mut self, stmt: &sal_mir::mir::MirStmt, rest: &[sal_mir::mir::MirStmt]) -> Result<Option<usize>, LlvmError> {
        if let sal_mir::mir::MirStmt::Let { name, ty, value } = stmt
            && name.starts_with("$row")
            && let MirExprKind::ArrayGet { array, index } = &value.kind
            && let Some(end) = ll_row_writeback(name, array, index, rest)
        {
            let ptr = self.array_get_addr(array, index, false)?;
            self.locals.insert(name.clone(), (ptr, ty.clone()));
            return Ok(Some(end));
        }
        Ok(None)
    }
}

/// Encode a compile-time constant SAL-MIR value into little-endian bytes (`out` is zero-filled).
fn encode_const_val(mir: &MirModule, ty: &MirType, expr: &MirExpr, out: &mut [u8]) -> Option<()> {
    match (ty, &expr.kind) {
        (_, MirExprKind::Zero) => {
            out.fill(0);
            Some(())
        }
        (MirType::Bool, MirExprKind::Bool(b)) if out.len() == 1 => {
            out[0] = u8::from(*b);
            Some(())
        }
        (MirType::Float64, MirExprKind::Float(f)) if out.len() == 8 => {
            out.copy_from_slice(&f.to_bits().to_le_bytes());
            Some(())
        }
        (MirType::Int(w), MirExprKind::Int(n)) => {
            let sz = usize::try_from(w.bit_width() / 8).ok()?;
            out.get_mut(..sz)?.copy_from_slice(n.to_le_bytes().get(..sz)?);
            Some(())
        }
        (MirType::Record(rname), MirExprKind::Record { name, fields }) if name == rname => {
            let rec = mir.records.get(rname)?;
            for (fname, val) in fields {
                let f = rec.fields.iter().find(|f| f.name == *fname)?;
                let (off, sz) = (usize::try_from(f.offset).ok()?, usize::try_from(mir.size_of(&f.ty)).ok()?);
                encode_const_val(mir, &f.ty, val, out.get_mut(off..off.checked_add(sz)?)?)?;
            }
            Some(())
        }
        (MirType::Choice(cname), MirExprKind::Variant { choice, tag, fields }) if choice == cname => {
            let ch = mir.choices.get(cname)?;
            let var = ch.variants.iter().find(|v| v.tag == *tag)?;
            let tsz = usize::try_from(ch.tag_repr().bytes()).ok()?;
            out.get_mut(..tsz)?.copy_from_slice(tag.to_le_bytes().get(..tsz)?);
            for (fname, val) in fields {
                let f = var.fields.iter().find(|f| f.name == *fname)?;
                let (off, sz) = (usize::try_from(f.offset).ok()?, usize::try_from(mir.size_of(&f.ty)).ok()?);
                encode_const_val(mir, &f.ty, val, out.get_mut(off..off.checked_add(sz)?)?)?;
            }
            Some(())
        }
        (MirType::Array(elem, len), MirExprKind::ArrayLit(elems)) if elems.len() == *len => {
            let stride = usize::try_from(mir.size_of(elem)).ok()?;
            for (i, e) in elems.iter().enumerate() {
                let off = i.checked_mul(stride)?;
                encode_const_val(mir, elem, e, out.get_mut(off..off.checked_add(stride)?)?)?;
            }
            Some(())
        }
        _ => None,
    }
}

/// Byte image of a constant `[c0, c1, ...]` array literal (`len >= 2`), if eligible to hoist.
fn const_array_bytes(mir: &MirModule, arr_ty: &MirType, elems: &[MirExpr]) -> Option<Vec<u8>> {
    let MirType::Array(elem, len) = arr_ty else { return None };
    if elems.len() != *len || *len < 2 {
        return None;
    }
    let size = usize::try_from(mir.size_of(arr_ty)).ok()?;
    if size == 0 || size > MAX_CONST_ARRAY_BYTES || mir.contains_decimal(elem) || mir.needs_drop(elem) {
        return None;
    }
    let mut bytes = vec![0u8; size];
    let stride = usize::try_from(mir.size_of(elem)).ok()?;
    for (i, e) in elems.iter().enumerate() {
        let off = i.checked_mul(stride)?;
        encode_const_val(mir, elem, e, bytes.get_mut(off..off.checked_add(stride)?)?)?;
    }
    Some(bytes)
}

/// `true` if `stmts` contains any mutable slice write (`sliceSet`) or `edit Slice` call argument.
fn body_mutates_slice(stmts: &[MirStmt]) -> bool {
    let mut mutates = false;
    for stmt in stmts {
        match stmt {
            MirStmt::ArraySet { place, .. } if matches!(place.ty, MirType::Slice(_)) => return true,
            MirStmt::If { then_body, else_body, .. } => mutates |= body_mutates_slice(then_body) || body_mutates_slice(else_body),
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => mutates |= body_mutates_slice(body),
            MirStmt::Match { arms, .. } => mutates |= arms.iter().any(|a| body_mutates_slice(&a.body)),
            _ => {}
        }
        if mutates {
            return true;
        }
    }
    range_visit_stmts(stmts, &mut |t| {
        if let Touch::Escape(p) = t && matches!(p.ty, MirType::Slice(_)) {
            mutates = true;
        }
    });
    mutates
}

/// `true` if `name` appears inside any `asSlice` / `asEditSlice` view expression in `stmts`.
fn local_is_sliced(name: &str, stmts: &[MirStmt]) -> bool {
    let mut hit = false;
    range_visit_stmts(stmts, &mut |t| {
        if let Touch::Read(e) = t
            && let MirExprKind::View { op: ViewOp::AsSlice, args } = &e.kind
            && args.iter().any(|a| matches!(&a.kind, MirExprKind::Local(n) if n == name))
        {
            hit = true;
        }
    });
    hit
}

impl ModState {
    /// Intern a read-only constant byte blob and return its `@.sal.const.N` symbol.
    pub(super) fn const_blob(&mut self, align: u32, bytes: Vec<u8>) -> String {
        let next = self.const_blobs.len();
        let idx = *self.const_blobs.entry((align, bytes)).or_insert(next);
        format!("@.sal.const.{idx}")
    }

    /// Emit every hoisted constant blob global into `out`.
    pub(super) fn emit_const_blobs(&self, out: &mut String) {
        for ((align, bytes), idx) in &self.const_blobs {
            let _ = writeln!(
                out,
                "@.sal.const.{idx} = private unnamed_addr constant [{} x i8] c\"{}\", align {align}",
                bytes.len(),
                escape_bytes(bytes)
            );
        }
    }
}

impl FnEmitter<'_> {
    // @sace-calls const_array_bytes
    // @sace-calls const_blob
    fn const_array_global(&mut self, elems: &[MirExpr], arr_ty: &MirType) -> Option<(String, u32, u32)> {
        let bytes = const_array_bytes(self.mir, arr_ty, elems)?;
        let size = u32::try_from(bytes.len()).ok()?;
        let align = self.mir.align_of(arr_ty).max(8);
        Some((self.st.const_blob(align, bytes), size, align))
    }

    // @sace-calls body_mutates_slice
    // @sace-calls local_is_sliced
    // @sace-calls type_holds_secret
    // @sace-calls is_secret_local
    /// `true` if constant array `let name: ty` may live in `.rodata` (no secret: its scrub writes).
    fn can_hoist_const_array(&self, name: &str, ty: &MirType) -> bool {
        use sal_mir::mir::secret_scrub::{is_secret_local, type_holds_secret};
        !self.reassigned.contains(name)
            && !self.rcx.is_escaped(name)
            && (!body_mutates_slice(&self.f.body) || !local_is_sliced(name, &self.f.body))
            && !type_holds_secret(self.mir, ty) && !is_secret_local(self.mir, self.f, name)
    }

    // @sace-calls can_hoist_const_array
    // @sace-calls const_array_global
    /// Storage address for `MirStmt::Let`: binds read-only constant arrays directly to a global.
    pub(super) fn let_slot(&mut self, name: &str, ty: &MirType, value: &MirExpr) -> Result<String, LlvmError> {
        if let MirExprKind::ArrayLit(elems) = &value.kind
            && self.can_hoist_const_array(name, ty)
            && let Some((sym, _, _)) = self.const_array_global(elems, ty)
        {
            return Ok(sym);
        }
        let slot = self.alloca(ty);
        self.store_value(ty, value, &slot)?;
        Ok(slot)
    }

    // @sace-calls const_array_global
    /// Read-only address of a temporary `ArrayLit` (hoisted to a constant global when pure).
    pub(super) fn array_lit_ptr(&mut self, elems: &[MirExpr], arr_ty: &MirType) -> Result<String, LlvmError> {
        if let Some((sym, _, _)) = self.const_array_global(elems, arr_ty) {
            return Ok(sym);
        }
        let tmp = self.alloca(arr_ty);
        self.array_lit_into(elems, arr_ty, &tmp)?;
        Ok(tmp)
    }
}
