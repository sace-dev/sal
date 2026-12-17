//! `SAL-MIR` lowering of the `sal_rt_list_*` builtins and of `List`-backed `Slice<T>` views onto
//! the WebAssembly 1.0 heap helpers of [`super::heap_list`].
//!
//! A `List<T>` value (or the untyped `Int` handle of a bare `listNew()`) is one `i64` handle. `Word64` elements travel as one widened word; `SAL-7`
//! multi-word elements (records, choices, arrays, 128-bit integers without heap handles) are
//! copied byte-for-byte from / to their linear-memory image, which already has the canonical
//! `layout.rs` field offsets, so slices read them in place. Elements that own child handles
//! (nested containers, records holding them) lower through `heap_words_lower.rs` instead, and
//! fail closed here (slices of them included). A list-backed view is `{ base: first index,
//! len, list: handle }`; modules that never slice a `List` keep the array-only view code.

use super::heap_handles::RT_LIVE_ALLOCATIONS;
use super::heap_list::{LIST_CLONE, LIST_DROP, LIST_ELEM_PTR, LIST_LEN, LIST_NEW, LIST_PUSH, LIST_PUSH_WORDS, LIST_RC, LIST_SET, LIST_SET_WORDS};
use super::tag;
use crate::wasm::WasmError;
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::ValType;
use crate::wasm::layout::{is_mem, type_name};
use crate::wasm::lower::{MemLoc, WasmEmitter};
use crate::wasm::numeric::{WasmScalar, scalar_of, wasm_val_type};
use sal_mir::mir::container_layout::{SlotStorage, elem_slot_layout};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, MirModule, MirType, ViewOp, module_slices_lists};

/// Byte offsets of the `SAL-MIR` slice view words `{ base, len, list }`.
const VIEW_BASE: u32 = 0;

const VIEW_LEN: u32 = 8;
const VIEW_LIST: u32 = 16;

/// How one `List<T>` element is stored.
#[derive(Debug, Clone, Copy)]
enum ListSlot {
    /// One widened `i64` word.
    Word,
    /// `words` 8-byte words holding the element's `bytes`-byte memory image.
    Words { words: u32, bytes: u32 },
}

/// The element type of a `List<T>`.
fn list_elem(ty: &MirType) -> Option<&MirType> {
    match ty {
        MirType::Container(family, args) if family == "List" => match args.as_slice() {
            [elem] => Some(elem),
            _ => None,
        },
        _ => None,
    }
}

/// `true` if a function of `mir` calls a `sal_rt_list_*` builtin (typed `List<T>` handles and
/// the untyped `Int` handles of a bare `listNew()` alike), read off the `Debug` image of its body.
pub(crate) fn module_uses_lists(mir: &MirModule) -> bool {
    mir.functions.iter().any(|f| format!("{:?}", f.body).contains("\"sal_rt_list_"))
}

impl WasmEmitter<'_> {
    // @sace-calls elem_slot_layout
    /// Storage of a `List<elem>` slot; elements the runtime would own as children fail closed.
    fn list_slot(&self, elem: &MirType) -> Result<ListSlot, WasmError> {
        let layout = match elem_slot_layout(self.mir, elem) {
            Ok(layout) => layout,
            Err(e) => return self.fail(e),
        };
        match layout.storage {
            SlotStorage::Word64 if scalar_of(elem).is_some() && list_elem(elem).is_none() => Ok(ListSlot::Word),
            SlotStorage::InlineWords { words, has_handles: false } if is_mem(elem) => Ok(ListSlot::Words { words, bytes: layout.byte_size }),
            _ => self.fail(format!("`List<{}>` elements hold heap handles, which the WebAssembly 1.0 `List` runtime does not own", type_name(elem))),
        }
    }

    // @sace-calls list_slot
    /// Storage of a list handle of type `list_ty`: a `List<T>`, or the untyped `Int` handle of a
    /// bare `listNew()` (single-word `List<Int>`).
    fn list_slot_of(&self, list_ty: &MirType) -> Result<ListSlot, WasmError> {
        match (list_ty, list_elem(list_ty)) {
            (_, Some(elem)) => self.list_slot(elem),
            (MirType::Int(IntWidth::Int64), None) => Ok(ListSlot::Word),
            _ => self.fail(format!("`{}` is not a `List`", type_name(list_ty))),
        }
    }

    /// Pushes scalar `e` widened to one `i64` runtime word.
    fn emit_list_word(&mut self, e: &MirExpr) -> Result<(), WasmError> {
        let scalar = self.emit_scalar(e)?;
        self.widen_word(scalar);
        Ok(())
    }

    /// Pushes the `i32` address of aggregate `e` (its place, or a fresh temporary).
    fn emit_list_elem_addr(&mut self, e: &MirExpr) -> Result<(), WasmError> {
        if !is_mem(&e.ty) {
            return self.fail(format!("multi-word `List` element `{}` is not an aggregate", type_name(&e.ty)));
        }
        let loc = self.agg_loc(e)?;
        self.push_mem_addr(&loc);
        Ok(())
    }

    // @sace-calls list_slot_of
    // @sace-calls emit_list_word
    // @sace-calls emit_list_elem_addr
    // @sace-calls narrow_list_word
    /// A `sal_rt_list_*` builtin as a scalar; `Ok(None)` for every other symbol.
    pub fn emit_list_runtime(&mut self, symbol: &str, args: &[MirExpr], ty: &MirType) -> Result<Option<WasmScalar>, WasmError> {
        let Some(op) = symbol.strip_prefix("sal_rt_list_") else { return Ok(None) };
        let list_ty = if op == "new" { ty } else { args.first().map_or(ty, |a| &a.ty) };
        let slot = self.list_slot_of(list_ty)?;
        let helper = match (op, args, slot) {
            ("new", [], _) => {
                let (t, words) = match slot {
                    ListSlot::Word => (tag::LIST, 1),
                    // `tag::WORDS_LIST` names the handle-owning lists of `heap_words_seq.rs`.
                    ListSlot::Words { words, .. } => (tag::LIST, words),
                };
                self.code.i32_const(t);
                self.code.i32_const(words.cast_signed());
                LIST_NEW
            }
            ("clone" | "drop" | "rc" | "len", [h], _) => {
                self.emit_list_word(h)?;
                match op {
                    "clone" => LIST_CLONE,
                    "drop" => LIST_DROP,
                    "rc" => LIST_RC,
                    _ => LIST_LEN,
                }
            }
            ("get", [h, i], ListSlot::Word) => {
                self.emit_list_word(h)?;
                self.emit_list_word(i)?;
                self.code.call_internal(LIST_ELEM_PTR);
                self.code.load_val(ValType::I64, 0);
                return self.narrow_list_word(ty).map(Some);
            }
            ("push", [h, v], _) | ("set", [h, _, v], _) => {
                self.emit_list_word(h)?;
                if let [_, i, _] = args {
                    self.emit_list_word(i)?;
                }
                let set = op == "set";
                match slot {
                    ListSlot::Word => {
                        self.emit_list_word(v)?;
                        if set { LIST_SET } else { LIST_PUSH }
                    }
                    ListSlot::Words { bytes, .. } => {
                        self.emit_list_elem_addr(v)?;
                        self.code.i32_const(bytes.cast_signed());
                        if set { LIST_SET_WORDS } else { LIST_PUSH_WORDS }
                    }
                }
            }
            _ => return self.fail(format!("unsupported `List` builtin `{symbol}` with {} argument(s) in WebAssembly 1.0", args.len())),
        };
        self.code.call_internal(helper);
        self.narrow_list_word(ty).map(Some)
    }

    /// Narrows the `i64` runtime word on the stack to scalar type `ty`.
    fn narrow_list_word(&mut self, ty: &MirType) -> Result<WasmScalar, WasmError> {
        let Some(scalar) = scalar_of(ty) else {
            return self.fail(format!("`List` builtin result `{}` is not a scalar", type_name(ty)));
        };
        self.narrow_word(scalar);
        Ok(scalar)
    }

    // @sace-calls list_slot_of
    // @sace-calls emit_list_word
    /// Writes the multi-word `listGet(list, i)` element into `dst`.
    pub fn emit_list_get_into(&mut self, symbol: &str, args: &[MirExpr], ty: &MirType, dst: &MemLoc) -> Result<(), WasmError> {
        let ("sal_rt_list_get", [h, i]) = (symbol, args) else {
            return self.fail(format!("`{symbol}` does not produce a WASM aggregate `{}`", type_name(ty)));
        };
        self.list_slot_of(&h.ty)?;
        self.emit_list_word(h)?;
        self.emit_list_word(i)?;
        self.code.call_internal(LIST_ELEM_PTR);
        let at = self.fresh_local(ValType::I32);
        self.code.local_set(at);
        self.copy_bytes(&MemLoc::PtrLocal { idx: at, offset: 0 }, dst, self.mir.size_of(ty));
        Ok(())
    }

    // @sace-calls module_uses_heap
    /// Adds the heap's live buffers to a `sal_rt_live_allocations` host import result (the host
    /// counts only `Decimal` handles; `String`s count separately on both backends) in modules
    /// that use any heap family. Heap and `Decimal` errors need no merging: heap helpers trap in
    /// place and every `Decimal` import is followed by its own sticky-flag check. A namespaced
    /// extern (`ns::sal_rt_live_allocations`) imports the same bare symbol, so it merges too.
    pub fn add_heap_live_allocations(&mut self, callee: &str) {
        if sal_mir::mir::extern_symbol(callee) == "sal_rt_live_allocations" && super::heap_release::module_uses_heap(self.mir) {
            self.code.call_internal(RT_LIVE_ALLOCATIONS);
            self.code.op(0x7C);
        }
    }

    /// `true` when a slice view of this module may be list-backed.
    pub fn views_may_be_lists(&self) -> bool {
        module_slices_lists(self.mir)
    }

    // @sace-calls views_may_be_lists
    // @sace-calls list_slot
    /// `true` when a `sliceGet` of `elem` must branch on a list-backed view (a `List<elem>` can
    /// exist and this module slices lists); otherwise the array-only lowering applies.
    pub fn slice_get_may_be_list(&self, elem: &MirType) -> bool {
        self.views_may_be_lists() && self.list_slot(elem).is_ok()
    }

    // @sace-calls list_slot_of
    // @sace-calls emit_list_word
    // @sace-calls emit_list_sub_slice
    // @sace-calls views_may_be_lists
    /// `asSlice(list)` (always) and, in list-slicing modules, `subSlice` into `dst`; `Ok(false)`
    /// leaves every other view to the array-only lowering.
    pub fn emit_list_view_into(&mut self, op: ViewOp, args: &[MirExpr], dst: &MemLoc) -> Result<bool, WasmError> {
        match (op, args) {
            (ViewOp::AsSlice, [list]) if !matches!(list.ty, MirType::Array(..)) => {
                self.list_slot_of(&list.ty)?;
                let h = self.fresh_local(ValType::I64);
                self.emit_list_word(list)?;
                self.code.local_set(h);
                let off = self.push_loc_base(dst, VIEW_BASE);
                self.code.i64_const(0);
                self.code.store_val(ValType::I64, off);
                let off = self.push_loc_base(dst, VIEW_LEN);
                self.code.local_get(h);
                self.code.call_internal(LIST_LEN);
                self.code.store_val(ValType::I64, off);
                let off = self.push_loc_base(dst, VIEW_LIST);
                self.code.local_get(h);
                self.code.store_val(ValType::I64, off);
                Ok(true)
            }
            (ViewOp::SubSlice, [s, lo, hi]) if self.views_may_be_lists() => {
                self.emit_list_sub_slice(s, lo, hi, dst)?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    // @sace-calls emit_index
    // @sace-calls trap_exit
    // @sace-calls slice_word
    /// `subSlice(s, lo, hi)` of a view that may be list-backed: traps unless
    /// `0 <= lo <= hi <= len`, then shifts `base` by `lo` elements (bytes over an array, list
    /// indices over a list) and keeps the `list` word.
    fn emit_list_sub_slice(&mut self, s: &MirExpr, lo: &MirExpr, hi: &MirExpr, dst: &MemLoc) -> Result<(), WasmError> {
        let stride = match &s.ty {
            MirType::Slice(elem) => self.mir.size_of(elem),
            _ => 8,
        };
        let loc = self.agg_loc(s)?;
        let (base, len, list) = (self.fresh_local(ValType::I64), self.fresh_local(ValType::I64), self.fresh_local(ValType::I64));
        for (local, word) in [(base, VIEW_BASE), (len, VIEW_LEN), (list, VIEW_LIST)] {
            self.slice_word(&loc, word);
            self.code.local_set(local);
        }
        let (lo, hi) = (self.emit_index(lo)?, self.emit_index(hi)?);
        for (a, b) in [(lo, None), (hi, Some(lo)), (len, Some(hi))] {
            self.code.local_get(a);
            match b {
                Some(b) => self.code.local_get(b),
                None => self.code.i64_const(0),
            }
            self.code.op(0x53);
            let exit = self.trap_exit();
            trap_if_top(&mut self.code, exit);
        }
        self.code.local_get(base);
        self.code.local_get(lo);
        self.code.i64_const(i64::from(stride));
        self.code.i64_const(1);
        self.code.local_get(list);
        self.code.op(0x50); // i64.eqz
        self.code.op(0x1B); // select
        self.code.op(0x7E);
        self.code.op(0x7C);
        self.code.local_set(base);
        self.code.local_get(hi);
        self.code.local_get(lo);
        self.code.op(0x7D);
        self.code.local_set(len);
        for (word, local) in [(VIEW_BASE, base), (VIEW_LEN, len), (VIEW_LIST, list)] {
            let off = self.push_loc_base(dst, word);
            self.code.local_get(local);
            self.code.store_val(ValType::I64, off);
        }
        Ok(())
    }

    // @sace-calls list_slot
    // @sace-calls emit_index
    // @sace-calls trap_exit
    // @sace-calls slice_word
    // @sace-calls wasm_load_scalar
    /// Checked `sliceGet(s, i)` of a view that may be list-backed: the scalar element (`dst`
    /// `None`, `Ok(Some)`), or the aggregate element copied into `dst` (`Ok(None)`).
    pub fn emit_list_view_get(&mut self, s: &MirExpr, i: &MirExpr, ty: &MirType, dst: Option<&MemLoc>) -> Result<Option<WasmScalar>, WasmError> {
        let slot = self.list_slot(ty)?;
        let stride = self.mir.size_of(ty).cast_signed();
        let loc = self.agg_loc(s)?;
        let idx = self.emit_index(i)?;
        let exit = self.trap_exit();
        self.slice_word(&loc, VIEW_LEN);
        self.code.i64_const(0);
        self.code.op(0x53); // i64.lt_s
        trap_if_top(&mut self.code, exit);
        self.code.local_get(idx);
        self.slice_word(&loc, VIEW_LEN);
        self.code.op(0x5A); // i64.ge_u
        trap_if_top(&mut self.code, exit);
        let scalar = match (dst, slot) {
            (None, ListSlot::Word) => scalar_of(ty),
            (Some(_), ListSlot::Words { .. }) => None,
            _ => return self.fail(format!("`sliceGet` of `{}` elements is unsupported in WebAssembly 1.0", type_name(ty))),
        };
        let out = match scalar {
            Some(sc) => self.fresh_local(wasm_val_type(sc)),
            None => self.fresh_local(ValType::I32),
        };
        self.slice_word(&loc, VIEW_LIST);
        self.code.op(0x50);
        self.code.if_void();
        self.slice_word(&loc, VIEW_BASE);
        self.code.op(0xA7);
        self.code.local_get(idx);
        self.code.op(0xA7);
        self.code.i32_const(stride);
        self.code.op(0x6C);
        self.code.op(0x6A);
        if let Some(sc) = scalar {
            self.wasm_load_scalar(sc, 0);
        }
        self.code.local_set(out);
        self.code.else_();
        self.slice_word(&loc, VIEW_LIST);
        self.slice_word(&loc, VIEW_BASE);
        self.code.local_get(idx);
        self.code.op(0x7C);
        self.code.call_internal(LIST_ELEM_PTR);
        if let Some(sc) = scalar {
            self.code.load_val(ValType::I64, 0);
            self.narrow_word(sc);
        }
        self.code.local_set(out);
        self.code.end();
        match dst {
            Some(dst) => self.copy_bytes(&MemLoc::PtrLocal { idx: out, offset: 0 }, dst, self.mir.size_of(ty)),
            None => self.code.local_get(out),
        }
        Ok(scalar)
    }
}
