//! Phase 1.1.2 lowering for WebAssembly 1.0: the structural hash helpers `sal_rt_hash_init` /
//! `sal_rt_hash_mix` inlined as `i64` arithmetic (bit-identical to `runtime::own`), and
//! zero-allocation array-backed `Slice<T>` views over scalar elements, laid out as the
//! `SAL-MIR` view `{ base, len, list }` (`base` is the linear-memory address of element 0 and
//! `list` is always 0). Features that need the SAL heap runtime (`Own` boxes, typed containers,
//! `List` backed slices and `StrSlice`) fail closed, because WebAssembly 1.0 builds do not link it.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::layout::type_name;
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, scalar_of, wasm_val_type};
use super::WasmError;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirType, ViewOp};
use sal_core::numeric::IntWidth;

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const GOLDEN_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
const MIX_STEPS: [(i64, u64); 2] = [(30, 0xbf58_476d_1ce4_e5b9), (27, 0x94d0_49bb_1331_11eb)];

/// Byte offsets of the `SAL-MIR` slice view words.
const BASE: u32 = 0;

const LEN: u32 = 8;
const LIST: u32 = 16;

/// Builtins backed by the SAL heap runtime, rejected by name prefix.
const HEAP_PREFIXES: &[&str] = &["own", "unbox", "list", "map", "set", "queue", "pool", "asStrSlice", "strSlice", "strSubSlice"];

/// Builtin name of a `StrSlice` view operation.
const fn str_view_name(op: ViewOp) -> &'static str {
    match op {
        ViewOp::AsStrSlice => "asStrSlice",
        ViewOp::StrSubSlice => "strSubSlice",
        ViewOp::StrByteAt => "strSliceByteAt",
        ViewOp::StrLength => "strSliceLength",
        _ => "strSliceEquals",
    }
}

impl WasmEmitter<'_> {
    /// `name` needs the heap runtime: heap builtins fail closed, others are unknown call targets.
    pub fn heap_fail<T>(&self, name: &str) -> Result<T, WasmError> {
        if name == "Own" || HEAP_PREFIXES.iter().any(|p| name.starts_with(p)) {
            return self.fail(format!(
                "`{name}` needs the SAL heap runtime (`Own` boxes, containers, `List` slices, `StrSlice`), \
                 which WebAssembly 1.0 builds do not link"
            ));
        }
        self.fail(format!("unknown call target `{name}`"))
    }

    // @sace-calls heap_fail
    // @sace-calls str_view_name
    /// Fails closed when `value` itself is a heap-runtime operation; `Ok(())` otherwise.
    pub fn reject_heap_value(&self, value: &MirExpr) -> Result<(), WasmError> {
        match &value.kind {
            MirExprKind::Runtime { symbol, .. } if !super::decimal::is_wasm_dec_symbol(symbol) => {
                let name = sal_core::builtins::BUILTIN_SPECS.iter().find(|s| s.rt_symbol == *symbol).map_or(symbol.as_str(), |s| s.name);
                if HEAP_PREFIXES.iter().any(|p| name.starts_with(p)) { self.heap_fail(name) } else { Ok(()) }
            }
            MirExprKind::OwnNew(_) => self.heap_fail("own"),
            MirExprKind::Unbox { .. } => self.heap_fail("unbox"),
            MirExprKind::DeepClone(_) => self.heap_fail("Own"),
            MirExprKind::View { op: op @ (ViewOp::AsStrSlice | ViewOp::StrSubSlice | ViewOp::StrByteAt | ViewOp::StrLength | ViewOp::StrEquals), .. } => {
                self.heap_fail(str_view_name(*op))
            }
            _ => Ok(()),
        }
    }

    // @sace-calls xor_shift
    /// Inlines `sal_rt_hash_init()` / `sal_rt_hash_mix(acc, word)`; `Ok(None)` for other callees.
    pub fn emit_hash_builtin(&mut self, callee: &str, args: &[MirArg]) -> Result<Option<WasmScalar>, WasmError> {
        let word = WasmScalar::Int(IntWidth::UInt64);
        match (callee, args) {
            ("sal_rt_hash_init", []) => self.code.i64_const(FNV_OFFSET_BASIS.cast_signed()),
            ("sal_rt_hash_mix", [MirArg::Value(acc), MirArg::Value(value)]) => {
                for arg in [acc, value] {
                    if wasm_val_type(self.emit_scalar(arg)?) != ValType::I64 {
                        return self.fail("`sal_rt_hash_mix` operands must be 64-bit words");
                    }
                }
                let folded = self.fresh_local(ValType::I64);
                self.code.local_set(folded);
                self.code.i64_const(FNV_PRIME.cast_signed());
                self.code.op(0x7E);
                self.code.local_get(folded);
                self.code.i64_const(GOLDEN_GAMMA.cast_signed());
                self.code.op(0x7C);
                self.code.op(0x85);
                for (shift, mul) in MIX_STEPS {
                    self.xor_shift(folded, shift);
                    self.code.i64_const(mul.cast_signed());
                    self.code.op(0x7E);
                }
                self.xor_shift(folded, 31);
            }
            ("sal_rt_hash_init" | "sal_rt_hash_mix", _) => return self.fail(format!("arity mismatch calling `{callee}`")),
            _ => return Ok(None),
        }
        Ok(Some(word))
    }

    /// `z ^ (z >> shift)` (logical) for the `i64` on top of the stack, using local `z`.
    fn xor_shift(&mut self, z: u32, shift: i64) {
        self.code.local_set(z);
        self.code.local_get(z);
        self.code.local_get(z);
        self.code.i64_const(shift);
        self.code.op(0x88);
        self.code.op(0x85);
    }

    // @sace-calls slice_word
    // @sace-calls emit_index
    // @sace-calls heap_fail
    // @sace-calls str_view_name
    // @sace-calls wasm_load_scalar
    // @sace-calls trap_exit
    /// `sliceLength` / `sliceGet` over array-backed slices; `StrSlice` operations fail closed.
    pub fn emit_view_scalar(&mut self, op: ViewOp, args: &[MirExpr], ty: &MirType) -> Result<WasmScalar, WasmError> {
        match (op, args) {
            (ViewOp::SliceLength, [s]) => {
                let loc = self.agg_loc(s)?;
                self.slice_word(&loc, LEN);
                self.code.i64_const(0);
                self.code.op(0x53);
                let exit = self.trap_exit();
                trap_if_top(&mut self.code, exit);
                self.slice_word(&loc, LEN);
                Ok(WasmScalar::Int(IntWidth::Int64))
            }
            (ViewOp::SliceGet, [s, i]) => {
                let Some(elem) = scalar_of(ty) else {
                    return self.fail(format!("`sliceGet` of `{}` elements is unsupported in WebAssembly 1.0", type_name(ty)));
                };
                let loc = self.agg_loc(s)?;
                let idx = self.emit_index(i)?;
                let at = self.checked_elem_loc(&loc, ty, None, idx);
                self.push_mem_addr(&at);
                self.wasm_load_scalar(elem, 0);
                Ok(elem)
            }
            (ViewOp::AsSlice | ViewOp::SubSlice | ViewOp::SliceGet | ViewOp::SliceLength, _) => {
                self.fail(format!("slice view `{op:?}` used as a scalar in WebAssembly 1.0"))
            }
            _ => self.heap_fail(str_view_name(op)),
        }
    }

    /// Pushes one `i64` word of the slice view at `loc`.
    pub(super) fn slice_word(&mut self, loc: &MemLoc, word: u32) {
        let off = self.push_loc_base(loc, word);
        self.code.load_val(ValType::I64, off);
    }

    // @sace-calls slice_word
    // @sace-calls emit_index
    // @sace-calls agg_loc
    // @sace-calls trap_exit
    /// Writes `asSlice(array)` / `subSlice(slice, lo, hi)` into `dst`.
    pub fn emit_view_into(&mut self, op: ViewOp, args: &[MirExpr], dst: &MemLoc) -> Result<(), WasmError> {
        let (base, len) = (self.fresh_local(ValType::I64), self.fresh_local(ValType::I64));
        match (op, args) {
            (ViewOp::AsSlice, [array]) => {
                let count = match &array.ty {
                    MirType::Array(_, count) => *count,
                    _ => return self.fail("`asSlice` over a `List` needs the SAL heap runtime, which WebAssembly 1.0 builds do not link"),
                };
                let loc = self.agg_loc(array)?;
                self.push_mem_addr(&loc);
                self.code.op(0xAD);
                self.code.local_set(base);
                self.code.i64_const(i64::try_from(count).unwrap_or(i64::MAX));
                self.code.local_set(len);
            }
            (ViewOp::SubSlice, [s, lo, hi]) => {
                let stride = match &s.ty {
                    MirType::Slice(elem) => self.mir.size_of(elem),
                    _ => 8,
                };
                let loc = self.agg_loc(s)?;
                self.slice_word(&loc, LIST);
                self.code.op(0x50);
                self.code.op(0x45);
                let exit = self.trap_exit();
                trap_if_top(&mut self.code, exit);
                for (local, word) in [(base, BASE), (len, LEN)] {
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
                self.code.op(0x7E);
                self.code.op(0x7C);
                self.code.local_set(base);
                self.code.local_get(hi);
                self.code.local_get(lo);
                self.code.op(0x7D);
                self.code.local_set(len);
            }
            _ => return self.fail(format!("`{op:?}` does not produce a slice view")),
        }
        for (word, local) in [(BASE, Some(base)), (LEN, Some(len)), (LIST, None)] {
            let off = self.push_loc_base(dst, word);
            match local {
                Some(local) => self.code.local_get(local),
                None => self.code.i64_const(0),
            }
            self.code.store_val(ValType::I64, off);
        }
        Ok(())
    }
}
