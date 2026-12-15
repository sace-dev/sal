//! `sal_rt_*` runtime imports and read-only byte literals for Cranelift JIT and AOT lowering.
//!
//! Every runtime symbol is imported once per Cranelift module with the C signature of its
//! `RT_MANIFEST` entry (no call site states an arity or type of its own). String and
//! `Decimal128` literal bytes are emitted once per distinct byte string as private data
//! (`Preemptible` in the JIT so they are reached through the GOT with long-range relocations,
//! `Local` in AOT objects) and materialized through the runtime.

use super::JitError;
use super::lower::FnLowerer;
use cranelift_codegen::ir::{AbiParam, InstBuilder, Type, Value, types};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module as ClifModule};
use sal_mir::rt_manifest::{RtTy, rt_symbol};
use std::collections::BTreeMap;

/// Cranelift type of a C-ABI runtime type (`None` for `void`).
const fn clif_rt_ty(ty: RtTy, ptr_ty: Type) -> Option<Type> {
    match ty {
        RtTy::I64 => Some(types::I64),
        RtTy::Ptr => Some(ptr_ty),
        RtTy::F64 => Some(types::F64),
        RtTy::Void => None,
    }
}

// @sace-calls clif_rt_ty
// @sace-calls rt_symbol
/// Cranelift `(params, ret)` of runtime `symbol` from its `RT_MANIFEST` entry (`None` unless
/// it is a value-returning `sal_rt_*` export).
pub(super) fn clif_rt_sig(symbol: &str, ptr_ty: Type) -> Option<(Vec<Type>, Type)> {
    let spec = rt_symbol(symbol)?;
    let params = spec.params.iter().map(|&t| clif_rt_ty(t, ptr_ty)).collect::<Option<Vec<_>>>()?;
    Some((params, clif_rt_ty(spec.ret, ptr_ty)?))
}

/// Per-module cache of runtime imports and literal data objects.
pub(crate) struct BuiltinCache {
    imports: BTreeMap<String, FuncId>,
    data: BTreeMap<Vec<u8>, DataId>,
    data_linkage: Linkage,
}

impl BuiltinCache {
    #[must_use]
    pub fn new(data_linkage: Linkage) -> Self {
        Self { imports: BTreeMap::new(), data: BTreeMap::new(), data_linkage }
    }

    /// Import `symbol` with C signature `(params) -> ret` (declared once per module).
    pub fn import<M: ClifModule>(&mut self, module: &mut M, symbol: &str, params: &[Type], ret: Type) -> Result<FuncId, String> {
        if let Some(&id) = self.imports.get(symbol) {
            return Ok(id);
        }
        let mut sig = module.make_signature();
        sig.params.extend(params.iter().map(|&t| AbiParam::new(t)));
        sig.returns.push(AbiParam::new(ret));
        let id = module.declare_function(symbol, Linkage::Import, &sig).map_err(|e| format!("import `{symbol}`: {e}"))?;
        self.imports.insert(symbol.to_string(), id);
        Ok(id)
    }

    /// Read-only data object holding `bytes` (one per distinct byte string).
    pub fn bytes_data<M: ClifModule>(&mut self, module: &mut M, bytes: &[u8]) -> Result<DataId, String> {
        if let Some(&id) = self.data.get(bytes) {
            return Ok(id);
        }
        let name = format!("__sal_str_{}", self.data.len());
        let id = module
            .declare_data(&name, self.data_linkage, false, false)
            .map_err(|e| format!("declare data `{name}`: {e}"))?;
        let mut desc = DataDescription::new();
        desc.define(bytes.to_vec().into_boxed_slice());
        module.define_data(id, &desc).map_err(|e| format!("define data `{name}`: {e}"))?;
        self.data.insert(bytes.to_vec(), id);
        Ok(id)
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls import
    // @sace-calls clif_rt_sig
    // @sace-calls lower_err
    /// Call the runtime `symbol` as `(params) -> ret`, which must be exactly its `RT_MANIFEST`
    /// C signature (a mismatched call site is a lowering error, never a miscompile).
    pub fn rt_typed(&mut self, symbol: &str, args: &[Value], params: &[Type], ret: Type) -> Result<Value, JitError> {
        let matches = clif_rt_sig(symbol, self.env.ptr_ty).is_some_and(|(p, r)| p == params && r == ret);
        if !matches || args.len() != params.len() {
            return self.err(format!("runtime `{symbol}` call does not match its RT_MANIFEST signature"));
        }
        let id = self.cache.import(self.module, symbol, params, ret).map_err(|m| self.lower_err(m))?;
        let fref = self.module.declare_func_in_func(id, self.b.func);
        let call = self.b.ins().call(fref, args);
        match self.b.inst_results(call).first() {
            Some(v) => Ok(*v),
            None => self.err(format!("runtime `{symbol}` returned no value")),
        }
    }

    // @sace-calls bytes_data
    // @sace-calls lower_err
    // @sace-calls rt
    /// `symbol(ptr, len)` over literal `bytes` (a null pointer for the empty literal).
    pub fn bytes_literal(&mut self, symbol: &str, bytes: &[u8]) -> Result<Value, JitError> {
        let ptr_ty = self.env.ptr_ty;
        let ptr = if bytes.is_empty() {
            self.b.ins().iconst(ptr_ty, 0)
        } else {
            let id = self.cache.bytes_data(self.module, bytes).map_err(|m| self.lower_err(m))?;
            let gv = self.module.declare_data_in_func(id, self.b.func);
            self.b.ins().symbol_value(ptr_ty, gv)
        };
        let Ok(len) = i64::try_from(bytes.len()) else {
            return self.err("literal exceeds i64 byte length");
        };
        let len = self.b.ins().iconst(types::I64, len);
        self.rt(symbol, &[ptr, len])
    }

    /// A `Decimal128` literal handle: exact `i64` text through `sal_rt_dec_from_int`, any
    /// other text through `sal_rt_dec_from_str`; traps on a runtime error.
    // @sace-calls bytes_literal
    // @sace-calls rt
    pub fn dec_literal(&mut self, raw: &str) -> Result<Value, JitError> {
        let handle = match raw.parse::<i64>() {
            Ok(v) => {
                let n = self.b.ins().iconst(types::I64, v);
                self.rt("sal_rt_dec_from_int", &[n])?
            }
            Err(_) => self.bytes_literal("sal_rt_dec_from_str", raw.as_bytes())?,
        };
        self.check_rt_error()?;
        Ok(handle)
    }

    // @sace-calls rt
    /// `sal_rt_dec_from_f64(v)` (`v` already widened to `f64`).
    pub fn dec_from_f64(&mut self, v: Value) -> Result<Value, JitError> {
        let h = self.rt("sal_rt_dec_from_f64", &[v])?;
        self.check_rt_error()?;
        Ok(h)
    }

    // @sace-calls rt
    /// `sal_rt_dec_to_f64(h)`.
    pub fn dec_to_f64(&mut self, h: Value) -> Result<Value, JitError> {
        self.rt("sal_rt_dec_to_f64", &[h])
    }
}
