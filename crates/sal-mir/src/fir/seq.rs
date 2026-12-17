//! `FIR` 3.2 sequences: pure `String`, `Bytes` and `List<T>` (`T` an integer or `Bool`) lowered
//! to immutable values with exact safety sites.
//!
//! The runtime updates `Bytes` / `List` handles in place (`bytesPush`, `listSet`, ...) and a plain
//! copy (`let ys = xs`) shares the handle, so value semantics hold only for a local no other
//! binding can reach (`seq_alias.rs`): an in-place update or `edit` of a local that may share its
//! handle fails closed, and so does a `take` of a handle (the callee may update it in place while
//! a caller copy still reads it). An all-zero handle is not an empty sequence at run time (it is
//! stale), so `Zero` of a sequence type fails too.

use super::expr::{Builder, Env, fir_type};
use super::lower::{FnCx, internal, unsupported};
use super::{FirError, FirExpr, FirLit, FirPrim, FirType};
use crate::mir::sites::{SiteKind, cast_can_fault, site_addr};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirPlace, MirType};
use crate::spec::SpecModule;
use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;

/// Longest string literal (bytes) lowered to a `FIR` value.
const MAX_STR_LIT: usize = 256;

/// The `FIR` type of a `String`, `Bytes` or `List<T>`.
pub(super) fn fir_seq_type(ty: &MirType) -> Result<FirType, String> {
    match ty {
        MirType::String => Ok(FirType::String),
        MirType::Bytes => Ok(FirType::Bytes),
        MirType::Container(name, elems) if name == "List" => match elems.as_slice() {
            [e @ (MirType::Int(_) | MirType::Bool)] => Ok(FirType::List(Box::new(fir_type(e)?))),
            [e] => Err(format!("`List` of {e:?} (FIR 3.2 lists hold integers or `Bool`)")),
            _ => Err("a malformed `List` type".to_string()),
        },
        MirType::Container(name, _) => Err(format!("runtime container `{name}`")),
        other => Err(format!("{other:?} as a sequence")),
    }
}

/// Element type of a sequence (`UInt8` for `String` / `Bytes`).
fn seq_elem(ty: &FirType) -> Option<FirType> {
    match ty {
        FirType::String | FirType::Bytes => Some(FirType::Int(IntWidth::UInt8)),
        FirType::List(e) => Some((**e).clone()),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SeqOp { New, Len, Get, Set, Push, Slice, Eq }

/// Supported runtime builtins and their operand count (the sequence included).
fn seq_op(symbol: &str) -> Option<(SeqOp, usize)> {
    Some(match symbol {
        "sal_rt_list_new" | "sal_rt_bytes_new" => (SeqOp::New, 0),
        "sal_rt_list_len" | "sal_rt_bytes_len" | "sal_rt_str_len" => (SeqOp::Len, 1),
        "sal_rt_list_get" | "sal_rt_bytes_get" | "sal_rt_str_byte_at" => (SeqOp::Get, 2),
        "sal_rt_list_set" | "sal_rt_list_set_unique" | "sal_rt_bytes_set" => (SeqOp::Set, 3),
        "sal_rt_list_push" | "sal_rt_list_push_unique" | "sal_rt_bytes_push" => (SeqOp::Push, 2),
        "sal_rt_bytes_slice" => (SeqOp::Slice, 3),
        "sal_rt_str_eq" => (SeqOp::Eq, 2),
        _ => return None,
    })
}

// @sace-calls seq_op
/// The local an in-place builtin (`listSet` / `listPush` / `bytesSet` / `bytesPush`) updates:
/// a branch joins it and a loop carries it like an assignment (else the update would be lost).
pub(super) fn seq_updated_local(e: &MirExpr) -> Option<&str> {
    let MirExprKind::Runtime { symbol, args, .. } = &e.kind else { return None };
    match (seq_op(symbol)?.0, args.first().map(|a| &a.kind)) {
        (SeqOp::Set | SeqOp::Push, Some(MirExprKind::Local(local))) => Some(local),
        _ => None,
    }
}

fn prim(op: FirPrim, args: Vec<FirExpr>) -> FirExpr { FirExpr::Prim { op, args } }

/// `true` if a value of `ty` reaches a sequence handle (`strings`: `String` too, else only the
/// in-place mutable `Bytes` / `List` / other runtime containers). Unknown names count.
pub(super) fn mir_has_seq(spec: &SpecModule, ty: &MirType, strings: bool, seen: &mut BTreeSet<String>) -> bool {
    match ty {
        MirType::Bytes | MirType::Container(..) => true,
        MirType::String => strings,
        MirType::Array(e, _) | MirType::Slice(e) | MirType::Own(e) => mir_has_seq(spec, e, strings, seen),
        MirType::Record(n) => seen.insert(n.clone())
            && spec.mir.records.get(n).is_none_or(|r| r.fields.iter().any(|f| mir_has_seq(spec, &f.ty, strings, seen))),
        MirType::Choice(n) => seen.insert(n.clone())
            && spec.mir.choices.get(n).is_none_or(|c| c.variants.iter().flat_map(|v| &v.fields).any(|f| mir_has_seq(spec, &f.ty, strings, seen))),
        _ => false,
    }
}

// @sace-calls mir_has_seq
/// Rejects `f` when an `ensures` snapshot `old(e)` may hold the runtime handle of an `edit` or
/// `take` sequence parameter: the runtime snapshots the handle, not its contents, so an in-place
/// update shows through `old(b)` (`old(bytesLength(b))` snapshots an `Int` and stays exact). The
/// checker keeps `read` handles read-only.
pub(super) fn fir_old_snapshots(spec: &SpecModule, f: &MirFunction) -> Result<(), FirError> {
    if spec.contract(&f.name).is_some_and(|c| c.old_opaque)
        && f.params.iter().any(|p| p.mode != ParamMode::Read && mir_has_seq(spec, &p.ty, false, &mut BTreeSet::new()))
    {
        return Err(unsupported(&f.name, "`old(..)` of a value that may hold an `edit` / `take` sequence's runtime handle"));
    }
    Ok(())
}

impl FnCx<'_> {
    // @sace-calls seq_shared_locals
    /// `true` if `local` of the MIR function being lowered (`seq_scope`) may share a mutable
    /// handle (computed once per function by `seq_alias.rs`; an unknown scope shares everything).
    fn seq_is_shared(&mut self, local: &str) -> bool {
        if !self.seq_shared.contains_key(&self.seq_scope) {
            let Some(f) = self.spec.mir.function(&self.seq_scope) else { return true };
            let shared = super::seq_alias::seq_shared_locals(self.spec, f);
            self.seq_shared.insert(self.seq_scope.clone(), shared);
        }
        self.seq_shared.get(&self.seq_scope).is_none_or(|shared| shared.contains(local))
    }

    // @sace-calls mir_has_seq
    /// `Zero` of `ty`: a sequence handle there would be stale at run time, so it fails closed.
    pub(super) fn fir_zero(&self, ty: &MirType) -> Result<FirExpr, FirError> {
        if mir_has_seq(self.spec, ty, true, &mut BTreeSet::new()) {
            return Err(unsupported(&self.fn_name, "the all-zero value of a sequence type"));
        }
        Ok(FirExpr::Default(self.ty(ty)?))
    }

    /// A string literal: its UTF-8 bytes pushed onto the empty `String`.
    pub(super) fn fir_str_lit(&self, text: &str) -> Result<FirExpr, FirError> {
        if text.len() > MAX_STR_LIT {
            return Err(unsupported(&self.fn_name, format!("a string literal longer than {MAX_STR_LIT} bytes")));
        }
        let byte = |v: u8| FirExpr::Lit(FirLit::Int(i128::from(v), IntWidth::UInt8));
        Ok(text.bytes().fold(FirExpr::Default(FirType::String), |s, v| prim(FirPrim::SeqPush, vec![s, byte(v)])))
    }

    // @sace-calls seq_is_shared
    /// The local an in-place update writes back to; rejected unless it is unshared.
    fn fir_seq_target(&mut self, handle: &MirExpr) -> Result<MirPlace, FirError> {
        let MirExprKind::Local(local) = &handle.kind else {
            return Err(unsupported(&self.fn_name, "an in-place sequence update of a non-local"));
        };
        if self.cond_depth > 0 {
            return Err(unsupported(&self.fn_name, "an in-place sequence update inside a short-circuit operand"));
        }
        if self.seq_is_shared(local) {
            return Err(unsupported(&self.fn_name, format!("an in-place update of `{local}`, whose runtime handle may be shared")));
        }
        Ok(MirPlace { local: local.clone(), fields: Vec::new(), ty: handle.ty.clone() })
    }

    // @sace-calls seq_op
    // @sace-calls seq_elem
    // @sace-calls fir_seq_target
    // @sace-calls fir_lower_expr
    // @sace-calls atom
    // @sace-calls fir_check
    // @sace-calls site_addr
    // @sace-calls fir_assign_place
    // @sace-calls fir_read_place
    // @sace-calls cast_can_fault
    // @sace-calls fir_fresh_operands
    /// A runtime sequence builtin: operands in order, then its `Runtime` site (bounds for reads
    /// and slices, `true` where only a stale handle could trap), then the value or update.
    pub(super) fn fir_seq_runtime(&mut self, e: &MirExpr, symbol: &str, args: &[MirExpr], b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        let check_error = matches!(e.kind, MirExprKind::Runtime { check_error: true, .. });
        let (op, arity) = seq_op(symbol).ok_or_else(|| unsupported(&self.fn_name, format!("runtime builtin `{symbol}`")))?;
        if args.len() != arity {
            return Err(internal(&self.fn_name, format!("`{symbol}` takes {arity} operand(s), got {}", args.len())));
        }
        if op == SeqOp::New {
            return Ok(FirExpr::Default(self.ty(&e.ty)?));
        }
        self.fir_fresh_operands(&args.iter().map(|a| (Some(a), None::<&str>)).collect::<Vec<_>>())?;
        let seq_ty = self.ty(&args[0].ty)?;
        let elem = seq_elem(&seq_ty).ok_or_else(|| internal(&self.fn_name, format!("`{symbol}` on {seq_ty:?}")))?;
        let target = if matches!(op, SeqOp::Set | SeqOp::Push) { Some(self.fir_seq_target(&args[0])?) } else { None };
        let mut vals = Vec::with_capacity(arity);
        for (i, a) in args.iter().enumerate() {
            let ty = self.ty(&a.ty)?;
            let stored = (op == SeqOp::Set && i == 2) || (op == SeqOp::Push && i == 1);
            if stored && ty != elem {
                return Err(internal(&self.fn_name, format!("`{symbol}` stores {ty:?} into a sequence of {elem:?}")));
            }
            let v = self.fir_lower_expr(a, b, env)?;
            vals.push(b.atom(self, v, ty, "$seq"));
        }
        let ok = match op {
            SeqOp::Get => Some(prim(FirPrim::SeqIndexOk, vals[..2].to_vec())),
            SeqOp::Slice => Some(prim(FirPrim::SeqSliceOk, vals.clone())),
            _ => None,
        };
        match (check_error, ok) {
            (true, ok) => self.fir_check(b, site_addr(e), SiteKind::Runtime, 0, ok.unwrap_or(FirExpr::Lit(FirLit::Bool(true))))?,
            (false, Some(_)) => return Err(unsupported(&self.fn_name, format!("`{symbol}` without its runtime error check"))),
            (false, None) => {}
        }
        Ok(match (op, target) {
            (SeqOp::Len, _) => prim(FirPrim::SeqLen, vals),
            (SeqOp::Eq, _) => prim(FirPrim::SeqEq, vals),
            (SeqOp::Slice, _) => prim(FirPrim::SeqSlice, vals),
            (SeqOp::Get, _) => {
                let got = prim(FirPrim::SeqGet, vals);
                match (elem, self.ty(&e.ty)?) {
                    (a, r) if a == r => got,
                    (FirType::Int(from), FirType::Int(to)) if !cast_can_fault(&MirType::Int(from), &MirType::Int(to)) => {
                        prim(FirPrim::Cast { from, to }, vec![got])
                    }
                    (a, r) => return Err(internal(&self.fn_name, format!("`{symbol}` reads {a:?} as {r:?}"))),
                }
            }
            (SeqOp::Set, Some(place)) => {
                let ok = prim(FirPrim::SeqIndexOk, vals[..2].to_vec());
                self.fir_assign_place(&place, prim(FirPrim::SeqSet, vals), b, env)?;
                ok
            }
            (SeqOp::Push, Some(place)) => {
                self.fir_assign_place(&place, prim(FirPrim::SeqPush, vals), b, env)?;
                prim(FirPrim::SeqLen, vec![self.fir_read_place(&place, env)?])
            }
            _ => return Err(internal(&self.fn_name, format!("`{symbol}` lowering"))),
        })
    }

    // @sace-calls fir_seq_type
    // @sace-calls fir_lower_expr
    // @sace-calls atom
    // @sace-calls seq_is_shared
    // @sace-calls mir_has_seq
    // @sace-calls fir_fresh_operands
    /// Derived `==` on two sequences is [`FirPrim::SeqEq`] (`Some`); for any other call, rejects
    /// an `edit` argument whose runtime handle may be shared and any `take` of a mutable handle
    /// (the callee may update it in place under a caller copy), then defers to the caller (`None`).
    pub(super) fn fir_seq_call(&mut self, callee: &str, args: &[MirArg], b: &mut Builder, env: &mut Env) -> Result<Option<FirExpr>, FirError> {
        let ops: Vec<_> = args.iter().map(|a| match a { MirArg::Value(v) => (Some(v), None), MirArg::Place(p) => (None, Some(p.local.as_str())) }).collect();
        self.fir_fresh_operands(&ops)?;
        if callee.starts_with("__sal_eq_")
            && let [MirArg::Value(l), MirArg::Value(r)] = args
            && l.ty == r.ty
            && let Ok(ty) = fir_seq_type(&l.ty)
        {
            let a = self.fir_lower_expr(l, b, env)?;
            let a = b.atom(self, a, ty.clone(), "$lhs");
            let c = self.fir_lower_expr(r, b, env)?;
            let c = b.atom(self, c, ty, "$rhs");
            return Ok(Some(prim(FirPrim::SeqEq, vec![a, c])));
        }
        let params = self.spec.mir.function(callee).map(|f| f.params.as_slice()).unwrap_or_default();
        for (i, arg) in args.iter().enumerate() {
            let ty = match arg { MirArg::Value(v) => &v.ty, MirArg::Place(p) => &p.ty };
            if params.get(i).is_some_and(|p| p.mode == ParamMode::Take) && mir_has_seq(self.spec, ty, false, &mut BTreeSet::new()) {
                return Err(unsupported(&self.fn_name, format!("a `take` of a mutable sequence handle by `{callee}`, which may update it in place")));
            }
            if let MirArg::Place(p) = arg
                && mir_has_seq(self.spec, &p.ty, false, &mut BTreeSet::new())
                && self.seq_is_shared(&p.local)
            {
                return Err(unsupported(&self.fn_name, format!("an `edit` of `{}`, whose runtime handle may be shared", p.local)));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::{SeqOp, fir_seq_type, seq_elem, seq_op};
    use crate::fir::FirType;
    use crate::mir::MirType;
    use sal_core::numeric::IntWidth;

    #[test]
    fn sequence_types_and_builtins_are_a_closed_table() {
        let list = |e: MirType| MirType::Container("List".to_string(), vec![e]);
        assert_eq!(fir_seq_type(&MirType::Bytes), Ok(FirType::Bytes));
        assert_eq!(fir_seq_type(&MirType::String), Ok(FirType::String));
        assert_eq!(fir_seq_type(&list(MirType::Bool)), Ok(FirType::List(Box::new(FirType::Bool))));
        assert!(fir_seq_type(&list(MirType::Bytes)).is_err(), "nested sequences fail closed");
        assert!(fir_seq_type(&list(MirType::Record("R".to_string()))).is_err());
        assert!(fir_seq_type(&MirType::Container("Map".to_string(), vec![MirType::Bool, MirType::Bool])).is_err());
        assert_eq!(seq_elem(&FirType::Bytes), Some(FirType::Int(IntWidth::UInt8)));
        assert!(seq_op("sal_rt_list_get").is_some_and(|(op, n)| op == SeqOp::Get && n == 2));
        for unsupported in ["sal_rt_str_slice", "sal_rt_str_concat", "sal_rt_list_clone", "sal_rt_bytes_append", "sal_rt_bytes_to_str"] {
            assert!(seq_op(unsupported).is_none(), "{unsupported}");
        }
    }
}
