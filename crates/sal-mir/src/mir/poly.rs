//! Polymorphic built-ins left after monomorphization: `own` / `unbox`, the zero-allocation
//! `Slice` / `StrSlice` views, and the core runtime builtins over legacy `Int` handles or typed
//! `List` / `Map` / `Set` / `Queue` / `Pool` / `Id` containers.
//!
//! Typed container calls are ordinary `sal_rt_*` calls whose element words are converted to /
//! from the element type (sign/zero extension, `Float` bit casts). Getters that report bad
//! indices, missing keys or empty queues through the runtime's sticky error flag check it
//! right after the call and trap.

use super::lower::FnLower;
use super::scope::is_borrowed;
use super::{MirError, MirExpr, MirExprKind, MirType, ScalarRepr, ViewOp};
use sal_core::ast::{CallArg, TypeExpr};
use sal_core::builtins::lookup_builtin;
use sal_core::checker::builtin_fn_sig;
use sal_core::numeric::IntWidth;

const INT64: MirType = MirType::Int(IntWidth::Int64);

/// Builtins whose runtime implementation reports out-of-bounds / missing / empty via the
/// sticky error flag (checked right after the call).
const CHECKED_BUILTINS: &[&str] = &[
    "bytesGet", "listGet", "mapGet", "poolGet", "stringByteAt", "stringSlice", "mapKeyAt", "mapValAt",
    "setGetAt", "queuePop", "queuePeek",
];

/// `(builtin, container family, roles)`: one role letter per parameter followed by the result
/// role (`C` container, `E` element / value, `K` key, `I` `Int`, `B` `Bool`, `D` pool `Id`).
const CONTAINER_ROLES: &[(&str, &str, &str)] = &[
    ("listNew", "List", "C"), ("listClone", "List", "CC"), ("listDrop", "List", "CB"), ("listRefCount", "List", "CI"),
    ("listPush", "List", "CEI"), ("listLength", "List", "CI"), ("listGet", "List", "CIE"), ("listSet", "List", "CIEB"),
    ("mapNew", "Map", "C"), ("mapClone", "Map", "CC"), ("mapDrop", "Map", "CB"), ("mapRefCount", "Map", "CI"),
    ("mapSet", "Map", "CKEI"), ("mapGet", "Map", "CKE"), ("mapHas", "Map", "CKB"), ("mapLength", "Map", "CI"),
    ("mapRemove", "Map", "CKB"), ("mapKeyAt", "Map", "CIK"), ("mapValAt", "Map", "CIE"),
    ("setNew", "Set", "C"), ("setClone", "Set", "CC"), ("setDrop", "Set", "CB"), ("setRefCount", "Set", "CI"),
    ("setInsert", "Set", "CEI"), ("setContains", "Set", "CEB"), ("setRemove", "Set", "CEB"), ("setLength", "Set", "CI"),
    ("setGetAt", "Set", "CIE"),
    ("queueNew", "Queue", "C"), ("queueClone", "Queue", "CC"), ("queueDrop", "Queue", "CB"), ("queueRefCount", "Queue", "CI"),
    ("queuePush", "Queue", "CEI"), ("queuePop", "Queue", "CE"), ("queuePeek", "Queue", "CE"), ("queueLength", "Queue", "CI"),
    ("poolNew", "Pool", "C"), ("poolNewBounded", "Pool", "IC"), ("poolAlloc", "Pool", "CED"), ("poolGet", "Pool", "CDE"),
    ("poolSet", "Pool", "CDEB"), ("poolFree", "Pool", "CDB"), ("poolIsLive", "Pool", "CDB"), ("poolLength", "Pool", "CI"),
    ("poolCapacity", "Pool", "CI"),
];

/// The type a role letter denotes for `container` (a [`MirType::Container`]).
fn role_type(role: u8, container: &MirType) -> MirType {
    let args = match container {
        MirType::Container(_, args) => args.as_slice(),
        _ => &[],
    };
    let (key, elem) = match args {
        [k, v] => (k.clone(), v.clone()),
        [t] => (t.clone(), t.clone()),
        _ => (INT64, INT64),
    };
    match role {
        b'C' => container.clone(),
        b'E' => elem,
        b'K' => key,
        b'B' => MirType::Bool,
        b'D' => MirType::Container("Id".to_string(), vec![elem]),
        _ => INT64,
    }
}

impl FnLower<'_, '_> {
    // @sace-calls arg_value
    // @sace-calls owned_value
    // @sace-calls read_value
    /// Lower a call / constructor argument against `expected`: into an owning position
    /// (`sink`, e.g. a `take` parameter or a field) or a read position.
    pub(super) fn typed_arg(&mut self, arg: &CallArg, expected: &MirType, what: &str, sink: bool) -> Result<MirExpr, MirError> {
        let v = self.arg_value(arg, Some(expected))?;
        if !v.ty.same_layout(expected) {
            return self.err(format!("{what} type mismatch: expected {expected:?}, got {:?}", v.ty));
        }
        Ok(if sink { self.owned_value(v) } else { self.read_value(v) })
    }

    // @sace-calls arg_value
    // @sace-calls owned_value
    // @sace-calls is_borrowed
    // @sace-calls lower_view
    /// `own` / `unbox` / view builtins; `Ok(None)` if `callee` is none of them.
    pub(super) fn lower_poly(&mut self, callee: &str, args: &[CallArg], hint: Option<&MirType>) -> Result<Option<MirExpr>, MirError> {
        let value = match (callee, args) {
            ("own", [a]) => {
                let inner = match hint {
                    Some(MirType::Own(t)) => Some((**t).clone()),
                    _ => None,
                };
                let v = self.arg_value(a, inner.as_ref())?;
                let v = self.owned_value(v);
                MirExpr::new(MirType::Own(Box::new(v.ty.clone())), MirExprKind::OwnNew(Box::new(v)))
            }
            ("unbox", [a]) => {
                let want = hint.map(|t| MirType::Own(Box::new(t.clone())));
                let v = self.arg_value(a, want.as_ref())?;
                let MirType::Own(inner) = v.ty.clone() else {
                    return self.err(format!("`unbox` expects an Own box, got {:?}", v.ty));
                };
                // A borrowed box is peeked; a fresh or moved (single-use) one is consumed.
                let take = match &v.kind {
                    MirExprKind::Local(n) => self.temps.contains(n),
                    _ => !is_borrowed(&v),
                };
                let v = if take { self.owned_value(v) } else { v };
                MirExpr::new(*inner, MirExprKind::Unbox { boxed: Box::new(v), take })
            }
            _ => match ViewOp::from_builtin(callee) {
                Some(op) => self.lower_view(op, callee, args)?,
                None => return Ok(None),
            },
        };
        Ok(Some(value))
    }

    // @sace-calls spill_exprs
    // @sace-calls read_value
    /// A view operation: operands left to right (indices typed like the checker), then the
    /// result type from [`ViewOp::result_type`].
    fn lower_view(&mut self, op: ViewOp, callee: &str, args: &[CallArg]) -> Result<MirExpr, MirError> {
        let mut vals: Vec<MirExpr> = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let hint = (idx > 0).then_some(&INT64);
            let mark = self.pre.len();
            let v = self.lower_expr(&a.expr, hint)?;
            let v = self.read_value(v);
            let v = if op == ViewOp::AsSlice && matches!(v.ty, MirType::Array(..)) && super::array_get::path_root(&v).is_none_or(|n| n.starts_with('$')) {
                // Unlike general expression spills, this slot is backing storage.
                let name = self.fresh("$view_array");
                let ty = v.ty.clone();
                let storage = self.spill_stmt(&name, v);
                self.pre.push(storage);
                MirExpr::new(ty, MirExprKind::Local(name))
            } else {
                v
            };
            self.spill_exprs(mark, vals.iter_mut());
            vals.push(v);
        }
        let tys: Vec<MirType> = vals.iter().map(|v| v.ty.clone()).collect();
        let Some(ty) = op.result_type(&tys) else {
            return self.err(format!("`{callee}` does not accept arguments {tys:?}"));
        };
        Ok(MirExpr::new(ty, MirExprKind::View { op, args: vals }))
    }

    // @sace-calls role_type
    // @sace-calls spill_exprs
        // @sace-calls role_type
    // @sace-calls spill_exprs
    // @sace-calls word_problem
    /// A core runtime builtin. Over a typed container every parameter and the result take the
    /// container's element / key types; legacy `Int` handles keep the plain `Int` signature.
    pub(super) fn lower_builtin(&mut self, callee: &str, args: &[CallArg], type_args: &[TypeExpr], hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let (Some(spec), Some(bsig)) = (lookup_builtin(callee), builtin_fn_sig(callee)) else {
            return self.err(format!("unknown call target `{callee}`"));
        };
        if args.len() != spec.arity() {
            return self.err(format!("builtin `{callee}` expects {} arg(s), got {}", spec.arity(), args.len()));
        }
        let roles = CONTAINER_ROLES.iter().find(|(n, ..)| *n == callee);
        let is_family = |ty: &MirType, fam: &str| matches!(ty, MirType::Container(f, _) if f == fam);
        let container_arg = !args.is_empty() && roles.is_some_and(|(.., r)| r.starts_with('C'));
        let mut container = roles.filter(|_| !container_arg).and_then(|(_, fam, _)| {
            if type_args.is_empty() {
                hint.filter(|h| is_family(h, fam)).cloned()
            } else {
                Some(MirType::Container((*fam).to_string(), type_args.iter().map(|t| self.m.resolve(t)).collect()))
            }
        });
        let mut vals: Vec<MirExpr> = Vec::with_capacity(args.len());
        for (idx, (arg, param)) in args.iter().zip(&bsig.params).enumerate() {
            let role = roles.and_then(|(.., r)| r.as_bytes().get(idx).copied());
            let want = match (&container, role) {
                (Some(c), Some(r)) => role_type(r, c),
                _ => self.m.resolve(&param.ty),
            };
            let mark = self.pre.len();
            let v = self.lower_expr(&arg.expr, Some(&want))?;
            self.spill_exprs(mark, vals.iter_mut());
            if let (0, true, Some((_, fam, _))) = (idx, container_arg, roles)
                && is_family(&v.ty, fam)
            {
                container = Some(v.ty.clone());
            }
            let word = matches!(v.ty.scalar_repr(), Some(ScalarRepr::I8 | ScalarRepr::I16 | ScalarRepr::I32 | ScalarRepr::I64));
            if container.is_some() {
                if !v.ty.same_layout(&want) {
                    return self.err(format!("builtin `{callee}` argument #{idx} expects {want:?}, got {:?}", v.ty));
                }
                if let Some(why) = super::verify_own::word_problem(&v.ty) {
                    return self.err(format!("builtin `{callee}` argument #{idx}: {why}"));
                }
            } else if !word {
                return self.err(format!("builtin `{callee}` argument #{idx} expects {want:?}, got {:?}", v.ty));
            }
            vals.push(v);
        }
        let ret = match (&container, roles.and_then(|(.., r)| r.as_bytes().last().copied())) {
            (Some(c), Some(r)) => role_type(r, c),
            _ => self.m.resolve(&bsig.ret),
        };
        let check_error = callee.starts_with("decimal") || CHECKED_BUILTINS.contains(&callee);
        let kind = MirExprKind::Runtime { symbol: spec.rt_symbol.to_string(), args: vals, check_error };
        Ok(MirExpr::new(ret, kind))
    }
}
