//! Polymorphic built-ins left after monomorphization: `own` / `unbox`, the zero-allocation
//! `Slice` / `StrSlice` views, and the core runtime builtins over legacy `Int` handles or typed
//! `List` / `Map` / `Set` / `Queue` / `Pool` / `Id` containers.
//!
//! Typed container calls are ordinary `sal_rt_*` calls whose element words are converted to /
//! from the element type (sign/zero extension, `Float` bit casts); `SAL-7` multi-word elements
//! pass by value and a borrowed read whose value can outlive its statement aliases its child
//! handles (`R5`, see [`read_ctx`]). Getters that report bad indices, missing keys or empty
//! queues through the runtime's sticky error flag check it right after the call and trap.

mod read_ctx;

use super::lower::FnLower;
use super::scope::is_borrowed;
use super::container_layout::{ChildKind, STR_CLONE_SYMBOL, SlotStorage, elem_slot_layout};
use super::{MirArm, MirBinding, MirError, MirExpr, MirExprKind, MirModule, MirPattern, MirPlace, MirStmt, MirType, ScalarRepr, ViewOp};
use read_ctx::{ReadSite, Root, any_in_expr, any_in_stmts, arms_only_read, find_read, mutating_op, releasing_op};
use sal_core::ast::{CallArg, Expr, ParamMode, TypeExpr};
use sal_core::builtins::slot_rules::{MAX_ALIAS_ELEMS, MAX_SLOT_DEPTH};
use sal_core::builtins::{ContainerOpSpec, ContainerRole, HandleRole, lookup_builtin};
use sal_core::checker::builtin_fn_sig;
use sal_core::numeric::IntWidth;

const INT64: MirType = MirType::Int(IntWidth::Int64);

/// The type container role `role` denotes for `container` (a [`MirType::Container`]).
fn role_type(role: ContainerRole, container: &MirType) -> MirType {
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
        ContainerRole::C => container.clone(),
        ContainerRole::E => elem,
        ContainerRole::K => key,
        ContainerRole::B => MirType::Bool,
        ContainerRole::Id => MirType::Container("Id".to_string(), vec![elem]),
        ContainerRole::I => INT64,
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
    // @sace-calls holds_children
    // @sace-calls read_escapes
    // @sace-calls alias_children
    /// A view operation: operands left to right (indices typed like the checker), then the
    /// result type from [`ViewOp::result_type`]. A `sliceGet` element holding child handles is a
    /// borrowed `R5` read of the viewed storage, aliased like `listGet` (Neon B P0-4).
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
        let view = MirExpr::new(ty.clone(), MirExprKind::View { op, args: vals });
        if op == ViewOp::SliceGet && holds_children(&self.m.tys, &ty) {
            return self.alias_children(view, self.read_escapes(args, &ty));
        }
        Ok(view)
    }

    // @sace-calls role_type
    // @sace-calls spill_exprs
    // @sace-calls slot_problem
    // @sace-calls read_escapes
    // @sace-calls holds_children
    // @sace-calls alias_children
    /// A core runtime builtin. Over a typed container every parameter and the result take the
    /// container's element / key types; legacy `Int` handles keep the plain `Int` signature.
    pub(super) fn lower_builtin(&mut self, callee: &str, args: &[CallArg], type_args: &[TypeExpr], hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let (Some(spec), Some(bsig)) = (lookup_builtin(callee), builtin_fn_sig(callee)) else {
            return self.err(format!("unknown call target `{callee}`"));
        };
        if args.len() != spec.arity() {
            return self.err(format!("builtin `{callee}` expects {} arg(s), got {}", spec.arity(), args.len()));
        }
        let op = spec.container;
        let is_family = |ty: &MirType, op: ContainerOpSpec| matches!(ty, MirType::Container(f, _) if f == op.family.name());
        let container_arg = !args.is_empty() && op.is_some_and(ContainerOpSpec::on_container);
        let mut container = op.filter(|_| !container_arg).and_then(|op| {
            if type_args.is_empty() {
                hint.filter(|h| is_family(h, op)).cloned()
            } else {
                Some(MirType::Container(op.family.name().to_string(), type_args.iter().map(|t| self.m.resolve(t)).collect()))
            }
        });
        let mut vals: Vec<MirExpr> = Vec::with_capacity(args.len());
        for (idx, (arg, param)) in args.iter().zip(&bsig.params).enumerate() {
            let role = spec.container_role(idx);
            let want = match (&container, role) {
                (Some(c), Some(r)) => role_type(r, c),
                _ => self.m.resolve(&param.ty),
            };
            let mark = self.pre.len();
            let v = self.lower_expr(&arg.expr, Some(&want))?;
            self.spill_exprs(mark, vals.iter_mut());
            if let (0, true, Some(op)) = (idx, container_arg, op)
                && is_family(&v.ty, op)
            {
                container = Some(v.ty.clone());
            }
            let word = matches!(v.ty.scalar_repr(), Some(ScalarRepr::I8 | ScalarRepr::I16 | ScalarRepr::I32 | ScalarRepr::I64));
            if container.is_some() {
                if !v.ty.same_layout(&want) {
                    return self.err(format!("builtin `{callee}` argument #{idx} expects {want:?}, got {:?}", v.ty));
                }
                // Only a stored element, value or key fills a slot; the container, indices and ids are words.
                if matches!(role, Some(ContainerRole::E | ContainerRole::K))
                    && let Some(why) = super::verify_own::slot_problem(&self.m.tys, &v.ty, false)
                {
                    return self.err(format!("builtin `{callee}` argument #{idx}: {why}"));
                }
            } else if !word {
                return self.err(format!("builtin `{callee}` argument #{idx} expects {want:?}, got {:?}", v.ty));
            }
            vals.push(v);
        }
        let ret = match (&container, op) {
            (Some(c), Some(op)) => role_type(op.ret, c),
            _ => self.m.resolve(&bsig.ret),
        };
        // Every op on an existing container checks the flag too: a dropped, stale or foreign
        // handle traps there (fail closed) instead of reading as empty or dropping silently.
        let kind = MirExprKind::Runtime { symbol: spec.rt_symbol.to_string(), args: vals, check_error: spec.traps_via_error_flag };
        let read = MirExpr::new(ret, kind);
        if container.is_some() && spec.handle == HandleRole::BorrowedRead && holds_children(&self.m.tys, &read.ty) {
            let escapes = self.read_escapes(args, &read.ty);
            return self.alias_children(read, escapes);
        }
        Ok(read)
    }

    // @sace-calls fresh
    // @sace-calls alias_value
    /// `R5`: a borrowed multi-word read's child handles stay owned by the container and dangle
    /// after its next mutation, so the value is spilled and, if it `escapes` its statement, every
    /// live child is replaced by its own `CoW` alias before anything can bind, mutate (`edit`) or
    /// return it. A transient read stays borrowed: an alias nobody owns would leak.
    fn alias_children(&mut self, read: MirExpr, escapes: bool) -> Result<MirExpr, MirError> {
        let ty = read.ty.clone();
        let rd = self.fresh("$rd");
        self.pre.push(MirStmt::Let { name: rd.clone(), ty: ty.clone(), value: read });
        if !escapes {
            return Ok(MirExpr::new(ty, MirExprKind::Local(rd)));
        }
        let value = self.alias_value(MirExpr::new(ty.clone(), MirExprKind::Local(rd)), 0)?;
        let al = self.fresh("$al");
        self.pre.push(MirStmt::Let { name: al.clone(), ty: ty.clone(), value });
        Ok(MirExpr::new(ty, MirExprKind::Local(al)))
    }

    // @sace-calls find_read
    // @sace-calls holds_children
    // @sace-calls call_use
    // @sace-calls releases_elsewhere
    // @sace-calls arms_only_read
    /// `R5`: `false` only if the borrowed read whose argument list is `args` (value type `ty`) is
    /// provably consumed within its statement (projected to child-free data, queried, or the
    /// source of a retaining write; a `match` scrutinee whose arms only query their bindings, P0-2)
    /// while nothing there can release the container's children. Bindings, returns, stored or
    /// mutated values, and every read this cannot place (`true`) keep their aliases.
    fn read_escapes(&self, args: &[CallArg], ty: &MirType) -> bool {
        let Some(site) = find_read(self.decl, args) else { return true };
        let mut ty = ty.clone();
        let mut consumed = None;
        for pair in site.path.windows(2).rev() {
            let [parent, child] = pair else { return true };
            if !holds_children(&self.m.tys, &ty) {
                consumed = Some(true);
                break;
            }
            let next = match parent {
                Expr::FieldAccess { field, .. } => self.m.tys.record_field(&ty, field).map(|f| ReadUse::Value(f.ty.clone())),
                Expr::Call { callee, args: pargs, .. } => {
                    let idx = pargs.iter().position(|a| std::ptr::eq(&a.expr, *child));
                    idx.map(|i| self.call_use(callee, i))
                }
                Expr::Binary { .. } | Expr::Unary { .. } => Some(ReadUse::Read),
                _ => None,
            };
            match next.unwrap_or(ReadUse::Escape) {
                ReadUse::Value(t) => ty = t,
                ReadUse::Read => {
                    consumed = Some(true);
                    break;
                }
                ReadUse::Escape => return true,
            }
        }
        let consumed = consumed.unwrap_or_else(|| {
            let arms_read = matches!(site.root, Root::Scrutinee(arms) if arms_only_read(arms));
            !holds_children(&self.m.tys, &ty) || matches!(site.root, Root::Discard) || arms_read
        });
        !consumed || self.releases_elsewhere(&site)
    }

    /// How `callee` consumes a borrowed read passed as argument `idx`.
    // @sace-calls mutating_op
    // @sace-calls str_query
    fn call_use(&self, callee: &str, idx: usize) -> ReadUse {
        if callee == "own" || self.m.tys.records.contains_key(callee) || self.m.variants.contains_key(callee) {
            return ReadUse::Escape;
        }
        if let Some(sig) = self.m.fns.get(callee).map(|f| &f.sig).or_else(|| self.m.externs.get(callee).copied()) {
            if sig.params.iter().any(|p| p.mode != ParamMode::Read) {
                return ReadUse::Escape;
            }
            return ReadUse::Value(self.m.resolve(&sig.ret));
        }
        match lookup_builtin(callee).filter(|spec| spec.container.is_some()) {
            Some(spec) if spec.container_role(idx) == Some(ContainerRole::C) && mutating_op(callee) => ReadUse::Escape,
            Some(_) => ReadUse::Read,
            None if matches!(callee, "arrayGet" | "arrayLength") || str_query(callee) => ReadUse::Read,
            None => ReadUse::Escape,
        }
    }

    // @sace-calls any_in_expr
    // @sace-calls any_in_stmts
    // @sace-calls releasing_op
    /// `true` if the read's statement (and, for a scrutinee, its arms) may release container
    /// children before the borrowed value dies: a releasing container op other than the write the
    /// read directly feeds (which retains before it releases, `R2`), a call passing `edit` /
    /// `take` arguments, or a dynamic call.
    fn releases_elsewhere(&self, site: &ReadSite<'_>) -> bool {
        let read = site.path.last().copied();
        let feeds = site.path.len().checked_sub(2).and_then(|i| site.path.get(i)).copied();
        let exempt = feeds.filter(|p| matches!(p, Expr::Call { args, .. } if args.first().is_some_and(|a| read.is_none_or(|r| !std::ptr::eq(&a.expr, r)))));
        let mut releasing = |e: &Expr| match e {
            Expr::Call { callee, .. } if exempt.is_some_and(|x| std::ptr::eq(x, e)) => {
                self.m.fns.get(callee.as_str()).is_some_and(|f| f.sig.params.iter().any(|p| p.mode != ParamMode::Read))
            }
            Expr::Call { callee, .. } => {
                releasing_op(callee)
                    || self.m.fns.get(callee.as_str()).is_some_and(|f| f.sig.params.iter().any(|p| p.mode != ParamMode::Read))
            }
            Expr::MethodCall { .. } | Expr::CallExpr { .. } => true,
            _ => false,
        };
        let Some(&root) = site.path.first() else { return true };
        any_in_expr(root, &mut releasing) || matches!(site.root, Root::Scrutinee(arms) if arms.iter().any(|a| any_in_stmts(&a.body, &mut releasing)))
    }

    // @sace-calls holds_children
    // @sace-calls alias_choice
    // @sace-calls alias_value
    // @sace-calls err
    /// Side-effect-free place `e` rebuilt with every live child handle (`ChildKind` other than
    /// `Plain`) replaced by `sal_rt_<kind>_clone` of it (`sal_rt_str_clone` for a `String`),
    /// recursively.
    fn alias_value(&mut self, e: MirExpr, depth: usize) -> Result<MirExpr, MirError> {
        if depth > MAX_SLOT_DEPTH {
            return self.err("container element nests too deeply to alias its child handles");
        }
        let ty = e.ty.clone();
        match &ty {
            MirType::Container(family, _) if ChildKind::of(&ty) != ChildKind::Plain => {
                let clone = format!("{}Clone", family.to_ascii_lowercase());
                let Some(spec) = lookup_builtin(&clone) else {
                    return self.err(format!("`{family}` has no runtime clone `{clone}`"));
                };
                Ok(MirExpr::new(ty.clone(), MirExprKind::Runtime { symbol: spec.rt_symbol.to_string(), args: vec![e], check_error: false }))
            }
            // A `String` child word: the read gets its own copy (shared only if interned).
            MirType::String => Ok(MirExpr::new(ty.clone(), MirExprKind::Runtime { symbol: STR_CLONE_SYMBOL.to_string(), args: vec![e], check_error: false })),
            _ if !holds_children(&self.m.tys, &ty) => Ok(e),
            MirType::Record(name) => {
                let fields = self.m.tys.records.get(name).map(|r| r.fields.clone()).unwrap_or_default();
                let mut out = Vec::with_capacity(fields.len());
                for f in fields {
                    let read = MirExpr::new(f.ty.clone(), MirExprKind::Field { base: Box::new(e.clone()), field: f.name.clone() });
                    out.push((f.name, self.alias_value(read, depth + 1)?));
                }
                Ok(MirExpr::new(ty.clone(), MirExprKind::Record { name: name.clone(), fields: out }))
            }
            MirType::Array(elem, len) if *len <= MAX_ALIAS_ELEMS => {
                let mut out = Vec::with_capacity(*len);
                for i in 0..*len {
                    let index = MirExpr::new(INT64, MirExprKind::Int(i128::try_from(i).unwrap_or(0)));
                    let read = MirExpr::new((**elem).clone(), MirExprKind::ArrayGet { array: Box::new(e.clone()), index: Box::new(index) });
                    out.push(self.alias_value(read, depth + 1)?);
                }
                Ok(MirExpr::new(ty.clone(), MirExprKind::ArrayLit(out)))
            }
            MirType::Choice(name) => self.alias_choice(e, name, depth),
            _ => self.err(format!("{ty:?} holds container handles in more than {MAX_ALIAS_ELEMS} array elements, too many to alias on a container read")),
        }
    }

    // @sace-calls fresh
    // @sace-calls holds_children
    // @sace-calls alias_value
    /// `let $al = e; match e { V(fields) => $al = V(aliased fields), _ => {} }`: only the active
    /// variant's children are live, so only they are aliased.
    fn alias_choice(&mut self, e: MirExpr, name: &str, depth: usize) -> Result<MirExpr, MirError> {
        let ty = e.ty.clone();
        let variants = self.m.tys.choices.get(name).map(|c| c.variants.clone()).unwrap_or_default();
        let out = self.fresh("$al");
        let mut arms = Vec::with_capacity(variants.len());
        for v in &variants {
            if !v.fields.iter().any(|f| ChildKind::of(&f.ty) != ChildKind::Plain || holds_children(&self.m.tys, &f.ty)) {
                continue;
            }
            let outer = std::mem::take(&mut self.pre);
            let mut bindings = Vec::with_capacity(v.fields.len());
            let mut fields = Vec::with_capacity(v.fields.len());
            let mut failed = None;
            for f in &v.fields {
                let local = self.fresh("$cf");
                let read = MirExpr::new(f.ty.clone(), MirExprKind::Local(local.clone()));
                bindings.push(MirBinding { local, field: f.name.clone(), ty: f.ty.clone() });
                match self.alias_value(read, depth + 1) {
                    Ok(value) => fields.push((f.name.clone(), value)),
                    Err(err) => failed = Some(err),
                }
            }
            let mut body = std::mem::replace(&mut self.pre, outer);
            if let Some(err) = failed {
                return Err(err);
            }
            let value = MirExpr::new(ty.clone(), MirExprKind::Variant { choice: name.to_string(), tag: v.tag, fields });
            body.push(MirStmt::Assign { place: MirPlace { local: out.clone(), fields: Vec::new(), ty: ty.clone() }, value });
            arms.push(MirArm { pattern: MirPattern::Variant { name: v.name.clone(), tag: v.tag, bindings }, body });
        }
        if arms.len() < variants.len() {
            arms.push(MirArm { pattern: MirPattern::Wildcard, body: Vec::new() });
        }
        self.pre.push(MirStmt::Let { name: out.clone(), ty: ty.clone(), value: e.clone() });
        self.pre.push(MirStmt::Match { scrutinee: e, arms });
        Ok(MirExpr::new(ty, MirExprKind::Local(out)))
    }
}

/// How a call consumes a borrowed read passed as one of its arguments.
enum ReadUse {
    /// Read within the call (a query, or a write whose runtime retains what it stores).
    Read,
    /// Stored, moved, mutated or of unknown use: the read must own its children.
    Escape,
    /// Read by a user function returning a value of this type (which may hand the read back).
    Value(MirType),
}

/// A `String` builtin that only reads its argument during the call (Audit 2/2 M2): a scalar
/// query (`stringLength` / `stringByteAt` / `stringEquals`) or a fresh copy (`stringSlice` /
/// `stringConcat` always allocate on every backend). None stores or returns the argument's
/// handle, so a borrowed read passed to one needs no O(len) `sal_rt_str_clone` copy.
fn str_query(callee: &str) -> bool {
    matches!(callee, "stringLength" | "stringByteAt" | "stringEquals" | "stringSlice" | "stringConcat")
}

// @sace-calls elem_slot_layout
/// `true` if a multi-word value of `ty` stores owned child container handles (`has_handles`).
fn holds_children(mir: &MirModule, ty: &MirType) -> bool {
    matches!(elem_slot_layout(mir, ty), Ok(l) if matches!(l.storage, SlotStorage::InlineWords { has_handles: true, .. }))
}
