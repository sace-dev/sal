//! Well-formedness of declared types beyond name resolution: typed containers hold no
//! linear `must` values, `Own` boxes, `Pool`s, bare `Bytes` or elements over the container slot
//! limit and hash their `Map` keys / `Set` elements, and borrowed views
//! (`Slice<T>`, `StrSlice`) are never nested inside another type constructor. Function types
//! name only known effects and well-formed parameter / result types, and never return a view.

use super::SymbolTable;
use super::traits::StructuralTrait;
use crate::ast::{EffectSet, FnParamType, FnSig, ParamMode, TypeExpr};
use crate::builtins::ContainerFamily;
use crate::builtins::effects::{effect_list, is_known_effect};
use crate::builtins::slot_rules::{self, MAX_ALIAS_ELEMS, MAX_SLOT_DEPTH, MAX_SLOT_WORDS};
use crate::builtins::types::{self, CONTAINER, COW_CHILD};
use crate::numeric::IntWidth;
use std::collections::BTreeSet;

/// Upper bound on distinct generic instantiations expanded for one well-formedness query.
const MAX_INSTANCES: usize = 1024;

/// Built-in heap containers whose element arguments are owned by the container.
fn is_container(name: &str) -> bool {
    types::has_flag(name, CONTAINER)
}

/// Whether slot `index` of native container `name` is a raw-word key (`Map` key, `Set`
/// element) rather than a stored value, or `None` when it is not a native word slot.
fn native_slot_is_key(name: &str, index: usize) -> Option<bool> {
    slot_rules::slot_is_key(ContainerFamily::from_name(name)?, index)
}

impl SymbolTable {
    /// Why one container argument is not a valid element, key or value.
    // @sace-calls is_container
    // @sace-calls slot_min_bytes
    // @sace-calls structural_trait_violation
    // @sace-calls native_word_violation
    fn container_arg_violation(&self, name: &str, index: usize, arg: &TypeExpr) -> Option<String> {
        if self.is_must_type(arg) {
            return Some(format!(
                "`{name}` cannot hold linear `must` values of type `{arg}` (dropping or overwriting the container would lose them)"
            ));
        }
        // @sace-calls oversized_child_array
        if is_container(name) && let Some(size) = self.oversized_child_array(arg, 0) {
            return Some(format!(
                "`{name}` cannot hold `{arg}`: it keeps container handles in an `Array` of {size} elements, more than the {MAX_ALIAS_ELEMS} a container read can alias (use a `List` instead of the large array)"
            ));
        }
        if is_container(name) {
            let mut cur = arg;
            for _ in 0..16 {
                match cur {
                    TypeExpr::Named(n) => match self.units.get(n).map(|u| &u.base).or_else(|| self.type_aliases.get(n).map(|t| &t.base)) {
                        Some(base) => cur = base,
                        // A `Bytes` buffer, like a `Pool`, has no runtime clone or child kind: a
                        // stored copy would alias the original, and a read out of a `read`
                        // container would hand its holder the caller's mutable buffer.
                        None if n == "Bytes" => {
                            return Some(format!(
                                "`{name}` cannot hold `Bytes` buffer `{arg}`: a `Bytes` buffer has no runtime clone or child kind, so a stored copy would alias (and let a `read` holder mutate) the original (keep each buffer in its own binding, or store its bytes as `List<UInt8>`)"
                            ));
                        }
                        None => break,
                    },
                    TypeExpr::Generic { name: g, args } if g == "Secret" && args.len() == 1 => {
                        cur = &args[0];
                    }
                    TypeExpr::Generic { name: g, .. } if g == "Own" => {
                        return Some(format!(
                            "`{name}` cannot hold `Own` box `{arg}` (`Own` boxes inside a container would escape scope-based drops)"
                        ));
                    }
                    // A pool is single-owner storage with no runtime clone or child kind, so a
                    // stored copy could not own it (the same rule as a `Pool` record field).
                    TypeExpr::Generic { name: g, .. } if g == "Pool" => {
                        return Some(format!(
                            "`{name}` cannot hold `Pool` handle `{arg}`: a `Pool` has no runtime clone or child kind, so a stored copy could not own it (store an `Id` or index instead)"
                        ));
                    }
                    _ => break,
                }
            }
        }
        let words = if is_container(name) { self.slot_min_bytes(arg, 0).div_ceil(8) } else { 0 };
        if words > u64::from(MAX_SLOT_WORDS) {
            return Some(format!(
                "`{name}` cannot hold `{arg}`: it takes at least {words} words, over the {MAX_SLOT_WORDS}-word container slot limit"
            ));
        }
        if self.native_words && let Some(why) = self.native_word_violation(name, index, arg) {
            return Some(why);
        }
        let hashed = (name == "Map" && index == 0) || name == "Set";
        if hashed && let Some(why) = self.structural_trait_violation(arg, StructuralTrait::Hash) {
            return Some(format!("`{name}` key type `{arg}` must be hashable: {why}"));
        }
        None
    }

    /// The value types stored inline in a value of `ty` (unit bases, record / choice fields,
    /// `Secret` / `Option` / `Result` payloads, array elements); container elements live elsewhere.
    // @sace-calls record_instance
    // @sace-calls choice_instance
    fn inline_parts(&self, ty: &TypeExpr) -> Vec<TypeExpr> {
        if let TypeExpr::Named(n) = ty {
            if let Some(u) = self.units.get(n) {
                return vec![u.base.clone()];
            }
            if let Some(t) = self.type_aliases.get(n) {
                return vec![t.base.clone()];
            }
        }
        if let Some((_, fields)) = self.record_instance(ty) {
            return fields.into_iter().map(|f| f.ty).collect();
        }
        if let Some((_, variants)) = self.choice_instance(ty) {
            return variants.into_iter().flat_map(|v| v.fields.into_iter().map(|f| f.ty)).collect();
        }
        match ty {
            TypeExpr::Generic { name, args } if matches!(name.as_str(), "Secret" | "Option" | "Result") => args.clone(),
            TypeExpr::Array { elem, .. } => vec![elem.as_ref().clone()],
            _ => Vec::new(),
        }
    }

    /// A `List` / `Map` / `Set` / `Queue` handle (a container's child) is stored inline in `ty`.
    // @sace-calls inline_parts
    fn holds_child_handle(&self, ty: &TypeExpr, depth: usize) -> bool {
        matches!(ty, TypeExpr::Generic { name, .. } if types::has_flag(name, COW_CHILD))
            || (depth < MAX_SLOT_DEPTH && self.inline_parts(ty).iter().any(|p| self.holds_child_handle(p, depth + 1)))
    }

    /// The size of an `Array` stored inline in `ty` with more than [`MAX_ALIAS_ELEMS`] elements
    /// that hold container handles, if any.
    // @sace-calls holds_child_handle
    // @sace-calls inline_parts
    fn oversized_child_array(&self, ty: &TypeExpr, depth: usize) -> Option<usize> {
        if let TypeExpr::Array { elem, size } = ty
            && *size > MAX_ALIAS_ELEMS
            && self.holds_child_handle(elem, 0)
        {
            return Some(*size);
        }
        if depth >= MAX_SLOT_DEPTH {
            return None;
        }
        self.inline_parts(ty).iter().find_map(|p| self.oversized_child_array(p, depth + 1))
    }

    /// Why `arg` cannot fill native container slot `index` of `name` (SAL-7): the AST mirror of
    /// `sal_mir::mir::container_layout::elem_slot_layout` / `can_be_map_key`. One-word scalars
    /// and handles, `Int128` / `UInt128`, and records, choices and arrays of storable leaves
    /// fit; keys and set elements need every leaf to be an integer or `Bool`. Opaque type
    /// parameters are left to `SAL-MIR` after monomorphization.
    // @sace-calls native_slot_is_key
    // @sace-calls slot_key
    fn native_word_violation(&self, name: &str, index: usize, arg: &TypeExpr) -> Option<String> {
        let key = native_slot_is_key(name, index)?;
        match self.slot_key(arg, 0) {
            Err(why) => Some(format!("`{name}` cannot hold `{arg}`: {why}")),
            Ok(false) if key => Some(format!(
                "`{name}` key `{arg}`: map keys and set elements must be integers, `Bool`, or records / choices / arrays of only integers and `Bool` (the runtime compares canonical words, so `{arg}` would compare by handle or bit pattern)"
            )),
            Ok(_) => None,
        }
    }

    /// Whether a container slot of type `ty` compares as canonical key words (every leaf an
    /// integer or `Bool`), or why it cannot be stored. Every built-in leaf is classified by the
    /// exhaustive [`slot_rules::SlotLeaf`] allowlist, so `Bytes`, `Pool`s, `Decimal`s, `Own`
    /// boxes, views and unknown types are rejected at any depth.
    // @sace-calls slot_key
    // @sace-calls slot_fields_key
    fn slot_key(&self, ty: &TypeExpr, depth: usize) -> Result<bool, String> {
        if depth > MAX_SLOT_DEPTH {
            return Err(format!("`{ty}` nests too deeply to lay out as container words"));
        }
        let (name, args) = match ty {
            TypeExpr::Named(n) if self.scope_params.contains(n) => return Ok(true),
            TypeExpr::Named(n) => match self.units.get(n).map(|u| &u.base).or_else(|| self.type_aliases.get(n).map(|t| &t.base)) {
                Some(base) => return self.slot_key(base, depth + 1),
                None => (n, &[][..]),
            },
            TypeExpr::Generic { name, args } => (name, args.as_slice()),
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => return self.slot_key(elem, depth + 1),
            TypeExpr::Fn { .. } | TypeExpr::IntLit(_) | TypeExpr::Binary { .. } => return Ok(false),
        };
        if let ("Secret", [inner]) = (name.as_str(), args) {
            return self.slot_key(inner, depth + 1);
        }
        if let Some(leaf) = types::slot_leaf(name) {
            return leaf.verdict(name).unwrap_or_else(|| self.slot_fields_key(ty, depth));
        }
        if self.records.contains_key(name) || self.choices.contains_key(name) {
            return self.slot_fields_key(ty, depth);
        }
        Err(slot_rules::opaque_reason(name))
    }

    /// A lower bound on the bytes one `ty` value takes in a container slot (`SAL-MIR` owns the
    /// exact layout), so `sal check` rejects an element certainly over [`MAX_SLOT_WORDS`].
    // @sace-calls slot_min_bytes
    // @sace-calls record_instance
    // @sace-calls choice_instance
    fn slot_min_bytes(&self, ty: &TypeExpr, depth: usize) -> u64 {
        let part = |t: &TypeExpr| if depth < MAX_SLOT_DEPTH { self.slot_min_bytes(t, depth + 1) } else { 0 };
        let name = match ty {
            TypeExpr::Array { elem, size } => return u64::try_from(*size).unwrap_or(u64::MAX).saturating_mul(part(elem)),
            TypeExpr::Fn { .. } | TypeExpr::IntLit(_) | TypeExpr::Binary { .. } | TypeExpr::Group(_) => return 8,
            TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => n,
        };
        if let Some(u) = self.units.get(name) {
            return part(&u.base);
        }
        if let Some(t) = self.type_aliases.get(name) {
            return part(&t.base);
        }
        if let Some(w) = IntWidth::from_type_name(name) {
            return u64::from(w.bit_width() / 8);
        }
        match (name.as_str(), ty) {
            ("Bool", _) => 1,
            ("Float32" | "FiniteFloat32", _) => 4,
            ("Unit", _) => 0,
            ("Secret" | "Option" | "Result", TypeExpr::Generic { args, .. }) => args.iter().map(part).max().unwrap_or(0),
            _ if self.scope_params.contains(name) => 0,
            _ if types::is_builtin_type_name(name) => 8,
            _ => {
                if let Some((_, fields)) = self.record_instance(ty) {
                    return fields.iter().map(|f| part(&f.ty)).fold(0, u64::saturating_add);
                }
                let variants = self.choice_instance(ty).map(|(_, v)| v).unwrap_or_default();
                variants.iter().map(|v| v.fields.iter().map(|f| part(&f.ty)).fold(0, u64::saturating_add)).max().unwrap_or(8)
            }
        }
    }

    /// [`Self::slot_key`] of every field of the record / choice instance `ty` (built-in
    /// `Option<T>` / `Result<T, E>` payloads are their type arguments), combined.
    // @sace-calls record_instance
    // @sace-calls choice_instance
    // @sace-calls slot_key
    fn slot_fields_key(&self, ty: &TypeExpr, depth: usize) -> Result<bool, String> {
        let fields: Vec<TypeExpr> = if let Some((_, fields)) = self.record_instance(ty) {
            fields.into_iter().map(|f| f.ty).collect()
        } else if let Some((_, variants)) = self.choice_instance(ty) {
            variants.into_iter().flat_map(|v| v.fields.into_iter().map(|f| f.ty)).collect()
        } else if let TypeExpr::Generic { args, .. } = ty {
            args.clone()
        } else {
            Vec::new()
        };
        fields.iter().try_fold(true, |key, f| self.slot_key(f, depth + 1).map(|k| key && k))
    }

    /// Why `ty` is not a well-formed type, or `None`. `top` is true for the outermost type
    /// of a binding, where a borrowed view may appear.
    // @sace-calls is_container
    // @sace-calls container_arg_violation
    // @sace-calls fn_type_violation
    fn wf_violation_at(&self, ty: &TypeExpr, top: bool) -> Option<String> {
        let is_view = matches!(ty, TypeExpr::Named(n) if n == "StrSlice")
            || matches!(ty, TypeExpr::Generic { name, .. } if name == "Slice");
        if !top && is_view {
            return Some(format!("borrowed view `{ty}` cannot be nested inside another type (it never escapes)"));
        }
        match ty {
            TypeExpr::Named(_) | TypeExpr::IntLit(_) => None,
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => self.wf_violation_at(elem, false),
            TypeExpr::Binary { lhs, rhs, .. } => {
                self.wf_violation_at(lhs, false).or_else(|| self.wf_violation_at(rhs, false))
            }
            TypeExpr::Fn { params, ret, effects, .. } => self.fn_type_violation(ty, params, ret, effects),
            TypeExpr::Generic { name, args } => {
                if is_container(name) || name == "Slice" {
                    for (i, arg) in args.iter().enumerate() {
                        if let Some(why) = self.container_arg_violation(name, i, arg) {
                            return Some(why);
                        }
                    }
                }
                args.iter().find_map(|arg| self.wf_violation_at(arg, false))
            }
        }
    }

    /// Why a function type is ill-formed: an unknown effect, an unknown or ill-formed
    /// parameter or result type, a non-`read` view parameter, or a returned view.
    // @sace-calls wf_violation_at
    // @sace-calls is_known_effect
    // @sace-calls effect_list
    fn fn_type_violation(
        &self,
        ty: &TypeExpr,
        params: &[FnParamType],
        ret: &TypeExpr,
        effects: &EffectSet,
    ) -> Option<String> {
        if let Some(bad) = effects.effects.iter().find(|e| !is_known_effect(e)) {
            return Some(format!("function type `{ty}` has unknown effect `{bad}` (allowed effects: {})", effect_list()));
        }
        for p in params {
            if !self.is_valid_type(&p.ty) {
                return Some(format!("function type `{ty}` has unknown parameter type `{}`", p.ty));
            }
            if let Some(why) = self.wf_violation_at(&p.ty, true) {
                return Some(format!("function type `{ty}` parameter: {why}"));
            }
            if p.mode != ParamMode::Read && !self.type_may_escape(&p.ty) {
                return Some(format!("borrowed view `{}` can only be a `read` parameter of `{ty}`", p.ty));
            }
        }
        if !self.is_valid_type(ret) {
            return Some(format!("function type `{ty}` has unknown result type `{ret}`"));
        }
        self.wf_violation_at(ret, false).map(|why| format!("function type `{ty}` result: {why}"))
    }

    /// Why an instantiated generic `record` / `choice` reachable from `ty` has an ill-formed
    /// field (`Bag<AuthToken>` holding `List<AuthToken>`), if one does.
    // @sace-calls contained_types
    // @sace-calls decl_type_params
    fn instance_wf_violation(&self, ty: &TypeExpr) -> Option<String> {
        let mut seen: BTreeSet<TypeExpr> = BTreeSet::new();
        let mut stack = vec![ty.clone()];
        while let Some(cur) = stack.pop() {
            if seen.len() >= MAX_INSTANCES || !seen.insert(cur.clone()) {
                continue;
            }
            let fields = self.contained_types(&cur);
            if let TypeExpr::Generic { name, .. } = &cur
                && self.decl_type_params(name).is_some()
                && let Some(why) = fields.iter().find_map(|f| self.wf_violation_at(f, false))
            {
                return Some(format!("`{cur}` instantiates an invalid field: {why}"));
            }
            stack.extend(fields);
        }
        None
    }

    /// Why a declared binding, field or type-argument type is ill-formed, if it is.
    // @sace-calls wf_violation_at
    // @sace-calls instance_wf_violation
    #[must_use]
    pub fn type_wf_violation(&self, ty: &TypeExpr) -> Option<String> {
        self.wf_violation_at(ty, true).or_else(|| self.instance_wf_violation(ty))
    }

    /// Signature-level escape rules: borrowed views are only `read` parameters and are never
    /// returned. Each entry is a parameter name (or `returns`) and the reason.
    // @sace-calls type_wf_violation
    #[must_use]
    pub fn sig_violations(&self, sig: &FnSig) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for param in &sig.params {
            if let Some(why) = self.type_wf_violation(&param.ty) {
                out.push((param.name.clone(), why));
            } else if param.mode != ParamMode::Read && !self.type_may_escape(&param.ty)
                && !(param.mode == ParamMode::Edit && matches!(&param.ty, TypeExpr::Generic { name, .. } if name == "Slice"))
            {
                out.push((
                    param.name.clone(),
                    format!("borrowed view `{}` can only be a `read` parameter, not `{}`", param.ty, param.mode),
                ));
            }
        }
        if let Some(why) = self.type_wf_violation(&sig.ret) {
            out.push(("returns".to_string(), why));
        } else if !self.type_may_escape(&sig.ret) {
            out.push(("returns".to_string(), format!("cannot return borrowed view `{}`: it never escapes its owner", sig.ret)));
        }
        out
    }
}
