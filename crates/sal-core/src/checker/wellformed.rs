//! Well-formedness of declared types beyond name resolution: typed containers hold no
//! linear `must` values and hash their `Map` keys / `Set` elements, and borrowed views
//! (`Slice<T>`, `StrSlice`) are never nested inside another type constructor. Function types
//! name only known effects and well-formed parameter / result types, and never return a view.

use super::SymbolTable;
use super::traits::StructuralTrait;
use crate::ast::{EffectSet, FnParamType, FnSig, ParamMode, TypeExpr};
use std::collections::BTreeSet;

/// Upper bound on distinct generic instantiations expanded for one well-formedness query.
const MAX_INSTANCES: usize = 1024;

/// Built-in heap containers whose element arguments are owned by the container.
fn is_container(name: &str) -> bool {
    matches!(name, "List" | "Map" | "Set" | "Queue" | "Pool" | "Id")
}

/// Whether slot `index` of native container `name` is a raw-word key (`Map` key, `Set`
/// element) rather than a stored value, or `None` when it is not a native word slot.
fn native_slot_is_key(name: &str, index: usize) -> Option<bool> {
    match (name, index) {
        ("List" | "Queue" | "Pool" | "Id", 0) | ("Map", 1) => Some(false),
        ("Map" | "Set", 0) => Some(true),
        _ => None,
    }
}

impl SymbolTable {
        /// Why one container argument is not a valid element, key or value.
    // @sace-calls is_container
    // @sace-calls structural_trait_violation
    // @sace-calls native_word_violation
    fn container_arg_violation(&self, name: &str, index: usize, arg: &TypeExpr) -> Option<String> {
        if self.is_must_type(arg) {
            return Some(format!(
                "`{name}` cannot hold linear `must` values of type `{arg}` (dropping or overwriting the container would lose them)"
            ));
        }
        if is_container(name) {
            let mut cur = arg;
            for _ in 0..16 {
                match cur {
                    TypeExpr::Named(n) => match self.units.get(n) {
                        Some(u) => cur = &u.base,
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
                    _ => break,
                }
            }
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

    /// Why `arg` cannot fill native container slot `index` of `name` (SAL-7): every compiled
    /// target stores one 64-bit word per element and compares `Map` keys / `Set` elements as
    /// raw words. Opaque type parameters are left to `SAL-MIR` after monomorphization.
    // @sace-calls native_slot_is_key
    fn native_word_violation(&self, name: &str, index: usize, arg: &TypeExpr) -> Option<String> {
        let key = native_slot_is_key(name, index)?;
        let mut cur = arg;
        for _ in 0..16 {
            match cur {
                TypeExpr::Named(n) => match self.units.get(n) {
                    Some(u) => cur = &u.base,
                    None => break,
                },
                TypeExpr::Generic { name: g, args } if g == "Secret" && args.len() == 1 => cur = &args[0],
                _ => break,
            }
        }
        let plan = "multi-word container elements are planned for SAL 1.1.4; until then store a scalar `UInt64` / `Int` index, a `unit` over one, or a container handle instead";
        let decl = |n: &String| self.records.contains_key(n) || self.choices.contains_key(n);
        let multi = match cur {
            TypeExpr::Named(n) if matches!(n.as_str(), "Int128" | "UInt128") => {
                return Some(format!("`{name}` cannot hold `{arg}`: it is 128 bits and does not fit in a single 64-bit container word ({plan})"));
            }
            TypeExpr::Named(n) if n == "Decimal" => {
                return Some(format!("`{name}` cannot hold `{arg}`: `Decimal` handles are frame-scoped and would dangle inside a container"));
            }
            TypeExpr::Named(n) => decl(n),
            TypeExpr::Generic { name: g, .. } => matches!(g.as_str(), "Option" | "Result") || decl(g),
            TypeExpr::Array { .. } => true,
            TypeExpr::Fn { .. } => false,
        };
        if multi {
            return Some(format!(
                "`{name}` cannot hold `{arg}`: it is not a single 64-bit word (native containers store one word per element and fail closed instead of auto-boxing multi-word records, choices and arrays; {plan})"
            ));
        }
        let word_key = matches!(cur, TypeExpr::Named(n) if self.scope_params.contains(n) || matches!(n.as_str(),
            "Bool" | "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64"));
        (key && !word_key).then(|| format!(
            "`{name}` key `{arg}`: map keys and set elements must be 64-bit-or-narrower integers or `Bool` (the runtime compares raw 64-bit words, so `{arg}` would compare by handle or bit pattern)"
        ))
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
            TypeExpr::Named(_) => None,
            TypeExpr::Array { elem, .. } => self.wf_violation_at(elem, false),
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
    fn fn_type_violation(
        &self,
        ty: &TypeExpr,
        params: &[FnParamType],
        ret: &TypeExpr,
        effects: &EffectSet,
    ) -> Option<String> {
        if let Some(bad) = effects.effects.iter().find(|e| !EffectSet::is_valid_effect(e)) {
            return Some(format!("function type `{ty}` has unknown effect `{bad}` (allowed effects: alloc, io, log, net, hw, ffi)"));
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
