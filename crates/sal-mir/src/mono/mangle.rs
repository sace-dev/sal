//! Deterministic, bijective spelling of concrete types as SAL identifiers.
//!
//! Name characters `[A-Za-z0-9]` are kept; every other character is escaped behind `_`
//! (`_u` for `_`, `_c` for a `::` separator, `_x<6 hex>` for anything else), so a bare `_`
//! is always a control code: `_L` opens and `_R` closes a type-argument list, `_S`
//! separates arguments, `_A<elem>_S<size>_R` spells `Array<elem, size>` and
//! `_F<once>{_P<r|e|t><param>}_T<ret>{_E<effect>}_R` spells a `Fn` type (modes, result and
//! sorted effects included, so distinct signatures never collide). No mangled type contains
//! `__`, which makes the `<choice>__<variant>` suffix unambiguous.

use sal_core::ast::{FnParamType, ParamMode, TypeExpr};
use sal_core::checker::SymbolTable;
use std::fmt::Write as _;

/// `ty` with `Int64` / `Float64` spelled as their canonical `Int` / `Float` everywhere.
#[must_use]
// @sace-calls new
pub(crate) fn canon(ty: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::Named(name) => TypeExpr::Named(SymbolTable::canonical_type_name(name).to_string()),
        TypeExpr::Generic { name, args } => {
            TypeExpr::Generic { name: name.clone(), args: args.iter().map(canon).collect() }
        }
        TypeExpr::Array { elem, size } => TypeExpr::Array { elem: Box::new(canon(elem)), size: *size },
        TypeExpr::Fn { params, ret, effects, once, .. } => TypeExpr::Fn {
            params: params.iter().map(|p| FnParamType { mode: p.mode, name: None, ty: canon(&p.ty) }).collect(),
            ret: Box::new(canon(ret)),
            effects: effects.clone(),
            once: *once,
            contracts: Box::default(),
        },
    }
}

/// Nesting depth of a type (`Int` is 1, `Box<Int>` is 2).
#[must_use]
pub(crate) fn type_depth(ty: &TypeExpr) -> usize {
    match ty {
        TypeExpr::Named(_) => 1,
        TypeExpr::Generic { args, .. } => 1 + args.iter().map(type_depth).max().unwrap_or(0),
        TypeExpr::Array { elem, .. } => 1 + type_depth(elem),
        TypeExpr::Fn { params, ret, .. } => 1 + params.iter().map(|p| type_depth(&p.ty)).max().unwrap_or(0).max(type_depth(ret)),
    }
}

fn push_name(out: &mut String, name: &str) {
    for (i, segment) in name.split("::").enumerate() {
        if i > 0 {
            out.push_str("_c");
        }
        for ch in segment.chars() {
            match ch {
                'a'..='z' | 'A'..='Z' | '0'..='9' => out.push(ch),
                '_' => out.push_str("_u"),
                other => {
                    let _ = write!(out, "_x{:06x}", u32::from(other));
                }
            }
        }
    }
}

// @sace-calls push_name
fn push_type(out: &mut String, ty: &TypeExpr) {
    match ty {
        TypeExpr::Named(name) => push_name(out, name),
        TypeExpr::Generic { name, args } => {
            push_name(out, name);
            out.push_str("_L");
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str("_S");
                }
                push_type(out, arg);
            }
            out.push_str("_R");
        }
        TypeExpr::Array { elem, size } => {
            out.push_str("_A");
            push_type(out, elem);
            let _ = write!(out, "_S{size}_R");
        }
        // `_F<once>` then `_P<mode><param>` per parameter, `_T<ret>`, `_E<effect>` per effect
        // (sorted: `EffectSet` is a `BTreeSet`) and `_R`: every part is self-delimiting.
        TypeExpr::Fn { params, ret, effects, once, .. } => {
            out.push_str(if *once { "_F1" } else { "_F0" });
            for param in params {
                out.push_str(match param.mode {
                    ParamMode::Read => "_Pr",
                    ParamMode::Edit => "_Pe",
                    ParamMode::Take => "_Pt",
                });
                push_type(out, &param.ty);
            }
            out.push_str("_T");
            push_type(out, ret);
            for effect in &effects.effects {
                out.push_str("_E");
                push_name(out, effect);
            }
            out.push_str("_R");
        }
    }
}

/// The identifier spelling of a concrete type.
#[must_use]
// @sace-calls new
// @sace-calls push_type
pub(crate) fn mangle_type(ty: &TypeExpr) -> String {
    let mut out = String::new();
    push_type(&mut out, ty);
    out
}

/// The spelling of `ty` right after a `__sal_<kind>_` prefix: a `Fn` type drops the leading `_`
/// of its `_F<once>` code, so a synthesized name never contains `__` before its variant suffix
/// (`__sal_opt_F0_PrInt_TInt_R`). This stays unambiguous: a name is never followed by `_P` /
/// `_T`, so `F0` / `F1` then `_P` or `_T` can only start a `Fn` type.
#[must_use]
// @sace-calls mangle_type
pub(crate) fn name_part(ty: &TypeExpr) -> String {
    let mangled = mangle_type(ty);
    match (ty, mangled.strip_prefix('_')) {
        (TypeExpr::Fn { .. }, Some(rest)) => rest.to_string(),
        _ => mangled,
    }
}

/// `__sal_m_<item>_L<args>_R`: one specialization of a generic declaration.
#[must_use]
// @sace-calls mangle_type
pub(crate) fn instance_name(item: &str, args: &[TypeExpr]) -> String {
    let ty = TypeExpr::Generic { name: item.to_string(), args: args.to_vec() };
    format!("__sal_m_{}", mangle_type(&ty))
}

/// `__sal_opt_<T>`: the synthesized choice for `Option<T>`.
#[must_use]
// @sace-calls name_part
pub(crate) fn option_name(payload: &TypeExpr) -> String {
    format!("__sal_opt_{}", name_part(payload))
}

/// `__sal_res_<T>_S<E>`: the synthesized choice for `Result<T, E>`.
#[must_use]
// @sace-calls mangle_type
// @sace-calls name_part
pub(crate) fn result_name(ok: &TypeExpr, err: &TypeExpr) -> String {
    format!("__sal_res_{}_S{}", name_part(ok), mangle_type(err))
}

/// `<choice>__<variant>`: a variant of a synthesized choice (globally unique).
#[must_use]
// @sace-calls push_name
pub(crate) fn variant_name(choice: &str, variant: &str) -> String {
    let short = variant.rsplit("::").next().unwrap_or(variant);
    let mut out = format!("{choice}__");
    push_name(&mut out, short);
    out
}

/// `__sal_<kind>_<T>`: a synthesized structural helper.
#[must_use]
// @sace-calls name_part
pub(crate) fn helper_name(kind: &str, ty: &TypeExpr) -> String {
    format!("__sal_{kind}_{}", name_part(ty))
}

#[cfg(test)]
mod tests {
    use super::{helper_name, mangle_type, option_name, result_name};
    use sal_core::ast::{EffectSet, FnParamType, ParamMode, TypeExpr};

    fn f(params: &[(ParamMode, TypeExpr)], ret: TypeExpr, effects: &[&str], once: bool) -> TypeExpr {
        TypeExpr::Fn {
            params: params.iter().map(|(mode, ty)| FnParamType { mode: *mode, name: None, ty: ty.clone() }).collect(),
            ret: Box::new(ret),
            effects: Box::new(EffectSet { effects: effects.iter().map(|e| (*e).to_string()).collect() }),
            once,
            contracts: Box::default(),
        }
    }

    #[test]
    fn fn_signatures_mangle_injectively() {
        let int = || TypeExpr::named("Int");
        let (r, e, t) = (ParamMode::Read, ParamMode::Edit, ParamMode::Take);
        let sigs = [
            f(&[(r, int())], int(), &[], false),
            f(&[(e, int())], int(), &[], false),
            f(&[(t, int())], int(), &[], false),
            f(&[(r, int())], int(), &[], true),
            f(&[(r, int())], int(), &["io"], false),
            f(&[(r, int())], int(), &["alloc", "io"], false),
            f(&[(r, int())], TypeExpr::unit(), &[], false),
            f(&[(r, int()), (r, int())], int(), &[], false),
            f(&[], int(), &[], false),
            f(&[(r, f(&[(r, int())], int(), &[], false))], int(), &[], false),
            f(&[(r, int())], f(&[(r, int())], int(), &[], false), &[], false),
            TypeExpr::Generic { name: "Option".into(), args: vec![f(&[], int(), &[], false)] },
        ];
        let spelled: Vec<String> = sigs.iter().map(mangle_type).collect();
        for (i, a) in spelled.iter().enumerate() {
            assert!(!a.contains("__") && a.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'), "{a}");
            for b in &spelled[i + 1..] {
                assert_ne!(a, b, "two `Fn` signatures collide");
            }
        }
        assert_eq!(spelled[5], "_F0_PrInt_TInt_Ealloc_Eio_R");
        // A `Fn` type right after a `__sal_<kind>_` prefix never spells `__`.
        for sig in &sigs {
            for name in [option_name(sig), result_name(sig, sig), helper_name("eq", sig)] {
                assert!(!name["__sal_".len()..].contains("__"), "{name}");
            }
        }
        assert_eq!(option_name(&sigs[0]), "__sal_opt_F0_PrInt_TInt_R");
        assert_eq!(result_name(&sigs[8], &int()), "__sal_res_F0_TInt_R_SInt");
    }
}
