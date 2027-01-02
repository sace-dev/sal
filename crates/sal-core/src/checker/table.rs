use super::resolve::{NameIndex, resolve_fn_sig, resolve_item};
use super::{CheckError, Diagnostic, diag};
use crate::ast::{
    ChoiceDecl, FnDecl, FnSig, Item, RecordDecl, Span, TypeExpr, UnitDecl,
};
use crate::ast::TypeAliasDecl;
use std::collections::{BTreeMap, BTreeSet};

pub fn unknown_type_diag(symbol: &str, span: Span, label: String, ty: &TypeExpr) -> Diagnostic {
    let hint = SymbolTable::legacy_type_hint(ty).or_else(|| {
        ty.has_type_param()
            .then(|| "lowercase names are type parameters: declare them, e.g. `function f<a>(...)` or `record Box<a>`".to_string())
    });
    let message = match &hint {
        Some(h) => format!("{label} ({h})"),
        None => label,
    };
    diag(symbol, span, message, hint)
}

pub fn is_primitive_numeric_type(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(n) if crate::builtins::types::has_flag(n, crate::builtins::types::NUMERIC))
}

/// `Secret<T>` taint reachable from `ty` (generic instantiations substituted).
pub fn contains_secret(table: &SymbolTable, ty: &TypeExpr) -> bool {
    table.contains_secret(ty)
}

#[derive(Debug, Clone, Default)]
pub struct SymbolTable {
    pub units: BTreeMap<String, UnitDecl>,
    pub type_aliases: BTreeMap<String, TypeAliasDecl>,
    pub records: BTreeMap<String, RecordDecl>,
    pub choices: BTreeMap<String, ChoiceDecl>,
    pub functions: BTreeMap<String, FnSig>,
    pub variants_to_choice: BTreeMap<String, String>,
    /// Namespace and visibility of every declaration, by qualified name.
    pub index: NameIndex,
    /// Opaque type parameters in scope while checking one generic declaration.
    pub scope_params: Vec<String>,
    /// In-scope type parameters that may be instantiated with a linear `must` type.
    pub linear_params: BTreeSet<String>,
    /// Qualified names of every `law` (specifications: never callable).
    pub laws: BTreeSet<String>,
    /// Enforce the native one-word container slot rule (SAL-7, see `check_module_native`).
    pub native_words: bool,
}

impl SymbolTable {
    pub fn from_items<'a>(items: impl IntoIterator<Item = &'a Item>) -> Result<Self, CheckError> {
        let mut table = Self::default();
        let mut diags = Vec::new();
        let mut tests = BTreeSet::new();
        let items: Vec<&Item> = items.into_iter().collect();
        table.index = NameIndex::from_items(items.iter().copied());
        // Declarations are registered under qualified names; resolution
        // diagnostics are reported when each item itself is checked.
        // Resolve only declaration headers (never function/test/law bodies) in parallel.
        // @sace-calls resolve_item
        // @sace-calls resolve_fn_sig
        enum Header {
            Fn(FnSig),
            Item(Item),
            Law(String, Span),
            Test(String, Span),
            Skip,
        }
        let headers = crate::parallel::par_map(&items, 32, |&item| match item {
            Item::Fn(FnDecl { sig, .. }) | Item::ExternFn(sig) => {
                Header::Fn(resolve_fn_sig(sig, &table.index))
            }
            Item::Law(l) => Header::Law(crate::ast::qualify(&l.namespace, &l.name), l.span),
            Item::Test(t) => Header::Test(t.name.clone(), t.span),
            Item::Use(_) => Header::Skip,
            other => Header::Item(resolve_item(other, &table.index).0.into_owned()),
        });
        for header in headers {
            match header {
                Header::Fn(sig) => {
                    let (name, span) = (sig.name.clone(), sig.span);
                    if table.functions.insert(name.clone(), sig).is_some() {
                        diags.push(diag(&name, span, format!("duplicate function `{name}`"), None));
                    }
                }
                Header::Law(name, span) => {
                    if !table.laws.insert(name.clone()) {
                        diags.push(diag(&name, span, format!("duplicate law `{name}`"), None));
                    }
                }
                Header::Test(name, span) => {
                    if !tests.insert(name.clone()) {
                        diags.push(diag(&name, span, format!("duplicate test `{name}`"), None));
                    }
                }
                Header::Skip => {}
                Header::Item(Item::Unit(u)) => {
                    let (name, span) = (u.name.clone(), u.span);
                    if table.units.insert(name.clone(), u).is_some() {
                        diags.push(diag(&name, span, format!("duplicate unit `{name}`"), None));
                    }
                }
                Header::Item(Item::TypeAlias(t)) => {
                    let (name, span) = (t.name.clone(), t.span);
                    if table.type_aliases.insert(name.clone(), t).is_some() {
                        diags.push(diag(&name, span, format!("duplicate type alias `{name}`"), None));
                    }
                }
                Header::Item(Item::Record(r)) => {
                    let (name, span) = (r.name.clone(), r.span);
                    if table.records.insert(name.clone(), r).is_some() {
                        diags.push(diag(&name, span, format!("duplicate record `{name}`"), None));
                    }
                }
                Header::Item(Item::Choice(c)) => {
                    for v in &c.variants {
                        table.variants_to_choice.insert(v.name.clone(), c.name.clone());
                    }
                    let (name, span) = (c.name.clone(), c.span);
                    if table.choices.insert(name.clone(), c).is_some() {
                        diags.push(diag(&name, span, format!("duplicate choice `{name}`"), None));
                    }
                }
                Header::Item(_) => {}
            }
        }
        if diags.is_empty() {
            Ok(table)
        } else {
            Err(CheckError { diagnostics: diags })
        }
    }

    pub fn canonical_type_name(name: &str) -> &str {
        match name {
            "Int64" => "Int",
            "Float64" => "Float",
            other => other,
        }
    }

    // @sace-calls is_never
        // @sace-calls is_never
    // @sace-calls peel_type_aliases
    // @sace-calls types_alias_equal
    pub fn types_equal(&self, a: &TypeExpr, b: &TypeExpr) -> bool {
        if super::branch_expr::is_never(a) || super::branch_expr::is_never(b) {
            return true;
        }
        let a = self.peel_type_aliases(a);
        let b = self.peel_type_aliases(b);
        match (a, b) {
            (TypeExpr::Named(na), TypeExpr::Named(nb)) => {
                Self::canonical_type_name(na) == Self::canonical_type_name(nb)
            }
            _ => self.types_alias_equal(a, b),
        }
    }

    pub fn legacy_type_hint(ty: &TypeExpr) -> Option<String> {
        match ty {
            TypeExpr::Named(n) => match n.as_str() {
                "I64" => Some("use `Int` (or `Int64`) instead of `I64`".to_string()),
                "F64" => Some("use `Float` (or `Float64`) instead of `F64`".to_string()),
                "I32" => Some("use `Int32` (or `Int`) instead of `I32`".to_string()),
                "U64" => Some("use `UInt64` instead of `U64`".to_string()),
                "U32" => Some("use `UInt32` instead of `U32`".to_string()),
                "F32" => Some("use `Float32` instead of `F32`".to_string()),
                _ => None,
            },
            TypeExpr::Generic { args, .. } => args.iter().find_map(Self::legacy_type_hint),
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => Self::legacy_type_hint(elem),
            TypeExpr::Binary { lhs, rhs, .. } => {
                Self::legacy_type_hint(lhs).or_else(|| Self::legacy_type_hint(rhs))
            }
            TypeExpr::Fn { .. } | TypeExpr::IntLit(_) => None,
        }
    }

    /// Known type whose lowercase names are type parameters in scope and whose generic
    /// constructors have the declared arity.
    // @sace-calls is_valid_type_in
    pub fn is_valid_type(&self, ty: &TypeExpr) -> bool {
        self.is_valid_type_in(ty, &self.scope_params)
    }

        // @sace-calls peel_units
    pub fn is_numeric_type(&self, ty: &TypeExpr) -> bool {
        is_primitive_numeric_type(self.peel_units(ty))
    }
    /// Strict structural type equality that preserves `type` alias names (invariant with
    /// respect to refined type aliases). Used inside compound types (`Generic`, `Array`,
    /// `Fn`) and for `edit` parameters.
    // @sace-calls is_never
    pub fn types_alias_equal(&self, a: &TypeExpr, b: &TypeExpr) -> bool {
        if super::branch_expr::is_never(a) || super::branch_expr::is_never(b) {
            return true;
        }
        match (a, b) {
            (TypeExpr::Named(na), TypeExpr::Named(nb)) => {
                Self::canonical_type_name(na) == Self::canonical_type_name(nb)
            }
            (
                TypeExpr::Generic { name: na, args: aa },
                TypeExpr::Generic { name: nb, args: ab },
            ) => {
                na == nb
                    && aa.len() == ab.len()
                    && aa.iter().zip(ab.iter()).all(|(x, y)| self.types_alias_equal(x, y))
            }
            (
                TypeExpr::Array { elem: ea, size: sa },
                TypeExpr::Array { elem: eb, size: sb },
            ) => sa == sb && self.types_alias_equal(ea, eb),
            (
                TypeExpr::Fn { params: pa, ret: ra, effects: fa, once: oa, .. },
                TypeExpr::Fn { params: pb, ret: rb, effects: fb, once: ob, .. },
            ) => {
                oa == ob
                    && fa == fb
                    && pa.len() == pb.len()
                    && pa.iter().zip(pb).all(|(x, y)| x.mode == y.mode && self.types_alias_equal(&x.ty, &y.ty))
                    && self.types_alias_equal(ra, rb)
            }
            (TypeExpr::IntLit(na), TypeExpr::IntLit(nb)) => na == nb,
            (
                TypeExpr::Binary { op: oa, lhs: la, rhs: ra },
                TypeExpr::Binary { op: ob, lhs: lb, rhs: rb },
            ) => oa == ob && self.types_alias_equal(la, lb) && self.types_alias_equal(ra, rb),
            (TypeExpr::Group(a), TypeExpr::Group(b)) => self.types_alias_equal(a, b),
            _ => false,
        }
    }
}
