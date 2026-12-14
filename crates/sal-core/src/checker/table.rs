use super::resolve::{NameIndex, resolve_item};
use super::{CheckError, Diagnostic, diag};
use crate::ast::{
    ChoiceDecl, FnDecl, FnSig, InterfaceDecl, Item, RecordDecl, Span, TypeExpr, UnitDecl,
};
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
    matches!(
        ty,
        TypeExpr::Named(n)
            if matches!(
                n.as_str(),
                "Int"
                    | "Int8"
                    | "Int16"
                    | "Int32"
                    | "Int64"
                    | "UInt8"
                    | "UInt16"
                    | "UInt32"
                    | "UInt64" | "Int128" | "UInt128"
                    | "Float"
                    | "Float32"
                    | "Float64"
                    | "Decimal"
            )
    )
}

/// `Secret<T>` taint reachable from `ty` (generic instantiations substituted).
pub fn contains_secret(table: &SymbolTable, ty: &TypeExpr) -> bool {
    table.contains_secret(ty)
}

#[derive(Debug, Clone, Default)]
pub struct SymbolTable {
    pub units: BTreeMap<String, UnitDecl>,
    pub records: BTreeMap<String, RecordDecl>,
    pub choices: BTreeMap<String, ChoiceDecl>,
    pub interfaces: BTreeMap<String, InterfaceDecl>,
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
        // @sace-calls resolve_item
        for item in items {
            let (resolved, _) = resolve_item(item, &table.index);
            let item: &Item = &resolved;
            match item {
                Item::Unit(u) => {
                    if table.units.insert(u.name.clone(), u.clone()).is_some() {
                        diags.push(diag(
                            &u.name,
                            u.span,
                            format!("duplicate unit `{}`", u.name),
                            None,
                        ));
                    }
                }
                Item::Record(r) => {
                    if table.records.insert(r.name.clone(), r.clone()).is_some() {
                        diags.push(diag(
                            &r.name,
                            r.span,
                            format!("duplicate record `{}`", r.name),
                            None,
                        ));
                    }
                }
                Item::Choice(c) => {
                    for v in &c.variants {
                        table
                            .variants_to_choice
                            .insert(v.name.clone(), c.name.clone());
                    }
                    if table.choices.insert(c.name.clone(), c.clone()).is_some() {
                        diags.push(diag(
                            &c.name,
                            c.span,
                            format!("duplicate choice `{}`", c.name),
                            None,
                        ));
                    }
                }
                Item::Interface(i) => {
                    if table.interfaces.insert(i.name.clone(), i.clone()).is_some() {
                        diags.push(diag(
                            &i.name,
                            i.span,
                            format!("duplicate interface `{}`", i.name),
                            None,
                        ));
                    }
                }
                Item::Law(l) => {
                    let name = crate::ast::qualify(&l.namespace, &l.name);
                    if !table.laws.insert(name.clone()) {
                        diags.push(diag(&name, l.span, format!("duplicate law `{name}`"), None));
                    }
                }
                Item::Test(t) => {
                    if !tests.insert(t.name.clone()) {
                        diags.push(diag(&t.name, t.span, format!("duplicate test `{}`", t.name), None));
                    }
                }
                Item::Fn(FnDecl { sig, .. }) | Item::ExternFn(sig) => {
                    if table.functions.insert(sig.name.clone(), sig.clone()).is_some() {
                        diags.push(diag(
                            &sig.name,
                            sig.span,
                            format!("duplicate function `{}`", sig.name),
                            None,
                        ));
                    }
                }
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
    pub fn types_equal(&self, a: &TypeExpr, b: &TypeExpr) -> bool {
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
                    && aa.iter().zip(ab.iter()).all(|(x, y)| self.types_equal(x, y))
            }
            (
                TypeExpr::Array { elem: ea, size: sa },
                TypeExpr::Array { elem: eb, size: sb },
            ) => sa == sb && self.types_equal(ea, eb),
            (
                TypeExpr::Fn { params: pa, ret: ra, effects: fa, once: oa },
                TypeExpr::Fn { params: pb, ret: rb, effects: fb, once: ob },
            ) => {
                oa == ob
                    && fa == fb
                    && pa.len() == pb.len()
                    && pa.iter().zip(pb).all(|(x, y)| x.mode == y.mode && self.types_equal(&x.ty, &y.ty))
                    && self.types_equal(ra, rb)
            }
            _ => false,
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
            TypeExpr::Array { elem, .. } => Self::legacy_type_hint(elem),
            TypeExpr::Fn { .. } => None,
        }
    }

    /// Known type whose lowercase names are type parameters in scope and whose generic
    /// constructors have the declared arity.
    // @sace-calls is_valid_type_in
    pub fn is_valid_type(&self, ty: &TypeExpr) -> bool {
        self.is_valid_type_in(ty, &self.scope_params)
    }

    pub fn is_numeric_type(&self, ty: &TypeExpr) -> bool {
        let mut visited = BTreeSet::new();
        let mut cur = ty;
        loop {
            if is_primitive_numeric_type(cur) {
                return true;
            }
            if let TypeExpr::Named(n) = cur
                && visited.insert(n.as_str())
                && let Some(u) = self.units.get(n)
            {
                cur = &u.base;
                continue;
            }
            return false;
        }
    }
}
