//! Structural `Eq` / `Ord` / `Hash`: operator rewriting and helper registration.
//!
//! Scalars (integers, floats, `Bool`, `Decimal`, units, `Id<T>`) keep native `==`; numeric
//! scalars keep native ordering. `String` / `StrSlice` equality calls `stringEquals` /
//! `strSliceEquals`. Everything else (records, choices, `Option`, `Result`, arrays, `Own`,
//! `Bytes`, `Unit`, string ordering) calls a synthesized pure helper; `hash` always does.

use super::build::{bin, call, function, int, named, not};
use super::expr::FnCx;
use super::mangle::{canon, helper_name};
use super::types::Variants;
use super::{Mono, MonoError, MonoResult, Work};
use sal_core::ast::{BinOp, Expr, FnDecl, Span, TypeExpr};
use sal_core::numeric::IntWidth;

/// A synthesized structural helper.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum HelperKind {
    /// `__sal_eq_<T>(a: T, b: T) returns Bool`.
    Eq,
    /// `__sal_cmp_<T>(a: T, b: T) returns Int32` in `{-1, 0, 1}`.
    Cmp,
    /// `__sal_hash_<T>(acc: UInt64, x: T) returns UInt64`.
    Hash,
    /// `__sal_tag_<T>(x: T) returns Int`: a choice's variant index.
    Tag,
    Min,
    Max,
}

impl HelperKind {
    const fn prefix(self) -> &'static str {
        match self {
            Self::Eq => "eq",
            Self::Cmp => "cmp",
            Self::Hash => "hash",
            Self::Min => "min",
            Self::Max => "max",
            Self::Tag => "tag",
        }
    }
}

/// The structural shape of a concrete source type.
#[derive(Debug, Clone)]
pub(crate) enum Kind {
    Int(IntWidth),
    Float,
    Bool,
    Decimal,
    Unit,
    String,
    Bytes,
    StrSlice,
    /// A nominal `unit` over the given base type.
    UnitOf(TypeExpr),
    Record(Vec<(String, TypeExpr)>),
    Choice(Variants),
    Array(TypeExpr, usize),
    Own(TypeExpr),
    Id,
    Other,
}

/// How `==` is spelled for one type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EqClass {
    Native,
    Text,
    TextView,
    Helper,
}

impl EqClass {
    pub(crate) const fn is_native(self) -> bool {
        matches!(self, Self::Native)
    }
}

impl Mono {
    /// The structural shape of `ty`.
    // @sace-calls canon
    // @sace-calls variants_of
    pub(crate) fn kind(&self, ty: &TypeExpr) -> Kind {
        if let Some((_, fields)) = self.table.record_instance(ty) {
            return Kind::Record(fields.into_iter().map(|f| (f.name, canon(&f.ty))).collect());
        }
        if let Some(variants) = self.variants_of(ty) {
            return Kind::Choice(variants);
        }
        match ty {
            TypeExpr::Named(n) => match n.as_str() {
                _ if IntWidth::from_type_name(n).is_some() => IntWidth::from_type_name(n).map_or(Kind::Other, Kind::Int),
                "Float" | "Float32" | "Float64" => Kind::Float,
                "Bool" => Kind::Bool,
                "Decimal" => Kind::Decimal,
                "Unit" => Kind::Unit,
                "String" => Kind::String,
                "Bytes" => Kind::Bytes,
                "StrSlice" => Kind::StrSlice,
                _ => self.table.units.get(n).map(|u| Kind::UnitOf(canon(&u.base))).or_else(|| self.table.alias_base_width(ty).map(Kind::Int)).unwrap_or(Kind::Other),
            },
            TypeExpr::Generic { name, args } => match (name.as_str(), args.as_slice()) {
                ("Own", [inner]) => Kind::Own(canon(inner)),
                ("Id", _) => Kind::Id,
                ("Bytes", _) => Kind::Bytes,
                _ => Kind::Other,
            },
            TypeExpr::Array { elem, size } => Kind::Array(canon(elem), *size),
            TypeExpr::Fn { .. } => Kind::Other,
        }
    }

    // @sace-calls diverges
    // @sace-calls kind
    pub(crate) fn eq_class(&self, ty: &TypeExpr) -> EqClass {
        if super::infer::diverges(ty) {
            return EqClass::Native;
        }
        match self.kind(ty) {
            Kind::Int(_) | Kind::Float | Kind::Bool | Kind::Decimal | Kind::UnitOf(_) | Kind::Id => EqClass::Native,
            Kind::String => EqClass::Text,
            Kind::StrSlice => EqClass::TextView,
            _ => EqClass::Helper,
        }
    }

    /// Numeric scalars keep native `<` / `<=` / `>` / `>=`.
    // @sace-calls diverges
    // @sace-calls kind
    fn native_ord(&self, ty: &TypeExpr) -> bool {
        super::infer::diverges(ty) || matches!(self.kind(ty), Kind::Int(_) | Kind::Float | Kind::Decimal | Kind::UnitOf(_))
    }

    /// Registers (once) and names the helper `kind` for `ty`.
    // @sace-calls canon
    // @sace-calls helper_name
    // @sace-calls hygienic
    // @sace-calls prefix
    // @sace-calls push_work
    // @sace-calls register
    pub(crate) fn helper(&mut self, kind: HelperKind, ty: &TypeExpr) -> MonoResult<String> {
        let ty = canon(ty);
        let name = self.hygienic(helper_name(kind.prefix(), &ty));
        if self.register(&name)? {
            self.uses_hash |= kind == HelperKind::Hash;
            self.push_work(Work::Helper { kind, ty, name: name.clone() });
        }
        Ok(name)
    }

    /// `l == r` on values of type `ty` (a `Bool` expression).
    // @sace-calls bin
    // @sace-calls call
    // @sace-calls eq_class
    // @sace-calls helper
    pub(crate) fn eq_expr(&mut self, ty: &TypeExpr, l: Expr, r: Expr) -> MonoResult<Expr> {
        Ok(match self.eq_class(ty) {
            EqClass::Native => bin(BinOp::Eq, l, r),
            EqClass::Text => call("stringEquals", vec![l, r]),
            EqClass::TextView => call("strSliceEquals", vec![l, r]),
            EqClass::Helper => call(&self.helper(HelperKind::Eq, ty)?, vec![l, r]),
        })
    }

    /// `l != r` on values of type `ty`.
    // @sace-calls bin
    // @sace-calls eq_class
    // @sace-calls eq_expr
    // @sace-calls is_native
    // @sace-calls not
    pub(crate) fn ne_expr(&mut self, ty: &TypeExpr, l: Expr, r: Expr) -> MonoResult<Expr> {
        if self.eq_class(ty).is_native() {
            return Ok(bin(BinOp::Ne, l, r));
        }
        Ok(not(self.eq_expr(ty, l, r)?))
    }

    /// `__sal_cmp_<T>(l, r)`: an `Int32` in `{-1, 0, 1}`.
    // @sace-calls call
    // @sace-calls helper
    pub(crate) fn cmp_expr(&mut self, ty: &TypeExpr, l: Expr, r: Expr) -> MonoResult<Expr> {
        Ok(call(&self.helper(HelperKind::Cmp, ty)?, vec![l, r]))
    }

    /// `__sal_hash_<T>(acc, x)`: `acc` with the word stream of `x` folded in.
    // @sace-calls call
    // @sace-calls helper
    pub(crate) fn hash_expr(&mut self, ty: &TypeExpr, acc: Expr, x: Expr) -> MonoResult<Expr> {
        Ok(call(&self.helper(HelperKind::Hash, ty)?, vec![acc, x]))
    }

    /// The declaration of one registered helper.
    // @sace-calls cmp_body
    // @sace-calls eq_body
    // @sace-calls function
    // @sace-calls hash_body
    // @sace-calls kind
    // @sace-calls lower_ty
    // @sace-calls named
    // @sace-calls prefix
    // @sace-calls tag_body
    // @sace-calls ty
    pub(crate) fn build_helper(&mut self, kind: HelperKind, ty: &TypeExpr, name: &str) -> MonoResult<FnDecl> {
        let lowered = self.lower_ty(ty)?;
        let shape = self.kind(ty);
        let unsupported = || MonoError::ty(name, format!("`{ty}` has no structural {}", kind.prefix()));
        Ok(match kind {
            HelperKind::Min | HelperKind::Max => {
                use super::build::{if_, ret, var};
                let op = if kind == HelperKind::Min { BinOp::Le } else { BinOp::Ge };
                let body = vec![if_(bin(op, var("a"), var("b")), vec![ret(var("a"))]), ret(var("b"))];
                function(name, vec![("a", lowered.clone()), ("b", lowered.clone())], lowered, body)
            }
            HelperKind::Eq => {
                let body = self.eq_body(ty, shape).ok_or_else(unsupported)??;
                function(name, vec![("a", lowered.clone()), ("b", lowered)], named("Bool"), body)
            }
            HelperKind::Cmp => {
                let body = self.cmp_body(ty, shape).ok_or_else(unsupported)??;
                function(name, vec![("a", lowered.clone()), ("b", lowered)], named("Int32"), body)
            }
            HelperKind::Hash => {
                let body = self.hash_body(ty, shape).ok_or_else(unsupported)??;
                function(name, vec![("acc", named("UInt64")), ("x", lowered)], named("UInt64"), body)
            }
            HelperKind::Tag => {
                let body = self.tag_body(ty, shape).ok_or_else(unsupported)??;
                function(name, vec![("x", lowered)], named("Int"), body)
            }
        })
    }
}

impl FnCx<'_> {
    /// `l op r` for a comparison operator on operands of type `ty`.
    // @sace-calls cmp_expr
    // @sace-calls eq_class
    // @sace-calls eq_expr
    // @sace-calls int
    // @sace-calls is_native
    // @sace-calls native_ord
    // @sace-calls new
    // @sace-calls not
    pub(crate) fn compare(&mut self, op: BinOp, l: Expr, r: Expr, ty: &TypeExpr, span: Span) -> MonoResult<Expr> {
        let native = |l: Expr, r: Expr| Expr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span };
        Ok(match op {
            BinOp::Eq | BinOp::Ne if self.m.eq_class(ty).is_native() => native(l, r),
            BinOp::Eq => self.m.eq_expr(ty, l, r)?,
            BinOp::Ne => not(self.m.eq_expr(ty, l, r)?),
            _ if self.m.native_ord(ty) => native(l, r),
            _ => native(self.m.cmp_expr(ty, l, r)?, int(0)),
        })
    }
}
