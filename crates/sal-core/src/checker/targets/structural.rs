//! Runtime builtins that monomorphization synthesizes for Phase 1.1.2 structural operators.
//!
//! `monomorphize_module` rewrites `==` / `!=` / `<` / `<=` / `>` / `>=` and `hash(x)` over
//! records, choices, arrays, `Option` and `Result` into pure helpers every backend lowers, so
//! only text needs a runtime builtin: `String` equality calls `stringEquals`, `String` ordering
//! and hashing walk `stringLength` / `stringByteAt`, and `Bytes` walk `bytesLength` /
//! `bytesGet`, also when the text sits inside an aggregate operand. Operand types come from
//! parameters, annotated or obvious `let`s, literals, constructors, field accesses, casts and
//! callee return types; unknown operands imply nothing, so a backend stays the final authority.

use crate::ast::{BinOp, ContractClause, Expr, FnDecl, Stmt, TypeExpr};
use crate::checker::SymbolTable;
use std::collections::{BTreeMap, BTreeSet};

/// The text kinds one structural operand holds.
#[derive(Debug, Clone, Copy, Default)]
struct Text {
    string: bool,
    bytes: bool,
}

struct Scan<'t> {
    table: &'t SymbolTable,
    locals: BTreeMap<String, TypeExpr>,
    implied: BTreeSet<&'static str>,
}

impl Scan<'_> {
    // @sace-calls named_text
    /// Text reachable from `ty` through units, records, choices, arrays and type arguments.
    fn text_in(&self, ty: &TypeExpr, seen: &mut BTreeSet<String>, out: &mut Text) {
        match ty {
            TypeExpr::Array { elem, .. } => self.text_in(elem, seen, out),
            TypeExpr::Generic { name, args } => {
                self.named_text(name, seen, out);
                args.iter().for_each(|arg| self.text_in(arg, seen, out));
            }
            TypeExpr::Named(name) => self.named_text(name, seen, out),
            TypeExpr::Fn { .. } => {}
        }
    }

    // @sace-calls text_in
    fn named_text(&self, name: &str, seen: &mut BTreeSet<String>, out: &mut Text) {
        match name {
            "String" => out.string = true,
            "Bytes" => out.bytes = true,
            _ if !seen.insert(name.to_string()) => {}
            _ => {
                if let Some(unit) = self.table.units.get(name) {
                    self.text_in(&unit.base, seen, out);
                }
                for field in self.table.records.get(name).into_iter().flat_map(|r| &r.fields) {
                    self.text_in(&field.ty, seen, out);
                }
                let choice = self.table.choices.get(name).into_iter();
                for field in choice.flat_map(|c| &c.variants).flat_map(|v| &v.fields) {
                    self.text_in(&field.ty, seen, out);
                }
            }
        }
    }

    /// The static type of `expr`, when it is evident without full checking.
    // @sace-calls record_instance
    fn type_of(&self, expr: &Expr) -> Option<TypeExpr> {
        match expr {
            Expr::Var(name, _) => self
                .locals
                .get(name)
                .cloned()
                .or_else(|| self.table.variants_to_choice.get(name).map(TypeExpr::named)),
            Expr::StrLit(..) => Some(TypeExpr::named("String")),
            Expr::ArrayLit { elements, repeat, .. } => {
                let elem = elements.iter().find_map(|e| self.type_of(e)).unwrap_or_else(TypeExpr::unit);
                Some(TypeExpr::Array { elem: Box::new(elem), size: repeat.unwrap_or(elements.len()) })
            }
            Expr::Call { callee, args, .. } => match callee.as_str() {
                "Some" | "None" | "Ok" | "Err" => Some(TypeExpr::Generic {
                    name: "Option".to_string(),
                    args: args.iter().filter_map(|a| self.type_of(&a.expr)).collect(),
                }),
                c if self.table.records.contains_key(c) => Some(TypeExpr::named(c)),
                c => self
                    .table
                    .variants_to_choice
                    .get(c)
                    .map(TypeExpr::named)
                    .or_else(|| self.table.functions.get(c).map(|f| f.ret.clone()))
                    .or_else(|| match self.locals.get(c)? {
                        TypeExpr::Fn { ret, .. } => Some(ret.as_ref().clone()),
                        _ => None,
                    }),
            },
            // An indirect call yields the return type of its closure value.
            Expr::CallExpr { callee, .. } => match self.type_of(callee)? {
                TypeExpr::Fn { ret, .. } => Some(*ret),
                _ => None,
            },
            Expr::FieldAccess { base, field, .. } => {
                let (_, fields) = self.table.record_instance(&self.type_of(base)?)?;
                fields.into_iter().find(|f| f.name == *field).map(|f| f.ty)
            }
            Expr::Cast { ty, .. } => Some(ty.clone()),
            _ => None,
        }
    }

    // @sace-calls type_of
    // @sace-calls text_in
    /// Record the text builtins one structural operation over `operands` needs (`walks`: an
    /// ordering or hash, which walk bytes, rather than an equality).
    fn structural(&mut self, operands: &[&Expr], walks: bool) {
        let mut text = Text::default();
        for ty in operands.iter().filter_map(|e| self.type_of(e)) {
            self.text_in(&ty, &mut BTreeSet::new(), &mut text);
        }
        if text.string {
            let calls: &[&'static str] =
                if walks { &["stringLength", "stringByteAt"] } else { &["stringEquals"] };
            self.implied.extend(calls);
        }
        if text.bytes {
            self.implied.extend(["bytesLength", "bytesGet"]);
        }
    }

    // @sace-calls structural
    // @sace-calls stmts
    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Binary { op, lhs, rhs, .. } => {
                let walks = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
                if walks || matches!(op, BinOp::Eq | BinOp::Ne) {
                    self.structural(&[lhs, rhs], walks);
                }
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::UnitWrap { expr: inner, .. }
            | Expr::Cast { expr: inner, .. }
            | Expr::Unary { expr: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Try { expr: inner, .. }
            | Expr::FieldAccess { base: inner, .. } => self.expr(inner),
            Expr::Call { callee, args, .. } => {
                if callee == "hash" {
                    let operands: Vec<&Expr> = args.iter().map(|a| &a.expr).collect();
                    self.structural(&operands, true);
                }
                args.iter().for_each(|a| self.expr(&a.expr));
            }
            Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
                self.expr(receiver);
                args.iter().for_each(|a| self.expr(&a.expr));
            }
            Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| self.expr(e)),
            Expr::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.stmts(then_body);
                self.stmts(else_body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                arms.iter().for_each(|arm| self.stmts(&arm.body));
            }
            Expr::IntLit(..)
            | Expr::FloatLit(..)
            | Expr::BoolLit(..)
            | Expr::StrLit(..)
            | Expr::Var(..) => {}
            // Closure parameters are typed locals of the body only.
            Expr::Closure { params, body, .. } => {
                let outer = self.locals.clone();
                for param in params {
                    self.locals.insert(param.name.clone(), param.ty.clone());
                }
                self.stmts(body);
                self.locals = outer;
            }
        }
    }

    // @sace-calls expr
    // @sace-calls type_of
    fn stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    self.expr(value);
                    match ty.clone().or_else(|| self.type_of(value)) {
                        Some(ty) => self.locals.insert(name.clone(), ty),
                        None => self.locals.remove(name),
                    };
                }
                Stmt::Assign { target, value, .. } => {
                    self.expr(target);
                    self.expr(value);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.expr(cond);
                    self.stmts(then_body);
                    self.stmts(else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.expr(cond);
                    self.stmts(body);
                }
                Stmt::ForRange { start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.stmts(body);
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    arms.iter().for_each(|arm| self.stmts(&arm.body));
                }
                Stmt::Return { value: Some(expr), .. } | Stmt::Expr { expr, .. } => self.expr(expr),
                Stmt::Defer { body, .. } => self.stmts(body),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }
}

/// Runtime builtins the structural operators in `decl`'s contracts and body lower to.
// @sace-calls expr
// @sace-calls stmts
pub(super) fn implied_builtins(decl: &FnDecl, table: &SymbolTable) -> BTreeSet<&'static str> {
    let locals = decl.sig.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
    let mut scan = Scan { table, locals, implied: BTreeSet::new() };
    for clause in &decl.contracts {
        let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _)) = clause;
        scan.expr(e);
    }
    scan.stmts(&decl.body);
    scan.implied
}
