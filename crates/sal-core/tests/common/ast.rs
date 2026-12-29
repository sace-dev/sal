//! Shared hand-built AST builders for parser-independent checker and pretty-printer tests.

#![allow(dead_code)]

use sal_core::ast::CallArg;
use sal_core::checker::effects_from;
use sal_core::{
    Expr, FnDecl, FnSig, Item, Module, Param, ParamMode, Span, Stmt, TypeExpr, Visibility, check_module,
};

pub const SP: Span = Span::new(1, 1);
pub const READ: ParamMode = ParamMode::Read;
pub const EDIT: ParamMode = ParamMode::Edit;
pub const TAKE: ParamMode = ParamMode::Take;

pub fn ty(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

pub fn var(name: &str) -> Expr {
    Expr::Var(name.to_string(), SP)
}

pub fn int(n: i128) -> Expr {
    Expr::IntLit(n, SP)
}

pub fn arg(mode: ParamMode, expr: Expr) -> CallArg {
    CallArg { mode, name: None, expr, span: SP }
}

pub fn call_expr(callee: Expr, args: Vec<CallArg>) -> Expr {
    Expr::CallExpr { callee: Box::new(callee), args, span: SP }
}

pub fn param(mode: ParamMode, name: &str, ty: TypeExpr) -> Param {
    Param { mode, name: name.to_string(), ty, default: None, span: SP }
}

pub fn closure(params: Vec<Param>, ret: TypeExpr, effs: &[&str], body: Vec<Stmt>) -> Expr {
    Expr::Closure { params, ret_type: Box::new(ret), effects: Box::new(effects_from(effs)), body, span: SP }
}

pub fn let_(mutable: bool, name: &str, ty: Option<TypeExpr>, value: Expr) -> Stmt {
    Stmt::Let { mutable, name: name.to_string(), ty, value, span: SP }
}

pub fn ret(value: Option<Expr>) -> Stmt {
    Stmt::Return { value, span: SP }
}

pub fn run(expr: Expr) -> Stmt {
    Stmt::Expr { expr, span: SP }
}

pub fn sig(name: &str, params: Vec<Param>, ret: TypeExpr, effs: &[&str]) -> FnSig {
    FnSig {
        name: name.to_string(),
        is_unsafe: false,
        is_ghost: false, gpu_stage: None, link_name: None,
        type_params: Vec::new(),
        params,
        ret,
        effects: effects_from(effs),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    }
}

pub fn func(sig: FnSig, body: Vec<Stmt>) -> Item {
    Item::Fn(FnDecl { sig, export_name: None, contracts: Vec::new(), body, target_overrides: Vec::new() })
}

pub fn messages(items: Vec<Item>) -> Vec<String> {
    match check_module(&Module { items }) {
        Ok(()) => Vec::new(),
        Err(err) => err.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}
