//! Shared checks for the Phase 1.1.3 closure monomorphization tests: the output of
//! `monomorphize_module` must be closure-free (zero `Fn` types, closure literals and indirect
//! calls), deterministic and idempotent, and the input must lower through `SAL-MIR`
//! (`lower_module_to_mir` runs `verify_mir`).

use sal_core::ast::{AstChild, CallArg, Expr, FnDecl, Item, Module, Stmt, TypeExpr};
use sal_mir::{MirModule, lower_module_to_mir, monomorphize_module};

/// Panics when a `Fn` type, closure literal or indirect call survives in `ty` / `e` / `body`.
pub fn closure_free_type(ty: &TypeExpr) {
    match ty {
        TypeExpr::Named(_) => {}
        TypeExpr::Generic { args, .. } => args.iter().for_each(closure_free_type),
        TypeExpr::Array { elem, .. } => closure_free_type(elem),
        TypeExpr::Fn { .. } => panic!("`Fn` type `{ty}` survived monomorphization"),
    }
}

pub fn closure_free_expr(e: &Expr) {
    match e {
        Expr::Closure { .. } => panic!("closure literal survived monomorphization"),
        Expr::CallExpr { .. } => panic!("indirect call survived monomorphization"),
        Expr::Cast { ty, .. } => closure_free_type(ty),
        Expr::Call { type_args, .. } => type_args.iter().for_each(closure_free_type),
        _ => {}
    }
    e.visit_children(|child| match child {
        AstChild::Expr(c) => closure_free_expr(c),
        AstChild::Block(b) => closure_free_body(b),
    });
}

pub fn closure_free_body(body: &[Stmt]) {
    for s in body {
        if let Stmt::Let { ty, .. } = s {
            ty.iter().for_each(closure_free_type);
        }
        s.visit_children(|child| match child {
            AstChild::Expr(e) => closure_free_expr(e),
            AstChild::Block(b) => closure_free_body(b),
        });
    }
}

/// Monomorphizes `module`, asserts the output is closure-free, deterministic and idempotent,
/// and lowers the input through `SAL-MIR` (monomorphization, lowering and `verify_mir`).
pub fn lower(module: &Module) -> (Module, MirModule) {
    let out = monomorphize_module(module).unwrap_or_else(|e| panic!("mono: {e}"));
    for item in &out.items {
        match item {
            Item::Record(r) => r.fields.iter().for_each(|f| closure_free_type(&f.ty)),
            Item::Choice(c) => c.variants.iter().flat_map(|v| &v.fields).for_each(|f| closure_free_type(&f.ty)),
            Item::Fn(f) => {
                f.sig.params.iter().for_each(|p| closure_free_type(&p.ty));
                closure_free_type(&f.sig.ret);
                closure_free_body(&f.body);
            }
            Item::ExternFn(sig) => sig.params.iter().for_each(|p| closure_free_type(&p.ty)),
            Item::Test(t) => closure_free_body(&t.body),
            Item::Law(_) | Item::Use(_) | Item::Global(_) => {}
            Item::Unit(_) | Item::TypeAlias(_) | Item::Interface(_) => {}
        }
    }
    assert_eq!(monomorphize_module(module).ok(), Some(out.clone()), "deterministic");
    assert_eq!(monomorphize_module(&out).ok(), Some(out.clone()), "idempotent");
    let mir = lower_module_to_mir(module, None).unwrap_or_else(|e| panic!("SAL-MIR: {e}\n{out:#?}"));
    (out, mir)
}

pub fn find_fn<'a>(module: &'a Module, name: &str) -> &'a FnDecl {
    module.items.iter().find_map(|i| match i {
        Item::Fn(f) if f.sig.name == name => Some(f),
        _ => None,
    }).unwrap_or_else(|| panic!("missing function `{name}` in {:?}", names(module)))
}

pub fn names(module: &Module) -> Vec<&str> {
    module.items.iter().map(Item::name).collect()
}

pub fn no_choices(out: &Module, mir: &MirModule) {
    assert!(!out.items.iter().any(|i| matches!(i, Item::Choice(_))), "a choice was synthesized: {:?}", names(out));
    assert!(mir.choices.is_empty(), "SAL-MIR has choices: {:?}", mir.choices.keys().collect::<Vec<_>>());
}

/// The arguments of the first call to `callee` in `body` (statement or `return` position).
pub fn call_args_of<'a>(body: &'a [Stmt], callee: &str) -> &'a [CallArg] {
    body.iter()
        .find_map(|s| match s {
            Stmt::Expr { expr: Expr::Call { callee: c, args, .. }, .. } | Stmt::Return { value: Some(Expr::Call { callee: c, args, .. }), .. } if c == callee => Some(args.as_slice()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no call to `{callee}` in {body:#?}"))
}
