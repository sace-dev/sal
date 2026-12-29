//! Small constructors for synthesized SAL AST (spans are the default `0:0`).

use sal_core::ast::{
    BinOp, CallArg, EffectSet, Expr, FnDecl, FnSig, MatchArm, Param, ParamMode, Pattern, Span, Stmt,
    TypeExpr, UnaryOp, Visibility,
};

const SP: Span = Span::new(0, 0);

pub(crate) fn named(name: &str) -> TypeExpr {
    TypeExpr::named(name)
}

pub(crate) fn var(name: &str) -> Expr {
    Expr::Var(name.to_string(), SP)
}

pub(crate) fn int(value: i128) -> Expr {
    Expr::IntLit(value, SP)
}

/// `-value` as SAL spells it (a negated literal).
// @sace-calls int
// @sace-calls new
pub(crate) fn neg(value: i128) -> Expr {
    Expr::Unary { op: UnaryOp::Neg, expr: Box::new(int(value)), span: SP }
}

pub(crate) fn boolean(value: bool) -> Expr {
    Expr::BoolLit(value, SP)
}

// @sace-calls new
pub(crate) fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), span: SP }
}

// @sace-calls new
pub(crate) fn not(expr: Expr) -> Expr {
    Expr::Unary { op: UnaryOp::Not, expr: Box::new(expr), span: SP }
}

// @sace-calls new
pub(crate) fn field(base: Expr, name: &str) -> Expr {
    Expr::FieldAccess { base: Box::new(base), field: name.to_string(), span: SP }
}

// @sace-calls new
pub(crate) fn cast(expr: Expr, ty: TypeExpr) -> Expr {
    Expr::Cast { expr: Box::new(expr), ty, span: SP }
}

pub(crate) fn arg(expr: Expr) -> CallArg {
    CallArg { mode: ParamMode::Read, name: None, expr, span: SP }
}

/// A positional `read` call.
// @sace-calls arg
// @sace-calls new
pub(crate) fn call(callee: &str, args: Vec<Expr>) -> Expr {
    Expr::Call { callee: callee.to_string(), args: args.into_iter().map(arg).collect(), span: SP, type_args: Vec::new() }
}

/// A call with prepared arguments (constructors with named fields keep their modes).
// @sace-calls new
pub(crate) fn call_args(callee: &str, args: Vec<CallArg>, span: Span) -> Expr {
    Expr::Call { callee: callee.to_string(), args, span, type_args: Vec::new() }
}

/// A one-field constructor `callee(field: expr)` keeping the payload's argument mode.
// @sace-calls call_args
pub(crate) fn ctor1(callee: &str, field_name: &str, mode: ParamMode, expr: Expr, span: Span) -> Expr {
    let arg = CallArg { mode, name: Some(field_name.to_string()), expr, span };
    call_args(callee, vec![arg], span)
}

pub(crate) fn ret(expr: Expr) -> Stmt {
    Stmt::Return { value: Some(expr), span: SP }
}

pub(crate) fn let_(name: &str, ty: Option<TypeExpr>, value: Expr) -> Stmt {
    Stmt::Let { mutable: false, name: name.to_string(), ty, value, span: SP }
}

pub(crate) fn var_(name: &str, ty: Option<TypeExpr>, value: Expr) -> Stmt {
    Stmt::Let { mutable: true, name: name.to_string(), ty, value, span: SP }
}

// @sace-calls var
pub(crate) fn assign(name: &str, value: Expr) -> Stmt {
    Stmt::Assign { target: var(name), value, span: SP }
}

// @sace-calls new
pub(crate) fn if_(cond: Expr, then_body: Vec<Stmt>) -> Stmt {
    Stmt::If { cond, then_body, else_body: Vec::new(), span: SP }
}

pub(crate) fn while_(cond: Expr, body: Vec<Stmt>) -> Stmt {
    Stmt::While { cond, body, span: SP }
}

pub(crate) fn for_(var_name: &str, start: Expr, end: Expr, body: Vec<Stmt>) -> Stmt {
    Stmt::ForRange { var: var_name.to_string(), start, end, body, span: SP }
}

pub(crate) fn value(expr: Expr) -> Stmt {
    Stmt::Expr { expr, span: SP }
}

pub(crate) fn arm(pattern: Pattern, body: Vec<Stmt>) -> MatchArm {
    MatchArm { pattern, guard: None, body, span: SP }
}

pub(crate) fn variant(name: &str, bindings: Vec<String>) -> Pattern {
    Pattern::simple_variant(name, bindings)
}

pub(crate) fn match_stmt(scrutinee: Expr, arms: Vec<MatchArm>) -> Stmt {
    Stmt::Match { scrutinee, arms, span: SP }
}

// @sace-calls new
pub(crate) fn match_expr(scrutinee: Expr, arms: Vec<MatchArm>, span: Span) -> Expr {
    Expr::Match { scrutinee: Box::new(scrutinee), arms, span }
}

/// A pure, public, top-level function with `read` parameters.
// @sace-calls new
// @sace-calls signature
pub(crate) fn function(name: &str, params: Vec<(&str, TypeExpr)>, ret_ty: TypeExpr, body: Vec<Stmt>) -> FnDecl {
    FnDecl { sig: signature(name, params, ret_ty), export_name: None, contracts: Vec::new(), body, target_overrides: Vec::new() }
}

/// A pure, public, top-level signature with `read` parameters.
// @sace-calls new
pub(crate) fn signature(name: &str, params: Vec<(&str, TypeExpr)>, ret_ty: TypeExpr) -> FnSig {
    FnSig {
        name: name.to_string(),
        is_unsafe: false,
        is_ghost: false, gpu_stage: None, link_name: None,
        type_params: Vec::new(),
        params: params
            .into_iter()
            .map(|(name, ty)| Param { mode: ParamMode::Read, name: name.to_string(), ty, default: None, span: SP })
            .collect(),
        ret: ret_ty,
        effects: EffectSet::none(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span: SP,
    }
}
