use super::exprs::{POSTFIX_PRECEDENCE, UNARY_PRECEDENCE, binary_precedence};
use crate::ast::{
    BinOp, CallArg, ContractClause, Expr, FnSig, Item, MatchArm, Module, ParamMode, Pattern, Stmt,
    TypeExpr, UnaryOp, Visibility,
};
use std::fmt::Write as _;

fn format_call_args(args: &[CallArg]) -> String {
    args.iter()
        .map(|a| {
            let mode = match a.mode {
                ParamMode::Read => "",
                ParamMode::Edit => "edit ",
                ParamMode::Take => "take ",
            };
            let label = a
                .name
                .as_ref()
                .map(|n| format!("{n}: "))
                .unwrap_or_default();
            format!("{label}{mode}{}", render_expr(&a.expr))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn render_expr(expr: &Expr) -> String {
    // @sace-calls render_expr_at
    render_expr_at(expr, 0, false)
}

fn needs_grouping_after_minus(expr: &Expr) -> bool {
    match expr {
        // An integer token after a minus is parsed directly as a signed
        // literal. Two adjacent minus signs would start a comment.
        Expr::IntLit(..) | Expr::Unary { op: UnaryOp::Neg, .. } => true,
        Expr::FieldAccess { base, .. }
        | Expr::MethodCall { receiver: base, .. }
        | Expr::Cast { expr: base, .. }
        | Expr::UnitWrap { expr: base, .. } => needs_grouping_after_minus(base),
        _ => false,
    }
}

fn render_expr_at(expr: &Expr, minimum: u8, before_less_than: bool) -> String {
    // @sace-calls needs_grouping_after_minus
    // @sace-calls render_branch_expr
    if let Expr::Call { callee, args, .. } = expr
        && let Some(word) = callee.strip_prefix("$spec.")
    {
        match args.as_slice() {
            [lo, hi, body] => {
                let var = body.name.as_deref().unwrap_or_default();
                let text = format!("{word} {var} in {}..{} => {}", render_expr(&lo.expr), render_expr(&hi.expr), render_expr(&body.expr));
                return if minimum == 0 { text } else { format!("({text})") };
            }
            [value] => return format!("{word} {}", render_expr(&value.expr)),
            _ => {}
        }
    }
    let precedence = match expr {
        Expr::Binary { op, .. } => binary_precedence(*op),
        Expr::Unary { .. } | Expr::Try { .. } => UNARY_PRECEDENCE,
        // Block-shaped expressions bind loosest: any operand or callee position groups them.
        Expr::If { .. } | Expr::Match { .. } | Expr::Closure { .. } => 0,
        _ => POSTFIX_PRECEDENCE,
    };
    // After a bare type name in a cast, the parser reads '<' as a
    // generic argument list. Only the rightmost expression can meet it.
    if precedence < minimum
        || (before_less_than && matches!(expr, Expr::Cast { ty, .. } if ends_in_bare_name(ty)))
    {
        return format!("({})", render_expr(expr));
    }

    let postfix_base = |base| render_expr_at(base, POSTFIX_PRECEDENCE, false);
    let unary_operand = |operand| render_expr_at(operand, UNARY_PRECEDENCE, before_less_than);
    match expr {
        Expr::IntLit(n, _) => n.to_string(),
        Expr::FloatLit(_, raw, _) => raw.clone(),
        Expr::BoolLit(b, _) => b.to_string(),
        Expr::StrLit(s, _) => format!("{s:?}"),
        Expr::Var(v, _) => v.clone(),
        Expr::UnitWrap { expr, unit, .. } => format!("{} {unit}", postfix_base(expr)),
        Expr::Cast { expr, ty, .. } => format!("{} as {}", postfix_base(expr), render_type(ty, false)),
        Expr::Unary { op, expr, .. } => match op {
            UnaryOp::Neg if needs_grouping_after_minus(expr) => format!("-({})", render_expr(expr)),
            UnaryOp::Neg => format!("-{}", unary_operand(expr)),
            UnaryOp::Not => format!("not {}", unary_operand(expr)),
            UnaryOp::BitNot => format!("~{}", unary_operand(expr)),
        },
        Expr::Binary { op, lhs, rhs, .. } => {
            // The parser reduces equal precedence on the left. On the right
            // equal precedence requires grouping even for associative operators.
            let lhs = render_expr_at(lhs, precedence.max(1), *op == BinOp::Lt);
            let rhs = render_expr_at(rhs, precedence + 1, before_less_than);
            format!("{lhs} {op} {rhs}")
        }
        Expr::FieldAccess { base, field, .. } => format!("{}.{field}", postfix_base(base)),
        Expr::Call { callee, args, type_args, .. } => {
            let a = format_call_args(args);
            let type_args: Vec<String> = type_args.iter().map(|t| render_type(t, false)).collect();
            format!("{callee}{}({a})", type_list(&type_args))
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let a = format_call_args(args);
            format!("{}.{method}({a})", postfix_base(receiver))
        }
        Expr::CallExpr { callee, args, .. } => format!("{}({})", render_callee(callee), format_call_args(args)),
        Expr::Old { expr, .. } => format!("old({})", render_expr(expr)),
        Expr::Try { expr, .. } => format!("try {}", unary_operand(expr)),
        Expr::If { .. } | Expr::Match { .. } | Expr::Closure { .. } => render_branch_expr(expr),
        Expr::ArrayLit { elements, repeat, .. } => {
            let items = elements.iter().map(render_expr).collect::<Vec<_>>().join(", ");
            repeat.map_or_else(|| format!("[{items}]"), |count| format!("[{items}; {count}]"))
        }
    }
}

/// Renders a `CallExpr` callee. Only a callee ending in `)` (a direct, method, indirect or `old`
/// call) prints bare, as in `makeAdder(1)(2)`; anything else is grouped, so `(r.cb)(1)` and
/// `(g)(1)` never reparse as the method call `r.cb(1)` or the direct call `g(1)`.
fn render_callee(callee: &Expr) -> String {
    match callee {
        Expr::Call { .. } | Expr::MethodCall { .. } | Expr::CallExpr { .. } | Expr::Old { .. } => render_expr(callee),
        _ => format!("({})", render_expr(callee)),
    }
}

/// True when a type's printed text ends in a bare name, which a following `<` would extend
/// into a generic argument list (`x as Fn(Int) returns Int < y`).
fn ends_in_bare_name(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(_) => true,
        TypeExpr::Fn { ret, effects, .. } => effects.is_pure() && ends_in_bare_name(ret),
        TypeExpr::Generic { .. } | TypeExpr::Array { .. } => false,
    }
}

/// Renders a block-shaped expression (`if`, `match`, or a closure) with indentation
/// relative to column 0. Callers re-indent continuation lines to their own depth, so
/// nested closures indent correctly at any statement level.
// @sace-calls format_match_arms
fn render_branch_expr(expr: &Expr) -> String {
    let mut out = String::new();
    match expr {
        Expr::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "if {}", render_expr(cond));
            format_if_tail(&mut out, then_body, else_body, 0);
        }
        Expr::Match { scrutinee, arms, .. } => {
            let _ = writeln!(out, "match {}", render_expr(scrutinee));
            format_match_arms(&mut out, arms, 0);
        }
        Expr::Closure { params, ret_type, effects, body, .. } => {
            // A pure closure omits `effects none`; the parser defaults an absent clause to pure.
            let effects = if effects.is_pure() { String::new() } else { format!(" effects {effects}") };
            let ret = render_type(ret_type, !effects.is_empty());
            let _ = writeln!(out, "function({}) returns {ret}{effects} do", format_params(params));
            format_block(&mut out, body, 2);
        }
        _ => return render_expr(expr),
    }
    out.push_str("end");
    out
}

// @sace-calls format_block
fn format_match_arms(out: &mut String, arms: &[MatchArm], indent: usize) {
    let pad = " ".repeat(indent);
    for arm in arms {
        if matches!(arm.pattern, Pattern::Wildcard) {
            let _ = writeln!(out, "{pad}  else");
        } else {
            let _ = writeln!(out, "{pad}  case {}", format_pattern(&arm.pattern));
        }
        format_block(out, &arm.body, indent + 4);
    }
}

fn format_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wildcard => "_".to_string(),
        Pattern::Variant { name, bindings } if bindings.is_empty() => name.clone(),
        Pattern::Variant { name, bindings } => format!("{name}({})", bindings.join(", ")),
        Pattern::Int(n) => n.to_string(),
        Pattern::UInt128(n) => n.to_string(),
        Pattern::Bool(b) => b.to_string(),
    }
}

pub fn format_if_tail(out: &mut String, then_body: &[Stmt], else_body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    format_block(out, then_body, indent + 2);
    if let [Stmt::If { cond: elif_cond, then_body: elif_then, else_body: elif_else, .. }] = else_body {
        let _ = writeln!(out, "{pad}else if {}", render_expr(elif_cond));
        format_if_tail(out, elif_then, elif_else, indent);
    } else if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}else");
        format_block(out, else_body, indent + 2);
    }
}

// @sace-calls format_record_take_line
// @sace-calls format_stmt
fn format_block(out: &mut String, body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    let mut idx = 0;
    while idx < body.len() {
        if let Stmt::Let { name, ty: Some(record), value, .. } = &body[idx] && name.starts_with("$take") {
            idx += 1 + format_record_take_line(out, &pad, "", name, record, value, &body[idx + 1..]);
        } else {
            format_stmt(out, &body[idx], indent);
            idx += 1;
        }
    }
}

// @sace-calls format_record_take_line
fn format_stmt(out: &mut String, stmt: &Stmt, indent: usize) {
    // @sace-calls format_match_arms
    let pad = " ".repeat(indent);
    // Multi-line `if`/`match` expressions continue at the statement's indentation.
    let render_expr = |e: &Expr| render_expr(e).replace('\n', &format!("\n{pad}"));
    match stmt {
        Stmt::Let { mutable, name, ty, value, .. } => {
            let m = if *mutable { "mut " } else { "" };
            let t = ty.as_ref().map(|t| format!(": {}", render_type(t, false))).unwrap_or_default();
            let _ = writeln!(out, "{pad}let {m}{name}{t} = {}", render_expr(value));
        }
        Stmt::Assign { target, value, .. } => {
            let _ = writeln!(out, "{pad}{} = {}", render_expr(target), render_expr(value));
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "{pad}if {}", render_expr(cond));
            format_if_tail(out, then_body, else_body, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::While { cond, body, .. } => {
            let _ = writeln!(out, "{pad}while {}", render_expr(cond));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::ForRange { var, start, end, body, .. } => {
            let _ = writeln!(out, "{pad}for {var} in {}..{}", render_expr(start), render_expr(end));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Defer { body, .. } => {
            if let Some((Stmt::Let { name, ty: Some(record), value, .. }, rest)) = body.split_first()
                && name.starts_with("$take")
            {
                format_record_take_line(out, &pad, "defer ", name, record, value, rest);
            } else if let [inner] = body.as_slice() {
                let mut text = String::new();
                format_stmt(&mut text, inner, 0);
                let _ = writeln!(out, "{pad}defer {}", text.trim_end().replace('\n', &format!("\n{pad}")));
            } else {
                for inner in body { format_stmt(out, inner, indent); }
            }
        }
        Stmt::Break(_) => { let _ = writeln!(out, "{pad}break"); }
        Stmt::Continue(_) => { let _ = writeln!(out, "{pad}continue"); }
        Stmt::Match { scrutinee, arms, .. } => {
            let _ = writeln!(out, "{pad}match {}", render_expr(scrutinee));
            format_match_arms(out, arms, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Return { value: Some(e), .. } => { let _ = writeln!(out, "{pad}return {}", render_expr(e)); }
        Stmt::Return { value: None, .. } => { let _ = writeln!(out, "{pad}return"); }
        Stmt::Expr { expr, .. } => { let _ = writeln!(out, "{pad}{}", render_expr(expr)); }
    }
}

/// `<a, b>` for type parameters or arguments; empty when there are none. Written tight
/// against the name so it never reads as a spaced `<` comparison.
fn type_list<T: std::fmt::Display>(items: &[T]) -> String {
    if items.is_empty() {
        return String::new();
    }
    format!("<{}>", items.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "))
}

/// Renders a type as its `Display` does, except where that text is ambiguous: the parser binds
/// a same-line `effects` clause to the innermost trailing function type. A pure trailing `Fn`
/// therefore spells out `effects none` when `effects_follows` (its owner's clause comes next).
pub(super) fn render_type(ty: &TypeExpr, effects_follows: bool) -> String {
    match ty {
        TypeExpr::Named(name) => name.clone(),
        TypeExpr::Generic { name, args } => {
            let args: Vec<String> = args.iter().map(|a| render_type(a, false)).collect();
            format!("{name}<{}>", args.join(", "))
        }
        TypeExpr::Array { elem, size } => format!("Array<{}, {size}>", render_type(elem, false)),
        TypeExpr::Fn { params, ret, effects, once } => {
            let params: Vec<String> = params
                .iter()
                .map(|p| match p.mode {
                    ParamMode::Read => render_type(&p.ty, false),
                    mode => format!("{mode} {}", render_type(&p.ty, false)),
                })
                .collect();
            // Any clause printed here (even `effects none`) follows `ret`, which must then spell its own.
            let has_clause = !effects.is_pure() || effects_follows;
            let ret = render_type(ret, has_clause);
            let keyword = if *once { "FnOnce" } else { "Fn" };
            let clause = if has_clause { format!(" effects {effects}") } else { String::new() };
            format!("{keyword}({}) returns {ret}{clause}", params.join(", "))
        }
    }
}

/// `name: T` parameters joined by `, `, prefixing `edit`/`take` and omitting the default `read`.
pub(super) fn format_params(params: &[crate::ast::Param]) -> String {
    params.iter().map(|p| match p.mode {
        ParamMode::Read => format!("{}: {}", p.name, render_type(&p.ty, false)),
        mode => format!("{mode} {}: {}", p.name, render_type(&p.ty, false)),
    }).collect::<Vec<_>>().join(", ")
}

// @sace-calls type_list
pub fn render_signature(sig: &FnSig) -> String {
    // A same-line `effects` after a returned `Fn` type would bind to that type, so a pure
    // signature returning one omits its clause (absent means pure, as in the parser).
    let clause = if sig.effects.is_pure() && matches!(sig.ret, TypeExpr::Fn { .. }) {
        String::new()
    } else {
        format!(" effects {}", sig.effects)
    };
    format!(
        "function {}{}({}) returns {}{clause}",
        sig.name,
        type_list(&sig.type_params),
        format_params(&sig.params),
        render_type(&sig.ret, !clause.is_empty()),
    )
}

/// Renders an item with its `private` prefix and `namespace a.b ... end` wrapper, so a
/// single printed item re-parses with the same scope.
// @sace-calls render_item_body
pub fn render_item(item: &Item) -> String {
    let mut body = render_item_body(item);
    if item.visibility() == Visibility::Private {
        body.insert_str(0, "private ");
    }
    match item.namespace_path() {
        [] => body,
        path => format!("namespace {}\n{body}end\n", path.join(".")),
    }
}

// @sace-calls type_list
fn render_item_body(item: &Item) -> String {
    let mut out = String::new();
    match item {
        Item::Unit(u) => {
            let _ = writeln!(out, "unit {}: {}", u.name, u.base);
        }
        Item::Record(r) => {
            let prefix = if r.is_must { "must record" } else { "record" };
            let _ = writeln!(out, "{prefix} {}{}", r.name, type_list(&r.type_params));
            for f in &r.fields {
                let _ = writeln!(out, "  {}: {}", f.name, render_type(&f.ty, false));
            }
            out.push_str("end\n");
        }
        Item::Choice(c) => {
            let _ = writeln!(out, "choice {}{}", c.name, type_list(&c.type_params));
            for v in &c.variants {
                if v.fields.is_empty() {
                    let _ = writeln!(out, "  {}", v.name);
                } else {
                    let fields: Vec<String> = v
                        .fields
                        .iter()
                        .map(|f| format!("{}: {}", f.name, render_type(&f.ty, false)))
                        .collect();
                    let _ = writeln!(out, "  {}({})", v.name, fields.join(", "));
                }
            }
            out.push_str("end\n");
        }
        Item::Interface(iface) => {
            let _ = writeln!(out, "interface {}", iface.name);
            for m in &iface.methods {
                let _ = writeln!(out, "  {}", render_signature(m));
            }
            out.push_str("end\n");
        }
        Item::Fn(f) => {
            let _ = writeln!(out, "{}", render_signature(&f.sig));
            for c in &f.contracts {
                match c {
                    ContractClause::Requires(e, _) => {
                        let _ = writeln!(out, "  requires {}", render_expr(e));
                    }
                    ContractClause::Ensures(e, _) => {
                        let _ = writeln!(out, "  ensures {}", render_expr(e));
                    }
                }
            }
            out.push_str("do\n");
            format_block(&mut out, &f.body, 2);
            out.push_str("end\n");
        }
        Item::ExternFn(sig) => _ = writeln!(out, "extern {}", render_signature(sig)),
        // @sace-calls render_law
        Item::Law(law) => out.push_str(&super::laws::render_law(law)),
        Item::Test(t) => {
            let _ = writeln!(out, "test {:?} effects {}", t.name, t.effects);
            out.push_str("do\n");
            format_block(&mut out, &t.body, 2);
            out.push_str("end\n");
        }
    }
    out
}

pub fn render_module(module: &Module) -> String {
    let mut out = String::new();
    for (i, item) in module.items.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(&render_item(item));
    }
    out
}

fn format_record_take_line(
    out: &mut String, pad: &str, prefix: &str, name: &str, record: &TypeExpr, value: &Expr, rest: &[Stmt],
) -> usize {
    let mut fields = Vec::new();
    let mut count = 0;
    for stmt in rest {
        let Stmt::Let { name: binding, value: Expr::FieldAccess { base, field, .. }, .. } = stmt else { break };
        if !matches!(base.as_ref(), Expr::Var(n, _) if n == name) { break; }
        let dest = if binding.starts_with("$ignore") { "_" } else { binding };
        fields.push(if dest == field { field.clone() } else { format!("{field}: {dest}") });
        count += 1;
    }
    let _ = writeln!(out, "{pad}{prefix}let {record}({}) = take {}", fields.join(", "), render_expr(value));
    count
}
