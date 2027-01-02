use super::exprs::{POSTFIX_PRECEDENCE, UNARY_PRECEDENCE, binary_precedence};
use crate::ast::{BinOp, CallArg, ContractClause, Expr, FnSig, Item, Module, ParamMode};
use crate::ast::{TypeBinOp, TypeExpr, UnaryOp, Visibility};
use blocks::{format_block, render_branch_expr};
use std::fmt::Write as _;

mod blocks;
mod fibers;

fn format_call_arg_items(args: &[CallArg]) -> Vec<String> {
    args.iter().map(|a| {
        let mode = match a.mode { ParamMode::Read => "", ParamMode::Edit => "edit ", ParamMode::Take => "take " };
        let label = a.name.as_ref().map(|n| format!("{n}: ")).unwrap_or_default();
        format!("{label}{mode}{}", render_expr(&a.expr))
    }).collect()
}

// @sace-calls format_call_arg_items
fn format_call_args(args: &[CallArg]) -> String {
    format_call_arg_items(args).join(", ")
}

/// A SAL string literal for `s`: escapes only what the lexer decodes (`\n`, `\t`, `\r`, `\"`, `\\`)
/// and keeps every other character verbatim (`{:?}` would print `\u{..}`, a lex error).
pub(super) fn format_sal_string(s: &str) -> String {
    let mut out = String::from('"');
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '"' | '\\' => out.extend(['\\', c]),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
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

// @sace-calls format_sal_string
// @sace-calls needs_grouping_after_minus
// @sace-calls render_branch_expr
fn render_expr_at(expr: &Expr, minimum: u8, before_less_than: bool) -> String {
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
        Expr::ChainedCmp { .. } => 3,
        Expr::Unary { .. } | Expr::Try { .. } => UNARY_PRECEDENCE,
        // Block-shaped expressions bind loosest: any operand or callee position groups them.
        Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. } | Expr::Closure { .. } | Expr::Unsafe { .. } => 0,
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
        Expr::StrLit(s, _) => format_sal_string(s),
        Expr::Var(v, _) => v.clone(),
        Expr::GenericValue { name, type_args, .. } => {
            let type_args: Vec<String> = type_args.iter().map(|t| render_type(t, false)).collect();
            format!("{name}{}", type_list(&type_args))
        }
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
            let lhs_min = if op.is_comparison() && matches!(lhs.as_ref(), Expr::ChainedCmp { .. }) {
                precedence + 1
            } else {
                precedence.max(1)
            };
            let lhs = render_expr_at(lhs, lhs_min, *op == BinOp::Lt);
            let rhs = render_expr_at(rhs, precedence + 1, before_less_than);
            format!("{lhs} {op} {rhs}")
        }
        Expr::ChainedCmp { ops, operands, .. } => {
            let mut out = String::new();
            for (i, operand) in operands.iter().enumerate() {
                if i > 0 {
                    let _ = write!(out, " {} ", ops[i - 1]);
                }
                let next_before_lt = if i + 1 == operands.len() {
                    before_less_than
                } else {
                    ops.get(i).copied() == Some(BinOp::Lt)
                };
                out.push_str(&render_expr_at(operand, 4, next_before_lt));
            }
            out
        }
        Expr::FieldAccess { base, field, .. } => format!("{}.{field}", postfix_base(base)),
        Expr::Call { callee, args, type_args, .. } => {
            const RECORD_WRAP_COL: usize = 120;
            let type_args: Vec<String> = type_args.iter().map(|t| render_type(t, false)).collect();
            let tlist = type_list(&type_args);
            let items = format_call_arg_items(args);
            let single = format!("{callee}{tlist}({})", items.join(", "));
            let is_named_record = args.len() >= 2 && args.iter().all(|a| a.name.is_some());
            if is_named_record
                && (single.chars().count() > RECORD_WRAP_COL || items.iter().any(|s| s.contains('\n')))
            {
                let mut out = format!("{callee}{tlist}(\n");
                for item in &items {
                    let _ = writeln!(out, "  {},", item.replace('\n', "\n  "));
                }
                out.push(')');
                out
            } else {
                single
            }
        }
        Expr::MethodCall { receiver, method, args, .. } => format!("{}.{method}({})", postfix_base(receiver), format_call_args(args)),
        Expr::CallExpr { callee, args, .. } => format!("{}({})", render_callee(callee), format_call_args(args)),
        Expr::Old { expr, .. } => format!("old({})", render_expr(expr)),
        Expr::Try { expr, .. } => format!("try {}", unary_operand(expr)),
        Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. } | Expr::Closure { .. } | Expr::Unsafe { .. } => render_branch_expr(expr),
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
        TypeExpr::Fn { ret, effects, contracts, .. } => effects.is_pure() && contracts.is_empty() && ends_in_bare_name(ret),
        TypeExpr::Binary { rhs, .. } => ends_in_bare_name(rhs),
        TypeExpr::Generic { .. } | TypeExpr::Array { .. } | TypeExpr::IntLit(_) | TypeExpr::Group(_) => false,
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
        TypeExpr::IntLit(n) => n.to_string(),
        TypeExpr::Binary { op: TypeBinOp::Pow, lhs, rhs } => {
            format!("{}^{}", render_type(lhs, false), render_type(rhs, false))
        }
        TypeExpr::Binary { op, lhs, rhs } => {
            format!("{} {op} {}", render_type(lhs, false), render_type(rhs, false))
        }
        TypeExpr::Group(inner) => format!("({})", render_type(inner, false)),
        TypeExpr::Fn { params, ret, effects, once, contracts } => {
            let params: Vec<String> = params
                .iter()
                .map(|p| {
                    let mode = if p.mode == ParamMode::Read { String::new() } else { format!("{} ", p.mode) };
                    let name = p.name.as_ref().map(|n| format!("{n}: ")).unwrap_or_default();
                    format!("{mode}{name}{}", render_type(&p.ty, false))
                })
                .collect();
            let has_clause = !effects.is_pure() || effects_follows;
            let ret = render_type(ret, has_clause);
            let keyword = if *once { "FnOnce" } else { "Fn" };
            let mut out = format!("{keyword}({}) returns {ret}", params.join(", "));
            if has_clause {
                let _ = write!(out, " effects {effects}");
            }
            for clause in &contracts.0 {
                match clause {
                    ContractClause::Requires(e, _) => { let _ = write!(out, " requires {}", render_expr(e)); }
                    ContractClause::Ensures(e, _) => { let _ = write!(out, " ensures {}", render_expr(e)); }
                    ContractClause::Decreases(e, _) => { let _ = write!(out, " decreases {}", render_expr(e)); }
                }
            }
            out
        }
    }
}

/// `name: T [= expr]` parameters joined by `, `, prefixing `edit`/`take` and omitting `read`.
fn format_param(p: &crate::ast::Param) -> String {
    let base = match p.mode {
        ParamMode::Read => format!("{}: {}", p.name, render_type(&p.ty, false)),
        mode => format!("{mode} {}: {}", p.name, render_type(&p.ty, false)),
    };
    match &p.default {
        Some(expr) => format!("{base} = {}", render_expr(expr)),
        None => base,
    }
}

// @sace-calls format_param
pub(super) fn format_params(params: &[crate::ast::Param]) -> String {
    params.iter().map(format_param).collect::<Vec<_>>().join(", ")
}

// @sace-calls render_signature_with_contracts
pub fn render_signature(sig: &FnSig) -> String {
    render_signature_with_contracts(sig, false)
}

// @sace-calls type_list
fn render_signature_with_contracts(sig: &FnSig, has_contracts: bool) -> String {
    const SIG_EFFECTS_WRAP_COL: usize = 120;
    const SIG_PARAMS_WRAP_COL: usize = 120;

    let base_prefix = if sig.is_unsafe { "unsafe function" } else if sig.is_ghost { "ghost function" } else { "function" };
    let prefix = match sig.gpu_stage {
        Some(stage) => format!("{stage} {base_prefix}"),
        None => base_prefix.to_string(),
    };
    let head = format!("{prefix} {}{}", sig.name, type_list(&sig.type_params));
    // @sace-calls format_param
    let param_items: Vec<String> = sig.params.iter().map(format_param).collect();
    let inline_params = param_items.join(", ");
    // Pure functions omit `effects none`; the parser defaults an absent clause to pure.
    let effects_clause = if sig.effects.is_pure() {
        None
    } else {
        Some(format!("effects {}", sig.effects))
    };

    let omit_ret = matches!(&sig.ret, TypeExpr::Named(name) if name == "Unit");
    let ret_inline = if omit_ret {
        String::new()
    } else {
        format!(" returns {}", render_type(&sig.ret, effects_clause.is_some()))
    };
    let single_line = match &effects_clause {
        Some(clause) => format!("{head}({inline_params}){ret_inline} {clause}"),
        None => format!("{head}({inline_params}){ret_inline}"),
    };
    if !has_contracts && single_line.chars().count() <= SIG_EFFECTS_WRAP_COL {
        return single_line;
    }

    // Move `effects` onto its own indented line when contracts follow or the header exceeds 120
    // columns; across a newline `parse_fn_type` stops before `effects`, so `effects_follows` is false.
    let ret_standalone = if omit_ret {
        String::new()
    } else {
        format!(" returns {}", render_type(&sig.ret, false))
    };
    let header_no_effects = format!("{head}({inline_params}){ret_standalone}");
    let mut out = if !param_items.is_empty() && header_no_effects.chars().count() > SIG_PARAMS_WRAP_COL {
        format!("{head}(\n  {}\n){ret_standalone}", param_items.join(",\n  "))
    } else {
        header_no_effects
    };
    if let Some(clause) = effects_clause {
        let _ = write!(out, "\n  {clause}");
    }
    out
}

/// Renders an item with its `private` prefix and `namespace a.b ... end` wrapper, so a
/// single printed item re-parses with the same scope.
// @sace-calls render_item_body
pub fn render_item(item: &Item) -> String {
    let mut body = render_item_body(item);
    if !matches!(item, Item::Use(_)) && item.visibility() == Visibility::Private {
        body.insert_str(0, "private ");
    }
    match item.namespace_path() {
        [] => body,
        path => format!("namespace {}\n{body}end\n", path.join(".")),
    }
}

// @sace-calls type_list
// @sace-calls format_sal_string
// @sace-calls format_block
// @sace-calls render_signature_with_contracts
fn render_item_body(item: &Item) -> String {
    let mut out = String::new();
    match item {
        Item::Unit(u) => {
            let must = if u.is_must { "must " } else { "" };
            let tparams = type_list(&u.type_params);
            if u.is_affine {
                let delta = u.delta.as_ref().map(|d| format!(" delta {}", render_type(d, false))).unwrap_or_default();
                let _ = writeln!(out, "{must}affine unit {}{tparams}: {}{delta}", u.name, render_type(&u.base, false));
            } else if u.is_derived {
                let _ = writeln!(out, "{must}unit {}{tparams} = {}", u.name, render_type(&u.base, false));
            } else {
                let _ = writeln!(out, "{must}unit {}{tparams}: {}", u.name, render_type(&u.base, false));
            }
        }
        Item::TypeAlias(t) => {
            let _ = write!(out, "type {}{} = {}", t.name, type_list(&t.type_params), render_type(&t.base, false));
            if let Some(pred) = &t.predicate {
                let _ = write!(out, " where {}", render_expr(pred));
            }
            out.push('\n');
        }
        Item::Record(r) => {
            let prefix = r.keyword_prefix();
            let _ = writeln!(out, "{prefix} {}{}", r.name, type_list(&r.type_params));
            for f in &r.fields {
                let p = if f.is_private { "private " } else { "" };
                let g = if f.is_ghost { "ghost " } else { "" };
                let _ = writeln!(out, "  {p}{g}{}: {}", f.name, render_type(&f.ty, false));
            }
            for (inv, _) in &r.invariants {
                let _ = writeln!(out, "  invariant {}", render_expr(inv).replace('\n', "\n  "));
            }
            out.push_str("end\n");
        }
        Item::Choice(c) => {
            let prefix = if c.is_must {
                "must choice"
            } else if c.is_ghost {
                "ghost choice"
            } else {
                "choice"
            };
            let _ = writeln!(out, "{prefix} {}{}", c.name, type_list(&c.type_params));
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
        Item::Fn(f) => {
            if let Some(c_name) = &f.export_name {
                let _ = write!(out, "export {} ", format_sal_string(c_name));
            }
            let _ = writeln!(
                out,
                "{}",
                render_signature_with_contracts(&f.sig, !f.contracts.is_empty() || !f.guarantees.is_empty())
            );
            for c in &f.contracts {
                match c {
                    // A multi-line `if` / `match` continues at the clause's indentation.
                    ContractClause::Requires(e, _) => {
                        let _ = writeln!(out, "  requires {}", render_expr(e).replace('\n', "\n  "));
                    }
                    ContractClause::Ensures(e, _) => {
                        let _ = writeln!(out, "  ensures {}", render_expr(e).replace('\n', "\n  "));
                    }
                    ContractClause::Decreases(e, _) => {
                        let _ = writeln!(out, "  decreases {}", render_expr(e).replace('\n', "\n  "));
                    }
                }
            }
            for g in &f.guarantees {
                let _ = writeln!(out, "  {g}");
            }
            if f.target_overrides.is_empty() {
                out.push_str("do\n");
                format_block(&mut out, &f.body, 2);
            } else {
                out.push_str("default\n");
                format_block(&mut out, &f.body, 2);
                for ov in &f.target_overrides {
                    let _ = writeln!(out, "target({})", ov.target.keyword());
                    format_block(&mut out, &ov.body, 2);
                }
            }
            out.push_str("end\n");
        }
        Item::ExternFn(sig) => match &sig.link_name {
            Some(c_name) => _ = writeln!(out, "extern {} {}", format_sal_string(c_name), render_signature(sig)),
            None => _ = writeln!(out, "extern {}", render_signature(sig)),
        },
        // @sace-calls render_law
        Item::Law(law) => out.push_str(&super::laws::render_law(law)),
        Item::Use(u) => match &u.alias {
            Some(alias) => { let _ = writeln!(out, "use {} as {alias}", u.path.join("::")); }
            None => { let _ = writeln!(out, "use {}", u.path.join("::")); }
        },
        Item::Test(t) => {
            let _ = writeln!(out, "test {} effects {}", format_sal_string(&t.name), t.effects);
            out.push_str("do\n");
            format_block(&mut out, &t.body, 2);
            out.push_str("end\n");
        }
        Item::Global(g) => {
            let kw = if g.is_thread_local { "thread_local" } else { "global" };
            let _ = writeln!(out, "{kw} var {}: {} = {}", g.name, render_type(&g.ty, false), render_expr(&g.value));
        }
        Item::Const(c) => match &c.ty {
            Some(ty) => { let _ = writeln!(out, "const {}: {} = {}", c.name, render_type(ty, false), render_expr(&c.value)); }
            None => { let _ = writeln!(out, "const {} = {}", c.name, render_expr(&c.value)); }
        },
        Item::Flags(f) => {
            match &f.backing {
                Some(ty) => { let _ = writeln!(out, "flags {}: {}", f.name, render_type(ty, false)); }
                None => { let _ = writeln!(out, "flags {}", f.name); }
            }
            for m in &f.members {
                let _ = writeln!(out, "  {} = {}", m.name, render_expr(&m.value));
            }
            out.push_str("end\n");
        }
    }
    out
}

// @sace-calls render_item_body
pub fn render_module(module: &Module) -> String {
    let mut out = String::new();
    let mut open_ns: Option<&[String]> = None;
    let mut prev_top_use = false;
    for item in &module.items {
        let ns = item.namespace_path();
        let same_ns = !ns.is_empty() && open_ns == Some(ns);
        let is_top_use = matches!(item, Item::Use(_)) && ns.is_empty();
        if !same_ns && open_ns.take().is_some() {
            out.push_str("end\n");
        }
        if !(out.is_empty() || (prev_top_use && is_top_use)) {
            out.push('\n');
        }
        prev_top_use = is_top_use;
        if !same_ns && !ns.is_empty() {
            let _ = writeln!(out, "namespace {}", ns.join("."));
            open_ns = Some(ns);
        }
        let mut body = render_item_body(item);
        if !matches!(item, Item::Use(_)) && item.visibility() == Visibility::Private {
            body.insert_str(0, "private ");
        }
        if ns.is_empty() {
            out.push_str(&body);
        } else {
            for line in body.split_inclusive('\n') {
                if line != "\n" {
                    out.push_str("  ");
                }
                out.push_str(line);
            }
        }
    }
    if open_ns.is_some() {
        out.push_str("end\n");
    }
    out
}
