//! Function and test body tokens: calls, constructors, unit wraps and `let` / `case` binders.

use super::closure::{at_closure, bind_local, drop_locals, scan_closure, scan_let_binder};
use super::{
    RenameCursor, ahead_kind, bump_tok, consume_ident, consume_path, cur_kind, next_non_newline, path_end,
    scan_cast_type, scan_type_expr, skip_line_breaks,
};

/// True when token `b` starts exactly where token `a` (spelled with `width` characters) ends.
fn touches(a: &Token, width: usize, b: &Token) -> bool {
    let width = u32::try_from(width).ok();
    a.span.line == b.span.line && width.and_then(|w| a.span.col.checked_add(w)) == Some(b.span.col)
}

/// Whether `kind` can start an expression (used to distinguish value-position `id<Int>` from
/// comparisons like `f(a<b, c>d)`).
fn can_start_expr(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_)
            | TokenKind::Int(_)
            | TokenKind::Float(_, _)
            | TokenKind::Str(_)
            | TokenKind::InterpStr(_)
            | TokenKind::Minus
            | TokenKind::Not
            | TokenKind::Tilde
            | TokenKind::Try
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::True
            | TokenKind::False
            | TokenKind::If
            | TokenKind::Match
            | TokenKind::Function
            | TokenKind::Old
    )
}

/// Index of the `>` closing explicit call or value-position type arguments `<...>` that start
/// at `start`; `None` for a comparison. Mirrors `sal_core`'s `type_args_kind`: the `<` touches
/// the callee, the list holds only type tokens (or `Fn` contract clauses), and the closing `>`
/// either touches `(` (`f<T>(...)`) or is followed by a non-expression token (`let g = id<Int>`,
/// `apply(id<Int>, 12)`).
// @sace-calls touches
// @sace-calls can_start_expr
fn call_type_args_close(cur: &RenameCursor<'_>, start: usize) -> Option<usize> {
    let callee = cur.tokens.get(start.checked_sub(1)?)?;
    let TokenKind::Ident(name) = &callee.kind else { return None };
    if !touches(callee, name.chars().count(), cur.tokens.get(start)?) {
        return None;
    }
    let prev = |i: usize| i.checked_sub(1).and_then(|j| cur.tokens.get(j)).map(|t| &t.kind);
    let (mut depth, mut parens) = (0_i64, 0_i64);
    let (mut in_contract, mut contract_depth) = (false, 0_i64);
    let mut idx = start;
    while let Some(tok) = cur.tokens.get(idx) {
        if in_contract {
            match tok.kind {
                TokenKind::Newline | TokenKind::Eof => return None,
                TokenKind::LParen | TokenKind::LBracket => contract_depth += 1,
                TokenKind::RParen => {
                    if contract_depth > 0 {
                        contract_depth -= 1;
                    } else if parens > 0 {
                        parens -= 1;
                        in_contract = false;
                    } else {
                        return None;
                    }
                }
                TokenKind::RBracket => {
                    if contract_depth > 0 {
                        contract_depth -= 1;
                    } else {
                        return None;
                    }
                }
                TokenKind::Comma if contract_depth == 0 => in_contract = false,
                TokenKind::Gt | TokenKind::Shr if contract_depth == 0 => {
                    let width = if tok.kind == TokenKind::Shr { 2 } else { 1 };
                    let next = cur.tokens.get(idx + 1);
                    let touches_paren = next.is_some_and(|n| n.kind == TokenKind::LParen && touches(tok, width, n));
                    if touches_paren || next.is_none_or(|n| !can_start_expr(&n.kind)) {
                        depth -= i64::try_from(width).ok()?;
                        in_contract = false;
                        if depth < 0 {
                            return None;
                        }
                        if depth == 0 {
                            return Some(idx);
                        }
                    }
                }
                _ => {}
            }
            idx += 1;
            continue;
        }
        let (delta, width) = match tok.kind {
            TokenKind::Requires | TokenKind::Ensures => {
                in_contract = true;
                contract_depth = 0;
                (0, 0)
            }
            TokenKind::Lt => (1, 1),
            TokenKind::Gt => (-1, 1),
            TokenKind::Shr => (-2, 2),
            TokenKind::Ident(_)
            | TokenKind::ColonColon
            | TokenKind::Comma
            | TokenKind::Int(_)
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::Caret => (0, 0),
            TokenKind::LParen => {
                parens += 1;
                (0, 0)
            }
            TokenKind::RParen if parens > 0 => {
                parens -= 1;
                (0, 0)
            }
            TokenKind::Read | TokenKind::Edit | TokenKind::Take | TokenKind::Colon if parens > 0 => (0, 0),
            TokenKind::LBracket if matches!(prev(idx), Some(TokenKind::Effects)) => (0, 0),
            TokenKind::Returns | TokenKind::Effects | TokenKind::NoneKw | TokenKind::RBracket => (0, 0),
            _ => return None,
        };
        depth += delta;
        if depth <= 0 {
            if depth < 0 {
                return None;
            }
            let next = cur.tokens.get(idx + 1);
            if next.is_some_and(|n| n.kind == TokenKind::LParen && touches(tok, width, n)) {
                return Some(idx);
            }
            if idx > start + 1 && next.is_none_or(|n| !can_start_expr(&n.kind)) {
                return Some(idx);
            }
            return None;
        }
        idx += 1;
    }
    None
}

/// `callee<T1, T2>(`: renames the callee and every type named in its type arguments.
// @sace-calls call_type_args_close
fn scan_call_with_type_args(cur: &mut RenameCursor<'_>, end: usize) -> bool {
    let Some(close) = call_type_args_close(cur, end) else {
        return false;
    };
    consume_ident(cur, true);
    while cur.idx <= close && *cur_kind(cur) != TokenKind::Eof {
        if matches!(cur_kind(cur), TokenKind::Ident(_)) {
            scan_type_expr(cur, 0);
        } else {
            bump_tok(cur);
        }
    }
    true
}

use sal_core::{Token, TokenKind};

/// Scans a single pattern atom (wildcard, binding, nested/qualified variant, string, range,
/// int, or bool), binding lowercase pattern variables at block `depth`.
// @sace-calls bind_local
fn scan_pattern_atom(cur: &mut RenameCursor<'_>, depth: usize) {
    match cur_kind(cur).clone() {
        TokenKind::Ident(s) if s == "_" => bump_tok(cur),
        TokenKind::Ident(first) => {
            let end = path_end(cur);
            let qualified = end > cur.idx + 1;
            let after = cur.tokens.get(end).map_or(&TokenKind::Eof, |t| &t.kind).clone();
            if qualified || after == TokenKind::LParen || first.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                while cur.idx < end { bump_tok(cur); }
                if *cur_kind(cur) == TokenKind::LParen {
                    bump_tok(cur);
                    while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
                        let start = cur.idx;
                        if let TokenKind::Ident(field) = cur_kind(cur).clone()
                            && field != "_"
                            && *ahead_kind(cur, 1) == TokenKind::Colon
                        {
                            bump_tok(cur); // field label
                            bump_tok(cur); // `:`
                            if matches!(cur_kind(cur), TokenKind::Comma | TokenKind::RParen) {
                                bind_local(cur, &field, depth, false);
                            } else {
                                scan_pattern_tokens(cur, depth);
                            }
                        } else {
                            scan_pattern_tokens(cur, depth);
                        }
                        if *cur_kind(cur) == TokenKind::Comma || cur.idx == start { bump_tok(cur); }
                    }
                    if *cur_kind(cur) == TokenKind::RParen { bump_tok(cur); }
                }
            } else {
                bind_local(cur, &first, depth, false);
                bump_tok(cur);
            }
        }
        TokenKind::Minus | TokenKind::Int(_) => {
            if *cur_kind(cur) == TokenKind::Minus { bump_tok(cur); }
            if matches!(cur_kind(cur), TokenKind::Int(_)) { bump_tok(cur); }
            if matches!(cur_kind(cur), TokenKind::DotDot | TokenKind::DotDotEq) {
                bump_tok(cur);
                if *cur_kind(cur) == TokenKind::Minus { bump_tok(cur); }
                if matches!(cur_kind(cur), TokenKind::Int(_)) { bump_tok(cur); }
            }
        }
        TokenKind::True | TokenKind::False | TokenKind::Str(_) => bump_tok(cur),
        _ => {}
    }
}

/// Scans an or-pattern `p1 | p2 | ...` and binds its variables at block `depth`.
// @sace-calls scan_pattern_atom
pub(super) fn scan_pattern_tokens(cur: &mut RenameCursor<'_>, depth: usize) {
    scan_pattern_atom(cur, depth);
    while *cur_kind(cur) == TokenKind::Pipe {
        bump_tok(cur);
        scan_pattern_atom(cur, depth);
    }
}

/// A `case` pattern (plus optional same-line `if <guard>` consumed without bumping `block_depth`).
// @sace-calls scan_pattern_tokens
fn scan_case_pattern(cur: &mut RenameCursor<'_>, depth: usize) {
    bump_tok(cur); // `case`
    scan_pattern_tokens(cur, depth);
    if *cur_kind(cur) == TokenKind::If {
        bump_tok(cur);
    }
}

/// One identifier or `a::b` path in a body: a call or constructor callee (renamed), a named
/// argument label, a postfix unit wrap (renamed) or a bare name. True when it ends an
/// expression, so a following uppercase name is a unit wrap.
// @sace-calls scan_call_with_type_args
pub(super) fn scan_body_ident(cur: &mut RenameCursor<'_>, prev_expr_end: bool) -> bool {
    let end = path_end(cur);
    let last_upper = matches!(
        cur.tokens.get(end.saturating_sub(1)).map(|t| &t.kind),
        Some(TokenKind::Ident(w)) if w.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
    );
    let next = cur.tokens.get(end).map_or(&TokenKind::Eof, |t| &t.kind);
    if *next == TokenKind::Lt && scan_call_with_type_args(cur, end) {
        false // explicit type arguments: `f<Int32>(x)`, `ns::Box<Cents>(value: 1)`
    } else if *next == TokenKind::LParen {
        consume_ident(cur, true); // fn call or record ctor, possibly `ns::f(...)`
        false
    } else if *next == TokenKind::Colon && end == cur.idx + 1 {
        bump_tok(cur); // named argument / record field label
        bump_tok(cur);
        false
    } else if prev_expr_end && last_upper {
        // @sace-calls consume_path
        consume_path(cur, true, false); // postfix unit wrap `100 Cents`: a type, never shadowed
        true
    } else {
        consume_ident(cur, false); // bare `Expr::Var` (local or 0-field variant)
        true
    }
}

/// A `let` / `var` binder (or record destructuring) whose initialiser is still being scanned:
/// its bound names (with whether each holds a function value), the token index just past its
/// binder and its block depth.
struct PendingLet {
    bindings: Vec<(String, bool)>,
    from: usize,
    depth: usize,
}

/// True at a binary operator (`sal_core`'s `parse_or` operator set).
fn is_binary_op(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Or | TokenKind::And | TokenKind::EqEq | TokenKind::NotEq | TokenKind::Lt | TokenKind::LtEq
            | TokenKind::Gt | TokenKind::GtEq | TokenKind::Plus | TokenKind::Minus | TokenKind::Star
            | TokenKind::Slash | TokenKind::Percent | TokenKind::Amp | TokenKind::Pipe | TokenKind::Caret
            | TokenKind::Shl | TokenKind::Shr
    )
}

/// True when the initialiser of `pending` continues past the newline under the cursor, as
/// `sal_core`'s parser reads it: inside brackets or a block opened since the binder, after
/// `=`, a comma or a binary operator (a trailing `>` / `>>` closes a type such as
/// `as Box<Int>`), or before a line led by a binary operator (a leading `-` continues only
/// inside brackets).
// @sace-calls is_binary_op
fn let_continues(cur: &RenameCursor<'_>, pending: &PendingLet, block_depth: usize) -> bool {
    let toks = cur.tokens.get(pending.from..cur.idx).unwrap_or_default();
    let open: i64 = toks
        .iter()
        .map(|t| match t.kind {
            TokenKind::LParen | TokenKind::LBracket => 1,
            TokenKind::RParen | TokenKind::RBracket => -1,
            _ => 0,
        })
        .sum();
    let prev = toks.iter().rev().map(|t| &t.kind).find(|k| **k != TokenKind::Newline);
    let next = next_non_newline(cur);
    open > 0
        || block_depth > pending.depth
        || prev.is_some_and(|k| {
            matches!(k, TokenKind::Eq | TokenKind::Comma) || (is_binary_op(k) && !matches!(k, TokenKind::Gt | TokenKind::Shr))
        })
        || (is_binary_op(next) && *next != TokenKind::Minus)
}

/// Binds the pending `let` at its own block depth once its initialiser has ended, or
/// unconditionally when `force`d by the next binder.
// @sace-calls let_continues
// @sace-calls bind_local
fn settle_let(cur: &mut RenameCursor<'_>, pending: &mut Option<PendingLet>, block_depth: usize, force: bool) {
    if pending.as_ref().is_some_and(|p| force || !let_continues(cur, p, block_depth))
        && let Some(done) = pending.take()
        && done.depth <= block_depth
    {
        for (name, callable) in done.bindings {
            bind_local(cur, &name, done.depth, callable);
        }
    }
}

/// True when `Record(` or `ns::Record(` starts at `offset` tokens ahead of the cursor.
fn at_record_pattern_at(cur: &RenameCursor<'_>, offset: usize) -> bool {
    if !matches!(ahead_kind(cur, offset), TokenKind::Ident(_)) {
        return false;
    }
    let mut i = offset + 1;
    while *ahead_kind(cur, i) == TokenKind::ColonColon && matches!(ahead_kind(cur, i + 1), TokenKind::Ident(_)) {
        i += 2;
    }
    *ahead_kind(cur, i) == TokenKind::LParen
}

/// True at `let Record(` / `var Record(` (including qualified paths).
// @sace-calls at_record_pattern_at
fn at_destructuring_decl(cur: &RenameCursor<'_>) -> bool {
    let is_kw = *cur_kind(cur) == TokenKind::Let
        || matches!(cur_kind(cur), TokenKind::Ident(word) if word == "var");
    is_kw && at_record_pattern_at(cur, 1)
}

/// True at `var <ident>` inside a record destructuring pattern.
fn at_pattern_var_modifier(cur: &RenameCursor<'_>) -> bool {
    matches!(cur_kind(cur), TokenKind::Ident(word) if word == "var")
        && matches!(ahead_kind(cur, 1), TokenKind::Ident(_))
}

/// Scans `Record(field, var field, field: var name, var field:, field: Nested(..))` in a
/// `let` / `var` destructuring declaration: renames the record type name(s) and collects all
/// bound local variable names (excluding `_`).
// @sace-calls consume_path
// @sace-calls at_pattern_var_modifier
// @sace-calls at_record_pattern_at
fn scan_record_destructure_pattern(cur: &mut RenameCursor<'_>, bindings: &mut Vec<(String, bool)>) {
    consume_path(cur, true, false);
    if *cur_kind(cur) != TokenKind::LParen {
        return;
    }
    bump_tok(cur); // `(`
    skip_line_breaks(cur);
    while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
        let start = cur.idx;
        if at_pattern_var_modifier(cur) {
            bump_tok(cur); // `var`
        }
        if at_record_pattern_at(cur, 0) {
            scan_record_destructure_pattern(cur, bindings);
        } else if let TokenKind::Ident(field) = cur_kind(cur).clone() {
            bump_tok(cur); // field name or positional binder: never rename
            if *cur_kind(cur) == TokenKind::Colon {
                bump_tok(cur); // `:`
                skip_line_breaks(cur);
                if matches!(cur_kind(cur), TokenKind::Comma | TokenKind::RParen) {
                    if field != "_" {
                        bindings.push((field, false));
                    }
                } else {
                    if at_pattern_var_modifier(cur) {
                        bump_tok(cur); // `var`
                    }
                    if at_record_pattern_at(cur, 0) {
                        scan_record_destructure_pattern(cur, bindings);
                    } else if let TokenKind::Ident(binding) = cur_kind(cur).clone() {
                        bump_tok(cur); // local binder: never rename
                        if binding != "_" {
                            bindings.push((binding, false));
                        }
                    }
                }
            } else if field != "_" {
                bindings.push((field, false));
            }
        }
        skip_line_breaks(cur);
        if *cur_kind(cur) == TokenKind::Comma {
            bump_tok(cur);
            skip_line_breaks(cur);
        } else if cur.idx == start {
            bump_tok(cur);
        }
    }
    if *cur_kind(cur) == TokenKind::RParen {
        bump_tok(cur);
    }
}

/// Consumes `let Record(..) =` / `var Record(..) =` up to `=`: renames record type names in
/// the pattern and queues every bound variable to take effect at `depth` after the initialiser.
// @sace-calls scan_record_destructure_pattern
fn scan_destructuring_decl(cur: &mut RenameCursor<'_>, depth: usize) -> Option<PendingLet> {
    bump_tok(cur); // `let` / `var`
    let mut bindings = Vec::new();
    scan_record_destructure_pattern(cur, &mut bindings);
    if bindings.is_empty() {
        None
    } else {
        Some(PendingLet { bindings, from: cur.idx, depth })
    }
}

/// True at `let` or at a contextual `var name =` / `var name:` binding, exactly as
/// `sal_core`'s `at_var_decl`; `var` stays an ordinary identifier elsewhere.
fn at_let_decl(cur: &RenameCursor<'_>) -> bool {
    match cur_kind(cur) {
        TokenKind::Let => true,
        TokenKind::Ident(word) => {
            word == "var"
                && matches!(ahead_kind(cur, 1), TokenKind::Ident(_))
                && matches!(ahead_kind(cur, 2), TokenKind::Eq | TokenKind::Colon)
        }
        _ => false,
    }
}

/// `let [mut] name [: T] =` or `var name [: T] =`: consumes the binder, which takes effect
/// at block `depth` once its initialiser ends.
// @sace-calls scan_let_binder
fn scan_let_decl(cur: &mut RenameCursor<'_>, depth: usize) -> Option<PendingLet> {
    bump_tok(cur); // `let` / `var`
    if *cur_kind(cur) == TokenKind::Mut {
        bump_tok(cur);
    }
    let (name, callable) = scan_let_binder(cur)?;
    Some(PendingLet { bindings: vec![(name, callable)], from: cur.idx, depth })
}

// @sace-calls scan_body_ident
// @sace-calls scan_closure
// @sace-calls drop_locals
// @sace-calls bind_local
// @sace-calls at_closure
// @sace-calls settle_let
// @sace-calls at_let_decl
// @sace-calls scan_let_decl
pub(super) fn scan_body_tokens(cur: &mut RenameCursor<'_>, in_fn_body: bool) {
    fn at_target_hdr(cur: &RenameCursor<'_>) -> bool {
        let Some(h) = cur.tokens.get(cur.idx) else { return false };
        let (Some(lp), Some(id), Some(rp), Some(after)) = (
            cur.tokens.get(cur.idx + 1), cur.tokens.get(cur.idx + 2),
            cur.tokens.get(cur.idx + 3), cur.tokens.get(cur.idx + 4),
        ) else { return false };
        matches!(&h.kind, TokenKind::Ident(w) if w == "target")
            && lp.span.line == h.span.line && id.span.line == h.span.line && rp.span.line == h.span.line
            && lp.kind == TokenKind::LParen && rp.kind == TokenKind::RParen
            && matches!(after.kind, TokenKind::Newline | TokenKind::End | TokenKind::Eof)
            && matches!(&id.kind, TokenKind::Ident(n) if sal_core::TargetId::parse_keyword(n).is_some())
    }
    let (mut seen_do, mut seen_default, mut block_depth) = (false, false, 0usize);
    let (mut prev_was_else, mut prev_expr_end) = (false, false);
    // A `let` / `var` binder takes effect after its whole initialiser (`settle_let`).
    let mut pending_let: Option<PendingLet> = None;

    while *cur_kind(cur) != TokenKind::Eof {
        if *cur_kind(cur) == TokenKind::Newline {
            settle_let(cur, &mut pending_let, block_depth, false);
        }
        let (mut next_else, mut next_expr_end) = (false, false);
        match cur_kind(cur) {
            TokenKind::Do => {
                seen_do = true;
                block_depth += 1;
                bump_tok(cur);
            }
            TokenKind::If => {
                if !prev_was_else { block_depth += 1; }
                bump_tok(cur);
                if *cur_kind(cur) == TokenKind::Let { bump_tok(cur); scan_pattern_tokens(cur, block_depth); }
            }
            TokenKind::While | TokenKind::For | TokenKind::Match => {
                let is_for = *cur_kind(cur) == TokenKind::For;
                block_depth += 1;
                bump_tok(cur);
                if is_for && let TokenKind::Ident(var) = cur_kind(cur).clone() {
                    bind_local(cur, &var, block_depth, false);
                }
            }
            TokenKind::Else => {
                next_else = true;
                drop_locals(cur, block_depth);
                bump_tok(cur);
            }
            TokenKind::End => {
                // The body's own `end` sits at depth 1 after `do` or `default`, at depth 0 without one.
                let closes_body = in_fn_body && block_depth == usize::from(seen_do || seen_default);
                bump_tok(cur);
                block_depth = block_depth.saturating_sub(1);
                drop_locals(cur, block_depth + 1);
                if closes_body {
                    break;
                }
            }
            TokenKind::Let | TokenKind::Ident(_) if at_destructuring_decl(cur) => {
                settle_let(cur, &mut pending_let, block_depth, true);
                pending_let = scan_destructuring_decl(cur, block_depth);
            }
            TokenKind::Let | TokenKind::Ident(_) if at_let_decl(cur) => {
                settle_let(cur, &mut pending_let, block_depth, true);
                pending_let = scan_let_decl(cur, block_depth);
            }
            TokenKind::Case => {
                drop_locals(cur, block_depth); // the previous arm's bindings
                scan_case_pattern(cur, block_depth);
            }
            TokenKind::Function if at_closure(cur) => {
                scan_closure(cur);
                next_expr_end = true;
            }
            TokenKind::As => {
                bump_tok(cur);
                scan_cast_type(cur);
                next_expr_end = true;
            }
            TokenKind::Dot => {
                bump_tok(cur);
                consume_ident(cur, false); // field access or method name: never rename
                next_expr_end = true;
            }
            TokenKind::Ident(word)
                if in_fn_body && !seen_do && !seen_default && block_depth == 0
                    && word == "default" && matches!(ahead_kind(cur, 1), TokenKind::Newline) =>
            {
                settle_let(cur, &mut pending_let, block_depth, true);
                seen_default = true;
                block_depth = 1;
                bump_tok(cur);
            }
            TokenKind::Ident(_) if in_fn_body && seen_default && block_depth == 1 && at_target_hdr(cur) => {
                settle_let(cur, &mut pending_let, block_depth, true);
                drop_locals(cur, 1);
                for _ in 0..4 {
                    bump_tok(cur);
                }
            }
            TokenKind::Ident(w) if w == "unsafe" && *ahead_kind(cur, 1) == TokenKind::Do => { bump_tok(cur); bump_tok(cur); block_depth += 1; }
            TokenKind::Ident(w) if (w == "decreases" || w == "invariant") && !matches!(ahead_kind(cur, 1), TokenKind::LParen | TokenKind::Dot | TokenKind::Eq | TokenKind::Colon) => bump_tok(cur),
            TokenKind::Ident(_) => next_expr_end = scan_body_ident(cur, prev_expr_end),
            TokenKind::Int(_) | TokenKind::Float(_, _) | TokenKind::RParen => {
                bump_tok(cur);
                next_expr_end = true;
            }
            _ => bump_tok(cur),
        }
        prev_was_else = next_else;
        prev_expr_end = next_expr_end;
    }
}

/// Scans one line inside a `record ... end`: either a contextual `invariant <expr>` clause
/// or a field with optional contextual `private`/`ghost` modifiers in either order.
// @sace-calls scan_body_ident
// @sace-calls scan_closure
// @sace-calls at_closure
pub(super) fn scan_record_member(cur: &mut RenameCursor<'_>) {
    if matches!(cur_kind(cur), TokenKind::Ident(w) if w == "invariant") && *ahead_kind(cur, 1) != TokenKind::Colon {
        bump_tok(cur);
        let mut prev_expr_end = false;
        while !matches!(cur_kind(cur), TokenKind::Newline | TokenKind::End | TokenKind::Eof) {
            prev_expr_end = match cur_kind(cur) {
                TokenKind::As => { bump_tok(cur); scan_cast_type(cur); true }
                TokenKind::Dot => { bump_tok(cur); consume_ident(cur, false); true }
                TokenKind::Function if at_closure(cur) => { scan_closure(cur); true }
                TokenKind::Ident(_) => scan_body_ident(cur, prev_expr_end),
                TokenKind::Int(_) | TokenKind::Float(_, _) | TokenKind::RParen => { bump_tok(cur); true }
                _ => { bump_tok(cur); false }
            };
        }
        return;
    }
    while matches!(cur_kind(cur), TokenKind::Ident(w) if w == "private" || w == "ghost")
        && matches!(ahead_kind(cur, 1), TokenKind::Ident(_))
    {
        bump_tok(cur);
    }
    consume_ident(cur, false);
    if *cur_kind(cur) == TokenKind::Colon {
        bump_tok(cur);
        scan_type_expr(cur, 0);
    }
}
