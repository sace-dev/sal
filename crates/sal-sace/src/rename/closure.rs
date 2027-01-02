//! Function types (`Fn(read A, edit B) returns R effects [io]`, `FnOnce(...)`), closure
//! literals (`function(a: A) returns R do ... end`) and local function values in SAL bodies.
//!
//! As in `sal_core`'s checker (`check_call`), a local of function type shadows every
//! top-level declaration of the same callee name: a parameter or closure parameter typed
//! `Fn` / `FnOnce`, or a `let` / `var` annotated `Fn` or initialised with a function value
//! (a closure literal, another local function value, or a call to a function this body
//! declares to return `Fn` / `FnOnce`). Renaming a
//! top-level function therefore never rewrites a call through such a local, while any other
//! local (`x: Int`, `for i`, `case Some(v)`) leaves `x(...)` naming the top-level `x`.
//! Each function, test and closure pushes one scope frame on the cursor; every binding
//! remembers the block depth of the body scan that bound it, so leaving that block (`end`,
//! `else`, the next `case`) drops it. `crate::refs` applies the identical rule to edges.

use super::body::scan_body_tokens;
use super::{
    MAX_TYPE_NESTING, RenameCursor, bump_tok, consume_ident, cur_kind, next_non_newline,
    scan_type_expr, scan_typed_field_list, skip_line_breaks,
};
use sal_core::{Token, TokenKind};

/// True at `Fn(` / `FnOnce(`: a function type, never a reference to a symbol named `Fn`.
pub(super) fn at_fn_type(cur: &RenameCursor<'_>) -> bool {
    matches!(cur_kind(cur), TokenKind::Ident(w) if w == "Fn" || w == "FnOnce")
        && matches!(cur.tokens.get(cur.idx.saturating_add(1)).map(|t| &t.kind), Some(TokenKind::LParen))
}

/// True at an anonymous `function(`: a closure literal, never a named declaration.
pub(super) fn at_closure(cur: &RenameCursor<'_>) -> bool {
    *cur_kind(cur) == TokenKind::Function
        && matches!(cur.tokens.get(cur.idx.saturating_add(1)).map(|t| &t.kind), Some(TokenKind::LParen))
}

/// True when the innermost local named by the unqualified `path` is a function value.
pub(super) fn is_shadowed(cur: &RenameCursor<'_>, path: &str) -> bool {
    !path.contains("::")
        && cur
            .scopes
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev())
            .find(|(name, _, _)| name == path)
            .is_some_and(|(_, _, callable)| *callable)
}

/// Binds `name` at block `depth` of the innermost scope; a no-op outside any function.
pub(super) fn bind_local(cur: &mut RenameCursor<'_>, name: &str, depth: usize, callable: bool) {
    if let Some(frame) = cur.scopes.last_mut() {
        frame.push((name.to_string(), depth, callable));
    }
}

/// Drops the innermost scope's bindings made at block depth `min_depth` or deeper.
pub(super) fn drop_locals(cur: &mut RenameCursor<'_>, min_depth: usize) {
    if let Some(frame) = cur.scopes.last_mut() {
        frame.retain(|(_, depth, _)| *depth < min_depth);
    }
}

/// One `name: Type` parameter (or variant field): the name is a binder, never renamed;
/// inside a function or closure header it is bound for the body, callable when `Fn`-typed.
// @sace-calls bind_local
pub(super) fn scan_param(cur: &mut RenameCursor<'_>) {
    let name = match cur_kind(cur) {
        TokenKind::Ident(name) => Some(name.clone()),
        _ => None,
    };
    consume_ident(cur, false);
    let mut callable = false;
    if *cur_kind(cur) == TokenKind::Colon {
        bump_tok(cur);
        callable = at_fn_type(cur);
        scan_type_expr(cur, 0);
    }
    if *cur_kind(cur) == TokenKind::Eq {
        bump_tok(cur);
        // @sace-calls scan_inline_expr
        super::cabi::scan_inline_expr(cur, true, false);
    }
    if let Some(name) = name {
        bind_local(cur, &name, 0, callable);
    }
}

/// Names of the functions declared in `tokens` to return a function value
/// (`function makeAdder(n: Int) returns Fn(Int) returns Int`): calling one yields one.
pub(super) fn fn_value_decls(tokens: &[Token]) -> Vec<String> {
    let kind = |i: usize| tokens.get(i).map_or(&TokenKind::Eof, |t| &t.kind);
    let mut names = Vec::new();
    for (idx, tok) in tokens.iter().enumerate() {
        let (TokenKind::Function, TokenKind::Ident(name)) = (&tok.kind, kind(idx + 1)) else { continue };
        let mut i = idx + 2;
        if *kind(i) == TokenKind::Lt {
            while !matches!(kind(i), TokenKind::Gt | TokenKind::Eof) {
                i += 1;
            }
            i += 1;
        }
        if *kind(i) != TokenKind::LParen {
            continue;
        }
        let mut parens = 0_usize;
        while !matches!(kind(i), TokenKind::Eof) {
            match kind(i) {
                TokenKind::LParen => parens += 1,
                TokenKind::RParen => parens = parens.saturating_sub(1),
                _ => {}
            }
            i += 1;
            if parens == 0 {
                break;
            }
        }
        while *kind(i) == TokenKind::Newline {
            i += 1;
        }
        let returns_fn = matches!(kind(i + 1), TokenKind::Ident(w) if w == "Fn" || w == "FnOnce");
        if *kind(i) == TokenKind::Returns && returns_fn && *kind(i + 2) == TokenKind::LParen {
            names.push(name.clone());
        }
    }
    names
}

/// True when an untyped binder's initialiser (cursor at its `=`) is a function value: a
/// closure literal, a bare alias of a local function value (`= cb`), or a call to a function
/// this body declares to return `Fn` / `FnOnce` (`= makeAdder(1)`, `= ns::makeAdder(1)`).
// @sace-calls is_shadowed
fn initialiser_is_fn_value(cur: &RenameCursor<'_>) -> bool {
    let kind = |i: usize| cur.tokens.get(i).map_or(&TokenKind::Eof, |t| &t.kind);
    if *kind(cur.idx) != TokenKind::Eq {
        return false;
    }
    let mut i = cur.idx.saturating_add(1);
    while *kind(i) == TokenKind::Newline {
        i += 1;
    }
    if *kind(i) == TokenKind::Function {
        return *kind(i + 1) == TokenKind::LParen;
    }
    let TokenKind::Ident(first) = kind(i) else { return false };
    let (mut path, mut last) = (first.clone(), first);
    while *kind(i + 1) == TokenKind::ColonColon
        && let TokenKind::Ident(segment) = kind(i + 2)
    {
        path = format!("{path}::{segment}");
        last = segment;
        i += 2;
    }
    match kind(i + 1) {
        TokenKind::Newline | TokenKind::Eof | TokenKind::End => is_shadowed(cur, &path),
        TokenKind::LParen => !is_shadowed(cur, &path) && cur.fn_returning.iter().any(|f| f == last),
        TokenKind::Lt => {
            // `let f = id<Int>` (value-position generic function) is a function value;
            // `let f = makeAdder<Int>(1)` is a function value if `makeAdder` returns `Fn`.
            let mut j = i + 2;
            let mut depth = 1_i64;
            while depth > 0 && !matches!(kind(j), TokenKind::Eof | TokenKind::Newline) {
                match kind(j) {
                    TokenKind::Lt => depth += 1,
                    TokenKind::Gt => depth -= 1,
                    TokenKind::Shr => depth -= 2,
                    _ => {}
                }
                j += 1;
            }
            if depth == 0 && matches!(kind(j), TokenKind::Newline | TokenKind::Eof | TokenKind::End) {
                !is_shadowed(cur, &path)
            } else {
                !is_shadowed(cur, &path) && cur.fn_returning.iter().any(|f| f == last)
            }
        }
        _ => false,
    }
}

/// After `let [mut]` / `var`: consumes the binder and any `: Type`, returning the binder and
/// whether it holds a function value (annotated `Fn` or initialised with a function value).
// @sace-calls at_fn_type
// @sace-calls initialiser_is_fn_value
pub(super) fn scan_let_binder(cur: &mut RenameCursor<'_>) -> Option<(String, bool)> {
    let name = match cur_kind(cur) {
        TokenKind::Ident(name) => Some(name.clone()),
        _ => None,
    };
    consume_ident(cur, false); // local binding name: never rename
    let callable = if *cur_kind(cur) == TokenKind::Colon {
        bump_tok(cur);
        let fn_typed = at_fn_type(cur);
        scan_type_expr(cur, 0);
        fn_typed
    } else {
        initialiser_is_fn_value(cur)
    };
    name.map(|name| (name, callable))
}

/// Skips an `effects none` / `effects [a, b]` clause on the current line, if any.
pub(super) fn skip_effects(cur: &mut RenameCursor<'_>) {
    if *cur_kind(cur) != TokenKind::Effects {
        return;
    }
    bump_tok(cur);
    if *cur_kind(cur) == TokenKind::NoneKw {
        bump_tok(cur);
    } else if *cur_kind(cur) == TokenKind::LBracket {
        while !matches!(cur_kind(cur), TokenKind::RBracket | TokenKind::Eof) {
            bump_tok(cur);
        }
        bump_tok(cur);
    }
}

/// Skips an optional `read` / `edit` / `take` passing mode.
fn skip_param_mode(cur: &mut RenameCursor<'_>) {
    if matches!(cur_kind(cur), TokenKind::Read | TokenKind::Edit | TokenKind::Take) {
        bump_tok(cur);
    }
}

/// The rest of a function type after its `Fn` / `FnOnce` keyword: the parenthesised
/// parameter types, `returns` type and optional same-line `effects` clause.
// @sace-calls skip_param_mode
// @sace-calls skip_effects
pub(super) fn scan_fn_type_tail(cur: &mut RenameCursor<'_>, depth: usize) {
    bump_tok(cur); // `(`
    skip_line_breaks(cur);
    while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
        let start = cur.idx;
        skip_param_mode(cur);
        if matches!(cur_kind(cur), TokenKind::Ident(_))
            && matches!(cur.tokens.get(cur.idx.saturating_add(1)).map(|t| &t.kind), Some(TokenKind::Colon))
        {
            bump_tok(cur); // optional Fn param name: binder, never rename
            bump_tok(cur); // `:`
        }
        scan_type_expr(cur, depth + 1);
        skip_line_breaks(cur);
        if *cur_kind(cur) == TokenKind::Comma {
            bump_tok(cur);
            skip_line_breaks(cur);
        }
        if cur.idx == start {
            bump_tok(cur);
        }
    }
    bump_tok(cur); // `)`
    if *cur_kind(cur) == TokenKind::Returns {
        bump_tok(cur);
        scan_type_expr(cur, depth + 1);
    }
    skip_effects(cur);
    while matches!(cur_kind(cur), TokenKind::Requires | TokenKind::Ensures) {
        bump_tok(cur);
        // @sace-calls scan_inline_expr
        super::cabi::scan_inline_expr(cur, true, true);
    }
}

/// A closure literal `function(params) returns R [effects ...] do ... end`: renames its
/// parameter and return types, then scans its body with the parameters in scope.
// @sace-calls skip_effects
pub(super) fn scan_closure(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `function`
    if cur.scopes.len() >= MAX_TYPE_NESTING {
        return; // pathological nesting: the enclosing scan treats the rest as plain tokens
    }
    cur.scopes.push(Vec::new());
    if *cur_kind(cur) == TokenKind::LParen {
        scan_typed_field_list(cur); // binds the parameters in the new frame
    }
    if *next_non_newline(cur) == TokenKind::Returns {
        skip_line_breaks(cur);
        bump_tok(cur);
        scan_type_expr(cur, 0);
    }
    skip_line_breaks(cur);
    skip_effects(cur);
    skip_line_breaks(cur);
    // A malformed closure without `do` leaves the rest to the enclosing scan.
    if *cur_kind(cur) == TokenKind::Do {
        scan_body_tokens(cur, true);
    }
    cur.scopes.pop();
}
