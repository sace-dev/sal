//! Scope- and syntax-aware identifier renaming for SAL symbol bodies.

mod body;
mod cabi;
mod closure;

use body::scan_body_tokens;
use closure::{at_fn_type, fn_value_decls, is_shadowed, scan_fn_type_tail, scan_param, skip_effects};
use sal_core::{Span, Token, TokenKind, tokenize};

const MAX_TYPE_NESTING: usize = 128;

/// One matched reference: where it starts, its source text and its replacement.
struct Hit {
    span: Span,
    text: String,
    replacement: String,
}

struct RenameCursor<'a> {
    tokens: &'a [Token],
    idx: usize,
    old_name: &'a str,
    new_name: &'a str,
    is_definition: bool,
    /// Namespace of the scanned symbol (`namespace a.b` header), for unqualified references.
    namespace: Vec<String>,
    /// `>` closers still owed to enclosing type-argument lists after a `>>` token.
    pending_gt: usize,
    /// One frame per enclosing function, test or closure: each local's name, block depth
    /// and whether it holds a function value (and so shadows same-named callees).
    scopes: Vec<Vec<(String, usize, bool)>>,
    /// Functions declared in this body to return `Fn` / `FnOnce`: a call yields a function value.
    fn_returning: Vec<String>,
    hits: Vec<Hit>,
}

/// Replacement for a (possibly qualified) reference `path`, if it names `old_name`.
/// Inside `old_name`'s own namespace the unqualified short name also refers to it.
fn rename_target(cur: &RenameCursor<'_>, path: &str) -> Option<String> {
    if path == cur.old_name {
        return Some(cur.new_name.to_string());
    }
    let (ns, short) = cur.old_name.rsplit_once("::")?;
    if path != short || cur.namespace.join("::") != ns {
        return None;
    }
    Some(match cur.new_name.rsplit_once("::") {
        Some((new_ns, new_short)) if new_ns == ns => new_short.to_string(),
        _ => cur.new_name.to_string(),
    })
}

/// Index just past the `a::b::c` path starting at the cursor.
fn path_end(cur: &RenameCursor<'_>) -> usize {
    let mut i = cur.idx.saturating_add(1);
    while matches!(cur.tokens.get(i).map(|t| &t.kind), Some(TokenKind::ColonColon))
        && matches!(cur.tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(_)))
    {
        i += 2;
    }
    i
}

fn cur_kind<'a>(cur: &'a RenameCursor<'a>) -> &'a TokenKind {
    cur.tokens.get(cur.idx).map_or(&TokenKind::Eof, |t| &t.kind)
}

fn ahead_kind<'a>(cur: &'a RenameCursor<'a>, delta: usize) -> &'a TokenKind {
    cur.tokens
        .get(cur.idx.saturating_add(delta))
        .map_or(&TokenKind::Eof, |t| &t.kind)
}

fn next_non_newline<'a>(cur: &'a RenameCursor<'a>) -> &'a TokenKind {
    let mut i = cur.idx;
    while let Some(tok) = cur.tokens.get(i) {
        if tok.kind != TokenKind::Newline {
            return &tok.kind;
        }
        i += 1;
    }
    &TokenKind::Eof
}

fn bump_tok(cur: &mut RenameCursor<'_>) {
    if cur.idx < cur.tokens.len() {
        cur.idx += 1;
    }
}

fn skip_line_breaks(cur: &mut RenameCursor<'_>) {
    while *cur_kind(cur) == TokenKind::Newline {
        bump_tok(cur);
    }
}

/// Consumes a value-position identifier or `a::b::name` path, recording a rename hit unless
/// a local function value shadows it.
// @sace-calls consume_path
fn consume_ident(cur: &mut RenameCursor<'_>, rename: bool) {
    consume_path(cur, rename, true);
}

/// Consumes an identifier or qualified path, recording a rename hit; in a type position
/// (`value_position` false) local values never shadow the name.
// @sace-calls path_end
// @sace-calls rename_target
// @sace-calls is_shadowed
fn consume_path(cur: &mut RenameCursor<'_>, rename: bool, value_position: bool) {
    let span = cur.tokens.get(cur.idx).map_or(Span::default(), |t| t.span);
    if !matches!(cur_kind(cur), TokenKind::Ident(_)) {
        return;
    }
    // @sace-calls path_end
    let end = path_end(cur);
    let mut path = String::new();
    while cur.idx < end {
        match cur_kind(cur) {
            TokenKind::Ident(segment) => path.push_str(segment),
            _ => path.push_str("::"),
        }
        bump_tok(cur);
    }
    // @sace-calls rename_target
    // @sace-calls is_shadowed
    let shadowed = value_position && is_shadowed(cur, &path);
    let builtin_type = sal_core::builtins::types::is_builtin_type_name(&path);
    if rename && !shadowed && !builtin_type && let Some(replacement) = rename_target(cur, &path) {
        cur.hits.push(Hit { span, text: path, replacement });
    }
}

/// True at a bare lowercase identifier (not `ns::path`): an opaque type parameter.
fn at_type_param(cur: &RenameCursor<'_>) -> bool {
    matches!(cur_kind(cur), TokenKind::Ident(w) if sal_core::ast::is_lowercase_ident(w))
        && *ahead_kind(cur, 1) != TokenKind::ColonColon
}

/// Skips a declaration's `<a, b>` type-parameter list: binders, never references.
fn skip_type_params(cur: &mut RenameCursor<'_>) {
    if *cur_kind(cur) != TokenKind::Lt {
        return;
    }
    while !matches!(cur_kind(cur), TokenKind::Gt | TokenKind::Eof) {
        bump_tok(cur);
    }
    bump_tok(cur);
}

/// True where a type-argument list closes: an owed `>` from a `>>`, a `>` or a `>>`.
fn at_type_close(cur: &RenameCursor<'_>) -> bool {
    cur.pending_gt > 0 || matches!(cur_kind(cur), TokenKind::Gt | TokenKind::Shr)
}

/// Closes one type-argument list; `>>` closes this one and owes the enclosing one a `>`.
fn take_type_close(cur: &mut RenameCursor<'_>) {
    if cur.pending_gt > 0 {
        cur.pending_gt -= 1;
    } else if *cur_kind(cur) == TokenKind::Shr {
        bump_tok(cur);
        cur.pending_gt += 1;
    } else if *cur_kind(cur) == TokenKind::Gt {
        bump_tok(cur);
    }
}

/// Scans a type in `as Type` cast position: a primary type or parenthesized `(DimExpr)`,
/// without consuming trailing `*`, `/`, or `^` belonging to the enclosing expression.
fn scan_cast_type(cur: &mut RenameCursor<'_>) {
    scan_type_atom(cur, 0);
    cur.pending_gt = 0;
}

// @sace-calls at_type_param
// @sace-calls at_type_close
// @sace-calls take_type_close
// @sace-calls at_fn_type
// @sace-calls scan_fn_type_tail
fn scan_type_atom(cur: &mut RenameCursor<'_>, depth: usize) {
    if depth >= MAX_TYPE_NESTING {
        return;
    }
    if *cur_kind(cur) == TokenKind::LParen {
        bump_tok(cur);
        scan_type_expr_inner(cur, depth + 1, true);
        if *cur_kind(cur) == TokenKind::RParen {
            bump_tok(cur);
        }
        return;
    }
    if matches!(cur_kind(cur), TokenKind::Int(_)) {
        bump_tok(cur);
        return;
    }
    if *cur_kind(cur) == TokenKind::Minus && matches!(ahead_kind(cur, 1), TokenKind::Int(_)) {
        bump_tok(cur);
        bump_tok(cur);
        return;
    }
    // Type parameters shadow any same-named top-level item; `Fn(` is syntax, never a symbol.
    let fn_type = at_fn_type(cur);
    let rename = !at_type_param(cur) && !fn_type;
    // @sace-calls consume_path
    consume_path(cur, rename, false);
    if fn_type {
        scan_fn_type_tail(cur, depth);
    } else if *cur_kind(cur) == TokenKind::Lt {
        bump_tok(cur);
        while !at_type_close(cur) && *cur_kind(cur) != TokenKind::Eof {
            let start = cur.idx;
            scan_type_expr_inner(cur, depth + 1, true);
            if at_type_close(cur) {
                break;
            }
            if *cur_kind(cur) == TokenKind::Comma || cur.idx == start {
                bump_tok(cur);
            } else {
                break;
            }
        }
        take_type_close(cur);
    }
}

fn scan_type_expr_inner(cur: &mut RenameCursor<'_>, depth: usize, allow_int_ops: bool) {
    if depth >= MAX_TYPE_NESTING {
        return;
    }
    scan_type_atom(cur, depth);
    loop {
        match cur_kind(cur) {
            TokenKind::Caret => {
                bump_tok(cur);
                scan_type_atom(cur, depth + 1);
            }
            TokenKind::Star | TokenKind::Slash => {
                bump_tok(cur);
                scan_type_atom(cur, depth + 1);
            }
            TokenKind::Plus | TokenKind::Minus | TokenKind::Percent if allow_int_ops => {
                bump_tok(cur);
                scan_type_atom(cur, depth + 1);
            }
            _ => break,
        }
    }
}

fn scan_type_expr(cur: &mut RenameCursor<'_>, depth: usize) {
    scan_type_expr_inner(cur, depth, depth > 0);
    if depth == 0 {
        // A `>>` ending a whole type (or call type-argument list) owes nothing further.
        cur.pending_gt = 0;
    }
}

fn scan_typed_field_list(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `(`
    skip_line_breaks(cur);
    while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
        let start = cur.idx;
        if matches!(
            cur_kind(cur),
            TokenKind::Read | TokenKind::Edit | TokenKind::Take
        ) {
            bump_tok(cur);
        }
        // @sace-calls scan_param
        scan_param(cur);
        skip_line_breaks(cur);
        if *cur_kind(cur) == TokenKind::Comma {
            bump_tok(cur);
            skip_line_breaks(cur);
        }
        if cur.idx == start {
            bump_tok(cur);
        }
    }
    if *cur_kind(cur) == TokenKind::RParen {
        bump_tok(cur);
    }
}

fn scan_fn_header(cur: &mut RenameCursor<'_>, top_level: bool) {
    bump_tok(cur); // `function`
    consume_ident(cur, top_level && cur.is_definition);
    // @sace-calls skip_type_params
    skip_type_params(cur);
    if *cur_kind(cur) == TokenKind::LParen {
        scan_typed_field_list(cur);
    }
    if *next_non_newline(cur) == TokenKind::Returns {
        skip_line_breaks(cur);
        bump_tok(cur);
        scan_type_expr(cur, 0);
    }
    skip_line_breaks(cur);
    // @sace-calls skip_effects
    skip_effects(cur);
}

fn scan_type_decl_block(cur: &mut RenameCursor<'_>, kind: &TokenKind) {
    bump_tok(cur); // `record` / `choice`
    consume_ident(cur, cur.is_definition);
    // @sace-calls skip_type_params
    skip_type_params(cur);
    skip_line_breaks(cur);
    while !matches!(cur_kind(cur), TokenKind::End | TokenKind::Eof) {
        let start = cur.idx;
        match kind {
            TokenKind::Record => body::scan_record_member(cur),
            TokenKind::Choice => {
                consume_ident(cur, false);
                if *cur_kind(cur) == TokenKind::LParen { scan_typed_field_list(cur); }
            }
            _ => {}
        }
        if cur.idx == start {
            bump_tok(cur);
        }
        skip_line_breaks(cur);
    }
    if *cur_kind(cur) == TokenKind::End {
        bump_tok(cur);
    }
}

/// True at a declaration keyword (after a `private` / `public` prefix).
fn at_decl_keyword(cur: &RenameCursor<'_>) -> bool {
    let kind = ahead_kind(cur, 1);
    matches!(
        kind,
        TokenKind::Unit
            | TokenKind::Must
            | TokenKind::Record
            | TokenKind::Choice
            | TokenKind::Extern
            | TokenKind::Function
    ) || matches!(
        kind,
        TokenKind::Ident(w) if matches!(w.as_str(), "type" | "unsafe" | "ghost" | "c_layout" | "gpu_layout" | "align" | "const" | "global" | "thread_local" | "export" | "gpu" | "flags")
    ) || matches!(
        kind,
        TokenKind::Ident(w) if w == "affine" && *ahead_kind(cur, 2) == TokenKind::Unit
    )
}

/// `namespace a::b` or `namespace a.b` header line: remembers the namespace, inside those around it, for
/// unqualified references.
fn scan_namespace_header(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `namespace`
    while let TokenKind::Ident(segment) = cur_kind(cur) {
        cur.namespace.push(segment.clone());
        bump_tok(cur);
        if !matches!(cur_kind(cur), TokenKind::Dot | TokenKind::ColonColon) {
            break;
        }
        bump_tok(cur);
    }
}

// @sace-calls at_decl_keyword
// @sace-calls scan_namespace_header
// @sace-calls scan_global_var_decl
// @sace-calls scan_align_modifier
fn scan_sal_items(cur: &mut RenameCursor<'_>) {
    skip_line_breaks(cur);
    // How long the namespace was around each block that is open.
    let mut around = Vec::new();
    while *cur_kind(cur) != TokenKind::Eof {
        let start = cur.idx;
        match cur_kind(cur).clone() {
            TokenKind::Ident(word) if word == "namespace" && matches!(ahead_kind(cur, 1), TokenKind::Ident(_)) => {
                // @sace-calls scan_namespace_header
                around.push(cur.namespace.len());
                scan_namespace_header(cur);
            }
            TokenKind::End if !around.is_empty() => {
                cur.namespace.truncate(around.pop().unwrap_or_default());
                bump_tok(cur);
            }
            TokenKind::Ident(word) if word == "use" && matches!(ahead_kind(cur, 1), TokenKind::Ident(_)) => {
                while !matches!(cur_kind(cur), TokenKind::Newline | TokenKind::Eof) { bump_tok(cur); }
            }
            // @sace-calls at_decl_keyword
            TokenKind::Ident(word)
                if (word == "private" || word == "public") && at_decl_keyword(cur) =>
            {
                bump_tok(cur); // visibility prefix; the declaration follows
            }
            TokenKind::Ident(word) if word == "test" && matches!(ahead_kind(cur, 1), TokenKind::Str(_)) => {
                bump_tok(cur); // `test`
                bump_tok(cur); // test name: never a symbol reference
                cur.scopes.push(Vec::new());
                // @sace-calls scan_body_tokens
                scan_body_tokens(cur, false);
                cur.scopes.pop();
            }
            TokenKind::Ident(word) if word == "affine" && *ahead_kind(cur, 1) == TokenKind::Unit => {
                bump_tok(cur); // contextual `affine` modifier before `unit`
            }
            TokenKind::Unit => {
                bump_tok(cur);
                consume_ident(cur, cur.is_definition);
                skip_type_params(cur);
                if matches!(cur_kind(cur), TokenKind::Colon | TokenKind::Eq) {
                    bump_tok(cur);
                    scan_type_expr(cur, 0);
                }
                if matches!(cur_kind(cur), TokenKind::Ident(w) if w == "delta") {
                    bump_tok(cur);
                    scan_type_expr(cur, 0);
                }
            }
            TokenKind::Ident(word) if word == "type" && matches!(ahead_kind(cur, 1), TokenKind::Ident(_)) => {
                bump_tok(cur);
                consume_ident(cur, cur.is_definition);
                skip_type_params(cur);
                if *cur_kind(cur) == TokenKind::Eq {
                    bump_tok(cur);
                    scan_type_expr(cur, 0);
                }
            }
            // @sace-calls scan_const_decl
            TokenKind::Ident(word) if word == "const" && matches!(ahead_kind(cur, 1), TokenKind::Ident(_)) => cabi::scan_const_decl(cur),
            TokenKind::Ident(word) if (word == "global" || word == "thread_local") && matches!(ahead_kind(cur, 1), TokenKind::Ident(v) if v == "var") => cabi::scan_global_var_decl(cur),
            TokenKind::Ident(word) if word == "export" && matches!(ahead_kind(cur, 1), TokenKind::Str(_)) => { bump_tok(cur); bump_tok(cur); }
            TokenKind::Must => bump_tok(cur),
            kind @ (TokenKind::Record | TokenKind::Choice) => scan_type_decl_block(cur, &kind),
            TokenKind::Ident(w) if (w == "unsafe" && matches!(ahead_kind(cur, 1), TokenKind::Function | TokenKind::Extern))
                || (w == "ghost" && matches!(ahead_kind(cur, 1), TokenKind::Function | TokenKind::Choice))
                || (matches!(w.as_str(), "c_layout" | "gpu_layout")
                    && (matches!(ahead_kind(cur, 1), TokenKind::Record | TokenKind::Must)
                        || matches!(ahead_kind(cur, 1), TokenKind::Ident(n) if matches!(n.as_str(), "c_layout" | "gpu_layout" | "align")))) => bump_tok(cur),
            TokenKind::Ident(w) if w == "align" && *ahead_kind(cur, 1) == TokenKind::LParen => {
                cabi::scan_align_modifier(cur);
            }
            TokenKind::Ident(w) if w == "gpu" && matches!(ahead_kind(cur, 1), TokenKind::Ident(s) if matches!(s.as_str(), "compute" | "vertex" | "fragment")) => {
                // @sace-calls scan_gpu_modifier
                cabi::scan_gpu_modifier(cur);
            }
            TokenKind::Extern => {
                bump_tok(cur);
                if matches!(cur_kind(cur), TokenKind::Str(_)) { bump_tok(cur); }
                if matches!(cur_kind(cur), TokenKind::Ident(w) if w == "unsafe") { bump_tok(cur); }
                if matches!(cur_kind(cur), TokenKind::Str(_)) { bump_tok(cur); }
                if *cur_kind(cur) == TokenKind::Function { scan_fn_header(cur, true); }
            }
            // @sace-calls scan_body_tokens
            TokenKind::Function => {
                cur.scopes.push(Vec::new()); // the parameters, then the body's locals
                scan_fn_header(cur, true);
                scan_body_tokens(cur, true);
                cur.scopes.pop();
            }
            _ => scan_body_tokens(cur, false),
        }
        if cur.idx == start {
            bump_tok(cur);
        }
        skip_line_breaks(cur);
    }
}

/// Scope- and syntax-aware identifier rename powered by `sal_core::tokenize`.
///
/// Renames only top-level symbol references (types, unit wraps, call/constructor callees)
/// and, when `is_definition` is true, top-level declaration headers matching `old_name`.
// @sace-calls fn_value_decls
pub fn rename_sal_body(
    body: &str,
    old_name: &str,
    new_name: &str,
    is_definition: bool,
) -> Result<(String, usize), String> {
    if old_name.is_empty() || old_name == new_name {
        return Ok((body.to_string(), 0));
    }
    let tokens = tokenize(body).map_err(|e| e.to_string())?;
    let mut cur = RenameCursor {
        tokens: &tokens,
        idx: 0,
        old_name,
        new_name,
        is_definition,
        namespace: Vec::new(),
        pending_gt: 0,
        scopes: Vec::new(),
        fn_returning: fn_value_decls(&tokens),
        hits: Vec::new(),
    };
    scan_sal_items(&mut cur);
    if cur.hits.is_empty() {
        return Ok((body.to_string(), 0));
    }
    let mut line_starts = vec![0usize];
    for (idx, b) in body.bytes().enumerate() {
        if b == b'\n' {
            line_starts.push(idx + 1);
        }
    }
    let mut out = String::with_capacity(body.len());
    let mut cursor = 0usize;
    let mut count = 0usize;
    for hit in &cur.hits {
        let span = hit.span;
        let range = line_starts
            .get(span.line.saturating_sub(1) as usize)
            .and_then(|&ls| {
                let rel = body.get(ls..)?.char_indices().nth(span.col.saturating_sub(1) as usize)?.0;
                let start = ls.checked_add(rel)?;
                let end = start.checked_add(hit.text.len())?;
                Some((start, end))
            });
        let Some((start, end)) = range else { continue };
        if start < cursor || body.get(start..end) != Some(hit.text.as_str()) {
            continue;
        }
        out.push_str(&body[cursor..start]);
        out.push_str(&hit.replacement);
        cursor = end;
        count += 1;
    }
    out.push_str(&body[cursor..]);
    Ok((out, count))
}
