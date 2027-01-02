use super::body::scan_body_ident;
use super::closure::{at_closure, scan_closure};
use super::{RenameCursor, bump_tok, consume_ident, cur_kind, scan_cast_type, scan_type_expr};
use sal_core::TokenKind;

/// Scans an expression inside a header (`const` / `global` initializer, default parameter
/// value, or `Fn`-type contract clause), renaming types, calls, and unit wraps.
// @sace-calls scan_body_ident
// @sace-calls at_closure
// @sace-calls scan_closure
pub(super) fn scan_inline_expr(cur: &mut RenameCursor<'_>, stop_at_param_sep: bool, stop_at_contract: bool) {
    let mut depth = 0_usize;
    let mut prev_expr_end = false;
    while *cur_kind(cur) != TokenKind::Eof {
        if depth == 0 {
            let at_end = match cur_kind(cur) {
                TokenKind::Newline | TokenKind::End => true,
                TokenKind::Comma | TokenKind::RParen if stop_at_param_sep => true,
                TokenKind::Requires | TokenKind::Ensures if stop_at_contract => true,
                _ => false,
            };
            if at_end {
                break;
            }
        }
        prev_expr_end = match cur_kind(cur) {
            TokenKind::LParen | TokenKind::LBracket => {
                depth += 1;
                bump_tok(cur);
                false
            }
            TokenKind::RParen | TokenKind::RBracket => {
                depth = depth.saturating_sub(1);
                bump_tok(cur);
                true
            }
            TokenKind::As => {
                bump_tok(cur);
                scan_cast_type(cur);
                true
            }
            TokenKind::Dot => {
                bump_tok(cur);
                consume_ident(cur, false);
                true
            }
            TokenKind::Function if at_closure(cur) => {
                scan_closure(cur);
                true
            }
            TokenKind::Ident(_) => scan_body_ident(cur, prev_expr_end),
            TokenKind::Int(_) | TokenKind::Float(_, _) => {
                bump_tok(cur);
                true
            }
            _ => {
                bump_tok(cur);
                false
            }
        };
    }
}

// @sace-calls scan_inline_expr
pub(super) fn scan_const_decl(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `const`
    consume_ident(cur, cur.is_definition);
    if *cur_kind(cur) == TokenKind::Colon {
        bump_tok(cur);
        scan_type_expr(cur, 0);
    }
    if *cur_kind(cur) == TokenKind::Eq {
        bump_tok(cur);
        scan_inline_expr(cur, false, false);
    }
}

// @sace-calls scan_inline_expr
pub(super) fn scan_global_var_decl(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `global` or `thread_local`
    bump_tok(cur); // `var`
    consume_ident(cur, cur.is_definition);
    if *cur_kind(cur) == TokenKind::Colon {
        bump_tok(cur);
        scan_type_expr(cur, 0);
    }
    if *cur_kind(cur) == TokenKind::Eq {
        bump_tok(cur);
        scan_inline_expr(cur, false, false);
    }
}

pub(super) fn scan_align_modifier(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `align`
    bump_tok(cur); // `(`
    while !matches!(cur_kind(cur), TokenKind::RParen | TokenKind::Eof) {
        bump_tok(cur);
    }
    if *cur_kind(cur) == TokenKind::RParen {
        bump_tok(cur);
    }
}

/// Skips `gpu compute(workgroup = (X, Y, Z))`, `gpu vertex`, or `gpu fragment` before `function`.
pub(super) fn scan_gpu_modifier(cur: &mut RenameCursor<'_>) {
    bump_tok(cur); // `gpu`
    bump_tok(cur); // `compute` | `vertex` | `fragment`
    if *cur_kind(cur) == TokenKind::LParen {
        let mut depth = 0_usize;
        while *cur_kind(cur) != TokenKind::Eof {
            match cur_kind(cur) {
                TokenKind::LParen => {
                    depth += 1;
                    bump_tok(cur);
                }
                TokenKind::RParen => {
                    bump_tok(cur);
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                _ => bump_tok(cur),
            }
        }
    }
}
