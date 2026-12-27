use super::{RenameCursor, bump_tok, consume_ident, cur_kind, path_end, scan_type_expr};
use sal_core::TokenKind;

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
        while !matches!(cur_kind(cur), TokenKind::Newline | TokenKind::Eof) {
            if matches!(cur_kind(cur), TokenKind::Ident(_)) {
                let end = path_end(cur);
                let after = cur.tokens.get(end).map_or(&TokenKind::Eof, |t| &t.kind);
                if *after == TokenKind::LParen {
                    consume_ident(cur, true);
                    continue;
                }
            }
            bump_tok(cur);
        }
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
