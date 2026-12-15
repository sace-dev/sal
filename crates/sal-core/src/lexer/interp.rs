//! Scanner for explicit `$"..."` interpolated strings.
//!
//! Ordinary `"..."` strings are untouched so JSON and format templates keep their braces literal.
//! Inside `$"..."`, `{{` and `}}` escape literal braces, `\n`/`\t`/`\r`/`\"`/`\\` match normal
//! strings, and `{expr}` captures the raw SAL expression text (with its starting span) for the
//! parser to desugar into `String + String` concatenation.

use super::scan::{LexCursor, is_line_break};
use super::{InterpPart, LexError, Token, TokenKind};
use crate::ast::Span;

fn peek_char(cur: &LexCursor<'_>) -> Option<char> {
    cur.src.get(cur.pos..).and_then(|s| s.chars().next())
}

fn bump_char(cur: &mut LexCursor<'_>, c: char) {
    cur.pos += c.len_utf8();
    cur.col += 1;
}

/// Scans an escape sequence after `\` inside `$"..."`.
fn lex_escape(cur: &mut LexCursor<'_>, start_span: Span, literal: &mut String) -> Result<(), LexError> {
    let Some(esc) = peek_char(cur) else {
        return Err(LexError {
            line: start_span.line,
            col: start_span.col,
            message: "unterminated interpolated string literal".to_string(),
        });
    };
    match esc {
        'n' => literal.push('\n'),
        't' => literal.push('\t'),
        'r' => literal.push('\r'),
        '"' => literal.push('"'),
        '\\' => literal.push('\\'),
        other => {
            return Err(LexError {
                line: cur.line,
                col: cur.col,
                message: format!("unknown escape sequence `\\{other}`"),
            });
        }
    }
    bump_char(cur, esc);
    Ok(())
}

/// Scans a nested `"..."` or `$"..."` string inside `{...}` so braces inside nested strings
/// never close the enclosing interpolation prematurely.
fn skip_nested_string(cur: &mut LexCursor<'_>, open_span: Span, is_interp: bool) -> Result<(), LexError> {
    let mut brace_depth = 0usize;
    while let Some(c) = peek_char(cur) {
        if is_line_break(c) {
            return Err(LexError {
                line: open_span.line,
                col: open_span.col,
                message: "unterminated string literal inside interpolation".to_string(),
            });
        }
        if c == '\\' {
            bump_char(cur, c);
            if let Some(esc) = peek_char(cur) {
                if is_line_break(esc) {
                    return Err(LexError {
                        line: open_span.line,
                        col: open_span.col,
                        message: "unterminated string literal inside interpolation".to_string(),
                    });
                }
                bump_char(cur, esc);
            }
            continue;
        }
        if is_interp && c == '{' {
            bump_char(cur, c);
            if peek_char(cur) == Some('{') {
                bump_char(cur, '{');
            } else {
                brace_depth += 1;
            }
            continue;
        }
        if is_interp && c == '}' {
            bump_char(cur, c);
            if brace_depth == 0 && peek_char(cur) == Some('}') {
                bump_char(cur, '}');
            } else {
                brace_depth = brace_depth.saturating_sub(1);
            }
            continue;
        }
        if c == '"' && brace_depth == 0 {
            bump_char(cur, c);
            return Ok(());
        }
        bump_char(cur, c);
    }
    Err(LexError {
        line: open_span.line,
        col: open_span.col,
        message: "unterminated string literal inside interpolation".to_string(),
    })
}

/// Scans the expression source inside `{ ... }` up to its matching `}`.
fn scan_interp_expr(cur: &mut LexCursor<'_>, open_span: Span) -> Result<(String, Span), LexError> {
    let expr_span = Span::new(cur.line, cur.col);
    let expr_start = cur.pos;
    while let Some(c) = peek_char(cur) {
        if c == '}' {
            let raw = cur.src.get(expr_start..cur.pos).unwrap_or_default().to_string();
            bump_char(cur, c);
            if raw.trim().is_empty() {
                return Err(LexError {
                    line: open_span.line,
                    col: open_span.col,
                    message: "empty interpolation `{}` in interpolated string".to_string(),
                });
            }
            return Ok((raw, expr_span));
        }
        if is_line_break(c) {
            return Err(LexError {
                line: open_span.line,
                col: open_span.col,
                message: "unterminated interpolation `{` in interpolated string".to_string(),
            });
        }
        if c == '$' && cur.bytes.get(cur.pos + 1) == Some(&b'"') {
            let nested_span = Span::new(cur.line, cur.col);
            bump_char(cur, '$');
            bump_char(cur, '"');
            skip_nested_string(cur, nested_span, true)?;
            continue;
        }
        if c == '"' {
            let nested_span = Span::new(cur.line, cur.col);
            bump_char(cur, '"');
            skip_nested_string(cur, nested_span, false)?;
            continue;
        }
        if c == '{' {
            return Err(LexError {
                line: cur.line,
                col: cur.col,
                message: "unexpected `{` inside string interpolation expression".to_string(),
            });
        }
        bump_char(cur, c);
    }
    Err(LexError {
        line: open_span.line,
        col: open_span.col,
        message: "unterminated interpolation `{` in interpolated string".to_string(),
    })
}

/// Lexes an explicit `$"..."` interpolated string starting at `$`.
pub(super) fn lex_interp_string(cur: &mut LexCursor<'_>, start_span: Span) -> Result<Token, LexError> {
    bump_char(cur, '$');
    bump_char(cur, '"');
    let mut parts = Vec::new();
    let mut literal = String::new();
    let mut closed = false;

    while let Some(c) = peek_char(cur) {
        if c == '"' {
            bump_char(cur, c);
            closed = true;
            break;
        }
        if c == '\\' {
            bump_char(cur, c);
            lex_escape(cur, start_span, &mut literal)?;
            continue;
        }
        if c == '{' {
            let open_span = Span::new(cur.line, cur.col);
            bump_char(cur, c);
            if peek_char(cur) == Some('{') {
                bump_char(cur, '{');
                literal.push('{');
                continue;
            }
            if !literal.is_empty() {
                parts.push(InterpPart::Literal(std::mem::take(&mut literal)));
            }
            let (expr_src, expr_span) = scan_interp_expr(cur, open_span)?;
            parts.push(InterpPart::Expr(expr_src, expr_span));
            continue;
        }
        if c == '}' {
            let brace_span = Span::new(cur.line, cur.col);
            bump_char(cur, c);
            if peek_char(cur) == Some('}') {
                bump_char(cur, '}');
                literal.push('}');
                continue;
            }
            return Err(LexError {
                line: brace_span.line,
                col: brace_span.col,
                message: "unmatched `}` in interpolated string (use `}}` for a literal brace)".to_string(),
            });
        }
        if is_line_break(c) {
            return Err(LexError {
                line: start_span.line,
                col: start_span.col,
                message: "unterminated interpolated string literal".to_string(),
            });
        }
        literal.push(c);
        bump_char(cur, c);
    }

    if !closed {
        return Err(LexError {
            line: start_span.line,
            col: start_span.col,
            message: "unterminated interpolated string literal".to_string(),
        });
    }
    if !literal.is_empty() {
        parts.push(InterpPart::Literal(literal));
    }
    Ok(Token { kind: TokenKind::InterpStr(parts), span: start_span })
}
