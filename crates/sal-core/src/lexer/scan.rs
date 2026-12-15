use super::{Comment, LexError, Token, TokenKind};
use crate::ast::Span;
use std::num::IntErrorKind;

/// A line break: `\n`, `\r`, or any other ASCII / Unicode separator an editor or terminal may
/// render as one (VT, FF, FS, GS, RS, NEL, LS, PS). Each ends a `--` comment, a line and (as an
/// unterminated literal) a string, so no comment can hide code a reader sees on its own line.
pub(super) fn is_line_break(c: char) -> bool {
    matches!(c, '\n' | '\r' | '\u{0b}' | '\u{0c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}')
}

pub struct LexCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: u32,
    col: u32,
}

// @sace-calls is_line_break
fn lex_string(cur: &mut LexCursor<'_>, start_span: Span) -> Result<Token, LexError> {
    cur.pos += 1;
    cur.col += 1;
    let mut val = String::new();
    let mut closed = false;
    while let Some(c) = cur.src.get(cur.pos..).and_then(|s| s.chars().next()) {
        if c == '"' {
            cur.pos += 1;
            cur.col += 1;
            closed = true;
            break;
        }
        if c == '\\' {
            cur.pos += 1;
            cur.col += 1;
            let Some(esc) = cur.src.get(cur.pos..).and_then(|s| s.chars().next()) else {
                break;
            };
            match esc {
                'n' => val.push('\n'),
                't' => val.push('\t'),
                'r' => val.push('\r'),
                '"' => val.push('"'),
                '\\' => val.push('\\'),
                other => {
                    return Err(LexError { line: cur.line, col: cur.col, message: format!("unknown escape sequence `\\{other}`") });
                }
            }
            cur.pos += esc.len_utf8();
            cur.col += 1;
            continue;
        }
        if is_line_break(c) {
            return Err(LexError { line: start_span.line, col: start_span.col, message: "unterminated string literal".to_string() });
        }
        val.push(c);
        cur.pos += c.len_utf8();
        cur.col += 1;
    }
    if !closed {
        return Err(LexError { line: start_span.line, col: start_span.col, message: "unterminated string literal".to_string() });
    }
    Ok(Token { kind: TokenKind::Str(val), span: start_span })
}

pub fn lex_radix_int(
    cur: &mut LexCursor<'_>,
    start_span: Span,
    radix: u32,
    label: &str,
) -> Result<Token, LexError> {
    let literal_start = cur.pos;
    cur.pos += 2;
    cur.col += 2;
    let digits_start = cur.pos;
    let len = cur.bytes.len();
    while cur.pos < len
        && (cur.bytes[cur.pos].is_ascii_alphanumeric() || cur.bytes[cur.pos] == b'_')
    {
        cur.pos += 1;
        cur.col += 1;
    }
    let full = &cur.src[literal_start..cur.pos];
    let digits: String = cur.src[digits_start..cur.pos]
        .chars()
        .filter(|c| *c != '_')
        .collect();
    if digits.is_empty() {
        return Err(LexError {
            line: start_span.line,
            col: start_span.col,
            message: format!("invalid {label} integer literal `{full}`: expected digits"),
        });
    }
    let valid_digits = if radix == 16 {
        digits.bytes().all(|b| b.is_ascii_hexdigit())
    } else {
        digits.bytes().all(|b| b == b'0' || b == b'1')
    };
    if !valid_digits {
        return Err(LexError {
            line: start_span.line,
            col: start_span.col,
            message: format!("invalid {label} integer literal `{full}`"),
        });
    }
    let v = u128::from_str_radix(&digits, radix).map_err(|err| LexError {
        line: start_span.line,
        col: start_span.col,
        message: if *err.kind() == IntErrorKind::PosOverflow {
            format!("{label} integer literal `{full}` overflows 128-bit integer literal range")
        } else {
            format!("invalid {label} integer literal `{full}`")
        },
    })?;
    Ok(Token {
        kind: TokenKind::Int(v),
        span: start_span,
    })
}

fn lex_number(cur: &mut LexCursor<'_>, start_span: Span) -> Result<Token, LexError> {
    let len = cur.bytes.len();
    if cur.bytes[cur.pos] == b'0' && cur.pos + 1 < len {
        match cur.bytes[cur.pos + 1] {
            b'x' | b'X' => return lex_radix_int(cur, start_span, 16, "hex"),
            b'b' | b'B' => return lex_radix_int(cur, start_span, 2, "binary"),
            _ => {}
        }
    }
    let start = cur.pos;
    let mut is_float = false;
    while cur.pos < len && (cur.bytes[cur.pos].is_ascii_digit() || cur.bytes[cur.pos] == b'_') {
        cur.pos += 1;
        cur.col += 1;
    }
    if cur.pos + 1 < len && cur.bytes[cur.pos] == b'.' && cur.bytes[cur.pos + 1].is_ascii_digit() {
        is_float = true;
        cur.pos += 1;
        cur.col += 1;
        while cur.pos < len && (cur.bytes[cur.pos].is_ascii_digit() || cur.bytes[cur.pos] == b'_') {
            cur.pos += 1;
            cur.col += 1;
        }
    }
    if cur.pos < len && matches!(cur.bytes[cur.pos], b'e' | b'E') {
        let exp_prefix = match cur.bytes.get(cur.pos + 1) {
            Some(b) if b.is_ascii_digit() => Some(1usize),
            Some(b'+' | b'-') if cur.bytes.get(cur.pos + 2).is_some_and(u8::is_ascii_digit) => {
                Some(2usize)
            }
            _ => None,
        };
        if let Some(plen) = exp_prefix {
            is_float = true;
            cur.pos += plen;
            cur.col += u32::try_from(plen).unwrap_or(2);
            while cur.pos < len
                && (cur.bytes[cur.pos].is_ascii_digit() || cur.bytes[cur.pos] == b'_')
            {
                cur.pos += 1;
                cur.col += 1;
            }
        }
    }
    let raw: String = cur.src[start..cur.pos]
        .chars()
        .filter(|c| *c != '_')
        .collect();
    if is_float {
        let v: f64 = raw.parse().map_err(|_| LexError {
            line: start_span.line,
            col: start_span.col,
            message: format!("invalid float literal `{raw}`"),
        })?;
        if !v.is_finite() {
            return Err(LexError {
                line: start_span.line,
                col: start_span.col,
                message: format!("float literal `{raw}` overflows finite `Float` range"),
            });
        }
        Ok(Token {
            kind: TokenKind::Float(v, raw),
            span: start_span,
        })
    } else {
        let v: u128 = raw.parse().map_err(|err: std::num::ParseIntError| LexError {
            line: start_span.line,
            col: start_span.col,
            message: if *err.kind() == IntErrorKind::PosOverflow {
                format!("integer literal `{raw}` overflows 128-bit integer literal range")
            } else {
                format!("invalid integer literal `{raw}`")
            },
        })?;
        Ok(Token {
            kind: TokenKind::Int(v),
            span: start_span,
        })
    }
}

fn lex_word(cur: &mut LexCursor<'_>, start_span: Span) -> Token {
    let start = cur.pos;
    let len = cur.bytes.len();
    while cur.pos < len
        && (cur.bytes[cur.pos].is_ascii_alphanumeric() || cur.bytes[cur.pos] == b'_')
    {
        cur.pos += 1;
        cur.col += 1;
    }
    let word = &cur.src[start..cur.pos];
    let kind = match word {
        "unit" => TokenKind::Unit,
        "record" => TokenKind::Record,
        "must" => TokenKind::Must,
        "choice" => TokenKind::Choice,
        "interface" => TokenKind::Interface,
        "function" => TokenKind::Function,
        "returns" => TokenKind::Returns,
        "extern" => TokenKind::Extern,
        "effects" => TokenKind::Effects,
        "none" => TokenKind::NoneKw,
        "requires" => TokenKind::Requires,
        "ensures" => TokenKind::Ensures,
        "do" => TokenKind::Do,
        "end" => TokenKind::End,
        "let" => TokenKind::Let,
        "mut" => TokenKind::Mut,
        "if" => TokenKind::If,
        "else" => TokenKind::Else,
        "match" => TokenKind::Match,
        "case" => TokenKind::Case,
        "while" => TokenKind::While,
        "return" => TokenKind::Return,
        "read" => TokenKind::Read,
        "edit" => TokenKind::Edit,
        "take" => TokenKind::Take,
        "true" => TokenKind::True,
        "false" => TokenKind::False,
        "and" => TokenKind::And,
        "or" => TokenKind::Or,
        "not" => TokenKind::Not,
        "as" => TokenKind::As,
        "old" => TokenKind::Old,
        "try" => TokenKind::Try,
        "for" => TokenKind::For,
        "break" => TokenKind::Break,
        "continue" => TokenKind::Continue,
        _ => TokenKind::Ident(word.to_string()),
    };
    Token {
        kind,
        span: start_span,
    }
}

/// True if `prev` ends an operand, so a following `&` is binary `BitAnd` rather than a C-style reference.
fn ends_operand(prev: Option<&TokenKind>) -> bool {
    matches!(
        prev,
        Some(
            TokenKind::Ident(_)
                | TokenKind::Int(_)
                | TokenKind::Float(..)
                | TokenKind::Str(_)
                | TokenKind::True
                | TokenKind::False
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::End
        )
    )
}

fn lex_symbol_or_error(
    cur: &mut LexCursor<'_>,
    start_span: Span,
    prev: Option<&TokenKind>,
) -> Result<Token, LexError> {
    // @sace-calls ends_operand
    if let Some(three) = cur.bytes.get(cur.pos..cur.pos + 3) {
        let forbidden = match three {
            b"===" => Some("unexpected `===` (SAL uses `==` for equality, never `===`)"),
            b"!==" => Some("unexpected `!==` (SAL uses `!=` for inequality, never `!==`)"),
            _ => None,
        };
        if let Some(msg) = forbidden {
            return Err(LexError { line: start_span.line, col: start_span.col, message: msg.to_string() });
        }
    }
    if let Some(two) = cur.bytes.get(cur.pos..cur.pos + 2) {
        if two == b"->" {
            return Err(LexError {
                line: start_span.line,
                col: start_span.col,
                message: "unexpected `->` (SAL uses `returns Type` for function return types and `case Pattern` in `match` — zero `->` arrows)".to_string(),
            });
        }
        let two_kind = match two {
            b"=>" => Some(TokenKind::FatArrow),
            b"==" => Some(TokenKind::EqEq),
            b"!=" => Some(TokenKind::NotEq),
            b"<=" => Some(TokenKind::LtEq),
            b">=" => Some(TokenKind::GtEq),
            b".." => Some(TokenKind::DotDot),
            b"::" => Some(TokenKind::ColonColon),
            b"<<" => Some(TokenKind::Shl),
            b">>" => Some(TokenKind::Shr),
            _ => None,
        };
        if let Some(kind) = two_kind {
            cur.pos += 2;
            cur.col += 2;
            return Ok(Token { kind, span: start_span });
        }
    }
    let ch = cur.src.get(cur.pos..).and_then(|s| s.chars().next()).unwrap_or('\0');
    let next_byte = cur.bytes.get(cur.pos + 1).copied();
    let single = match ch {
        '=' => Some(TokenKind::Eq),
        '<' => Some(TokenKind::Lt),
        '>' => Some(TokenKind::Gt),
        '+' => Some(TokenKind::Plus),
        '-' => Some(TokenKind::Minus),
        '*' => Some(TokenKind::Star),
        '/' => Some(TokenKind::Slash),
        '%' => Some(TokenKind::Percent),
        '(' => Some(TokenKind::LParen),
        ')' => Some(TokenKind::RParen),
        '[' => Some(TokenKind::LBracket),
        ']' => Some(TokenKind::RBracket),
        ',' => Some(TokenKind::Comma),
        ':' => Some(TokenKind::Colon),
        '.' => Some(TokenKind::Dot),
        '&' if next_byte != Some(b'&') && ends_operand(prev) => Some(TokenKind::Amp),
        '|' if next_byte != Some(b'|') => Some(TokenKind::Pipe),
        '^' => Some(TokenKind::Caret),
        '~' => Some(TokenKind::Tilde),
        _ => None,
    };
    if let Some(kind) = single {
        cur.pos += 1;
        cur.col += 1;
        return Ok(Token { kind, span: start_span });
    }
    let hint = match ch {
        '{' | '}' => " (SAL uses `do ... end` blocks, never `{}`)",
        ';' => " (SAL has no semicolons — end statements with a newline)",
        '&' if next_byte == Some(b'&') => " (use `and` instead of `&&`)",
        '|' if next_byte == Some(b'|') => " (use `or` instead of `||`)",
        '&' => " (SAL uses `read` / `edit` / `take` modes instead of `&` / `&mut`)",
        '!' => " (use `not` instead of `!`)",
        _ => "",
    };
    Err(LexError {
        line: cur.line,
        col: cur.col,
        message: format!("unexpected character `{ch}`{hint}"),
    })
}

/// Tokens of `src` (one leading UTF-8 BOM dropped first, for every lexer and parser consumer).
// @sace-calls is_line_break
// @sace-calls strip_bom
pub fn scan_tokens(src: &str, comments: &mut Vec<Comment>) -> Result<Vec<Token>, LexError> {
    let src = super::source_io::strip_bom(src);
    let mut cur = LexCursor {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        line: 1,
        col: 1,
    };
    let mut tokens = Vec::new();
    // Open `(` / `[` delimiters, innermost last (`true` for `[`): a `;` directly inside `[`
    // separates the value and count of `[value; count]`. Everywhere else SAL has no semicolons.
    let mut open_brackets: Vec<bool> = Vec::new();
    while let Some(ch) = cur.src.get(cur.pos..).and_then(|s| s.chars().next()) {
        if ch == ' ' || ch == '\t' || (ch == '\r' && cur.bytes.get(cur.pos + 1) == Some(&b'\n')) {
            cur.pos += 1;
            cur.col += 1;
            continue;
        }
        // A lone `\r` and every other line break end a line exactly like `\n` (and `\r\n`
        // counts once), so no line comment or token can hide behind one (`is_line_break`).
        if is_line_break(ch) {
            tokens.push(Token { kind: TokenKind::Newline, span: Span::new(cur.line, cur.col) });
            cur.pos += ch.len_utf8();
            cur.line += 1;
            cur.col = 1;
            continue;
        }
        if cur.bytes.get(cur.pos..cur.pos + 2) == Some(b"--") {
            let (span, start) = (Span::new(cur.line, cur.col), cur.pos);
            while let Some(c) = cur.src.get(cur.pos..).and_then(|s| s.chars().next()) {
                if is_line_break(c) {
                    break;
                }
                cur.pos += c.len_utf8();
                cur.col += 1;
            }
            comments.push(Comment { span, text: src.get(start..cur.pos).unwrap_or_default().to_owned() });
            continue;
        }
        let start_span = Span::new(cur.line, cur.col);
        let tok = if ch == '"' {
            lex_string(&mut cur, start_span)?
        } else if ch.is_ascii_digit() {
            lex_number(&mut cur, start_span)?
        } else if ch.is_ascii_alphabetic() || ch == '_' {
            lex_word(&mut cur, start_span)
        } else if ch == ';' && open_brackets.last() == Some(&true) {
            cur.pos += 1;
            cur.col += 1;
            Token { kind: TokenKind::Semi, span: start_span }
        } else {
            let prev = tokens.iter().rev().map(|t: &Token| &t.kind).find(|k| **k != TokenKind::Newline);
            lex_symbol_or_error(&mut cur, start_span, prev)?
        };
        match tok.kind {
            TokenKind::LParen => open_brackets.push(false),
            TokenKind::LBracket => open_brackets.push(true),
            TokenKind::RParen | TokenKind::RBracket => {
                open_brackets.pop();
            }
            _ => {}
        }
        tokens.push(tok);
    }
    tokens.push(Token { kind: TokenKind::Eof, span: Span::new(cur.line, cur.col) });
    Ok(tokens)
}
