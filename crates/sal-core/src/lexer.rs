mod scan;

use crate::ast::Span;
use thiserror::Error;

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Keywords
    Unit,
    Record,
    Must,
    Choice,
    Interface,
    Function,
    Returns,
    Extern,
    Effects,
    NoneKw,
    Requires,
    Ensures,
    Do,
    End,
    Let,
    Mut,
    If,
    Else,
    Match,
    Case,
    While,
    Return,
    Read,
    Edit,
    Take,
    True,
    False,
    And,
    Or,
    Not,
    As,
    Old,
    Try,
    For,
    Break,
    Continue,

    // Literals & identifiers
    Ident(String),
    Int(u128),
    Float(f64, String),
    Str(String),

    // Punctuation & operators
    FatArrow, // =>
    EqEq,     // ==
    NotEq,    // !=
    LtEq,     // <=
    GtEq,     // >=
    Eq,       // =
    Lt,       // <
    Gt,       // >
    Plus,     // +
    Minus,    // -
    Star,     // *
    Slash,    // /
    Percent,  // %
    LParen,   // (
    RParen,   // )
    LBracket, // [
    RBracket, // ]
    Comma,    // ,
    /// `;` — only inside `[...]` (the repeated array literal `[value; count]`).
    Semi,
    Colon,    // :
    Dot,      // .
    DotDot,     // ..
    ColonColon, // ::
    Amp,        // &
    Pipe,       // |
    Caret,      // ^
    Tilde,      // ~
    Shl,        // <<
    Shr,        // >>
    Newline,
    Eof,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("lex error at {line}:{col}: {message}")]
pub struct LexError {
    pub line: u32,
    pub col: u32,
    pub message: String,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, LexError> {
    scan::scan_tokens(src)
}
